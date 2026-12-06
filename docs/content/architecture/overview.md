# Architecture overview

MetiTarski Mojo is split into two packages and a small CLI runner:

- **`src/metitarski/`** — The standalone theorem prover: high-level Mojo API,
  hash-consed term arena, TPTP parser, guarded rational arithmetic,
  `SplitStack` case splitting, audited bound library, and in-memory RCF solver.
- **`src/metitarski_judgment/`** — Proof-checking bridge: finite-real domain
  checks, independent proof-cone replay (`reconstruct_recipe`), and the
  `MetiTarskiEngine` facade.
- **`src/cli/metit_bench.mojo`** — `-O3` command-line runner for `.tptp` files
  and benchmark directories.

## Module map

| Module | Responsibility |
|---|---|
| `src/metitarski/api.mojo` | High-level Mojo API (`Context`, `Expr`, `Formula`, `Solver`, `Real`, `RealVal`, `RatVal`, special functions, `prove`) |
| `src/metitarski/term.mojo` | Hash-consed `TermArena`, exact `apn_mojo.Rational` constants, built-in `SYM_*` table, iterative substitution, occurs check, unification, and one-way matching |
| `src/metitarski/clause.mojo` | `Literal`, `Clause`, canonical literal sorting/deduplication, split-label merging, subsumption, and compact `MTProof` refutation DAGs (`INF_*`) |
| `src/metitarski/kbo.mojo` | Extended Knuth–Bendix Ordering (`kbo_compare`, `select_maximal_literals`) with MetiTarski weights and subterm coefficients |
| `src/metitarski/arith.mojo` | `SPoly` / `RFrac` guarded rational arithmetic, special-function isolation, `pi`-multiple trig folding, division-safe `cancel_common`, and `product_split` / `equals_split` / `square_split` |
| `src/metitarski/waiting.mojo` | Priority waiting queue (`WaitingQueue`) with depth-aware clause weighting and `push_front` priority slot for split branches |
| `src/metitarski/net.mojo` | Top-symbol `LiteralNet` index for fast complementary literal lookup during resolution |
| `src/metitarski/rewrite.mojo` | Label-hygienic ordered unit demodulation and definitional expansion (`RewriteSet`) plus non-ground unit subsumption/deletion (`UnitStore`) |
| `src/metitarski/split_stack.mojo` | Iterative `SplitStack` with non-chronological backjumping, `saved_parents` restoration, and `labels_subset` hygiene |
| `src/metitarski/univar_cad.mojo` | Exact 1D multi-polynomial Descartes CAD backed by `poly_mojo` (`decide_univariate_rcf`, `check_univar_poly_unsat_on_box`) and nonlinear branch-and-prune ICP (`bap_multivar_icp`) |
| `src/metitarski/rcf.mojo` | 4-tier in-process `RCFEngine` (`ModelHistory` → subset cache → ICP / linear elim / witness probing → `univar_cad` → `z3_mojo`), algebraic literal deletion, and unsat-core minimization |
| `src/metitarski/z3_backend.mojo` | Owned lazy Z3 context and cached MetiTarski 2.4 tactic pipelines (`Z3Backend`) |
| `src/metitarski/z3_translation.mojo` | Iterative polynomial term and ground-clause translation to Z3 ASTs |
| `src/metitarski/model_eval.mojo` | Pure exact-rational evaluation of terms, literals, and clause models |
| `src/metitarski/model_history.mojo` | Bounded newest-first exact-model history (`ModelHistory`) |
| `src/metitarski/rcf_cache.mojo` | Canonical query verdicts, SMT provenance, and bounded subset-UNSAT cores (`RCFCache`) |
| `src/metitarski/axioms.mojo` | Guarded Tier-0 / Tier-1 special-function bound library (`auto_include_axioms`) and bound audit catalog (`collect_all_audit_bounds`) |
| `src/metitarski/refute.mojo` | Deterministic multi-scale grid + Halton pre-flight counterexample refuter (`preflight_refute`) |
| `src/metitarski/tptp.mojo` | Iterative MetiTarski 2.4 TPTP FOF/CNF/Axiom lexer, parser, `include(...)` loader, and CNF converter |
| `src/metitarski/prover.mojo` | Main iterative saturation loop (`Prover`, `prove_staged`) |
| `src/metitarski/inference.mojo` | Derived clauses and pure case-split, Sturm, ordered resolution, reflexivity, and paramodulation generation |
| `src/metitarski/clause_simplification.mojo` | Demodulation, negative-equality conversion, and abbreviation expansion |
| `src/metitarski/factoring.mojo` | On-demand ordered factor candidates with symmetric equality orientations (`FactorCursor`) |
| `src/metitarski/clause_admission.mojo` | Unit reduction and forward syntactic subsumption with split-level restoration |
| `src/metitarski/prover_config.mojo` | Prover tuning options and faithful MetiTarski 2.4 preset (`ProverConfig`) |
| `src/metitarski/prove_result.mojo` | Proof-search outcome, status constants, and search statistics (`ProveResult`) |
| `src/metitarski_judgment/domain_check.mojo` | Finite-real domain classifier (`DomainContext`, `classify_scalar_domain`) |
| `src/metitarski_judgment/reconstruct.mojo` | Independent `MTProof` cone verifier and `JudgmentRecipe` compiler (`reconstruct_recipe`) |
| `src/metitarski_judgment/engine.mojo` | End-to-end `MetiTarskiEngine` facade combining domain checks, refutation, staged proving, and proof reconstruction |

## Saturation pipeline

Each call to `Prover.prove(arena, negated_goal_clauses, ...)` executes an
entirely iterative loop:

1. **Pre-flight refutation:** If `use_preflight_refute` is enabled, probe the
   negated goal on a multi-scale grid + Halton sequence; return
   `STATUS_COUNTEREXAMPLE` immediately on a margin-safe counterexample.
2. **Clause admission:** Admit negated conjecture clauses (`is_sos=True`) and
   either auto-included (`auto_include_axioms`) or TPTP-included bound axioms
   (`is_sos=False`). Each admitted clause runs through:
   - Eager ordered demodulation (`RewriteSet`) and non-ground unit reduction (`UnitStore`)
   - Guarded rational arithmetic simplification (`simplify_clause_arith`)
   - Algebraic literal deletion via `RCFEngine`
   - Algebraic clause accumulation (`alg_clauses` / `univ_alg_clauses`) and immediate RCF contradiction check
3. **Given-clause selection (`WaitingQueue`):** Pop the lowest-weight live
   clause (skipping clauses carrying deleted split labels).
4. **Splitting & simplification:**
   - If the clause has `>= 2` non-algebraic literals and splitting is enabled,
     push a `SplitFrame` onto `SplitStack` on the KBO-smallest non-algebraic
     literal.
   - Apply product, equality, and square splitting (`INF_SPLIT`), ordered binary
     factoring (`INF_SUBST`), reflexivity resolution (`INF_REFL`), and exact
     Sturm nonlinear special-function bound deduction (`sturm_deduce_sf_bounds`).
5. **Inference:** Perform indexed binary resolution via `LiteralNet` and ordered
   paramodulation from/into active positive equations, respecting KBO maximality
   and the set-of-support strategy.
6. **Contradiction & backtracking:** When `$false` is derived (either directly
   or via `RCFEngine` with minimized unsat-core premises), `SplitStack` either
   closes the root proof (`STATUS_PROVED`) or backjumps to the highest relevant
   split frame, restoring popped parent clauses and pushing the strengthened
   right branch onto the priority front of `WaitingQueue`.

## Test suites

| Task | Test file | What it verifies |
|---|---|---|
| `pixi run test-unit` | `tests/unit/test_core.mojo` | `TermArena`, unification, KBO, and guarded `RFrac` arithmetic |
| `pixi run test-rcf` | `tests/unit/test_rcf.mojo` | 4-tier RCF cascade, `poly_mojo` 1D CAD, subset cache, linear elim, BAP ICP, and `z3_mojo` |
| `pixi run test-prover` | `tests/unit/test_prover.mojo` | End-to-end special-function inequalities and TPTP parsing |
| `pixi run test-api` | `tests/unit/test_api.mojo` | High-level Mojo API (`Context`, `Expr`, `Formula`, `Solver`, `RealVal`, `prove`, `prove_checked`) |
| `pixi run test-m2` | `tests/unit/test_m2_features.mojo` | Pre-flight refutation, `SplitStack` backjumping, extended special functions, and calculus rules |
| `pixi run test-m3` | `tests/unit/test_m3_judgment.mojo` | Finite-real domain & pole safety, independent proof reconstruction, and adversarial corruption rejection |
| `pixi run test-faithfulness-a` | `tests/unit/test_faithfulness_a.mojo` | Track A MetiTarski 2.4 faithfulness checks |
| `pixi run test-faithfulness-b` | `tests/unit/test_faithfulness_b.mojo` | Track B MetiTarski 2.4 faithfulness checks |
| `pixi run test-compile` | `tests/compile/*.mojo` | Compile-fail checks for closed outcomes and checked construction |
| `pixi run test-audit` | `tests/audit/test_axiom_audit.mojo` | Automated bound soundness audit (111 bounds, 11,655 samples, 0 failures) |
| `pixi run docs-test` | `docs/examples/*.mojo` | All runnable quickstart and tutorial Mojo programs |
| `pixi run -e docs docs-check` | `scripts/check_docs.py` | Strict MkDocs build, HTML link/anchor/duplicate-ID, CSS asset, and search-index audit |
