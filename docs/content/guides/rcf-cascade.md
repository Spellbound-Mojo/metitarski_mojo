# In-process RCF cascade

Original MetiTarski launches an external process (QEPCAD, Mathematica, or a
`z3` binary over text pipes) for every algebraic check. MetiTarski Mojo keeps
all of that in memory in `src/metitarski/rcf.mojo` and
`src/metitarski/univar_cad.mojo`.

Queries flow through fast exact checks first, so easy satisfiability checks,
interval conflicts, and 1D nonlinear polynomial systems never call Z3 at all.

## How a query moves through the tiers

| Tier | Method | Typical cost | What it handles |
|---|---|---|---|
| **Tier 0** | `ModelHistory` bounded history | Nanoseconds | Re-tests new algebraic clauses against recent exact `apn_mojo.Rational` witness points. Returns `RCF_SAT` right away if a saved model satisfies all clauses. |
| **Tier 0.5** | Canonical & subset UNSAT cache | Microseconds | Caches canonical query keys and checks whether a known UNSAT subset is already contained in the query (immediate `RCF_UNSAT`). |
| **Tier 1** | Exact-rational ICP + linear elimination | Microseconds | Propagates exact rational bounds, substitutes linear equalities (`x = P(other_vars)`), extracts sum-of-squares boxes (`x^2 + y^2 <= c`), and prunes empty boxes. |
| **Tier 1.25** | Box-interior probing & 1D relaxation | Microseconds | Samples rational box midpoints and diagonal 1D projections to catch easy multivariate `RCF_SAT` cases without calling Z3. |
| **Tier 1.5** | `univar_cad.mojo` (`poly_mojo` 1D CAD) + branch-and-prune ICP | Tens of microseconds | Exact 1D multi-polynomial decision (`decide_univariate_rcf`) and box refutation via `poly_mojo` (`DensePoly[QQ]`, `isolate_real_roots`, `algebraic_sign`), plus multivariate branch-and-prune ICP (`bap_multivar_icp`). |
| **Tier 2 / 3** | In-process `z3_mojo` (`libz3` 5.3.3) | Milliseconds | Lazily creates a `Z3Context` only on the first SMT call: `qfnra-nlsat` for multivariate `QF_NRA` and quantified `NRA` for existential `? [X]` goals. |

## Why `poly_mojo` 1D CAD helps so much

In single-variable problems, bounding `exp`, `ln`, `sin`, `cos`, `arctan`, or
`sqrt` produces univariate polynomial systems over $\mathbb{Q}[x]$ — often with
irrational roots like $\sqrt{2}$ or roots of higher-degree Padé numerators.

`univar_cad.mojo` delegates these directly to
[`poly_mojo`](https://github.com/Spellbound-Mojo/poly_mojo)'s exact 1D
real-algebraic routines:

- `DensePoly[QQ]` and `sign_on_interval` for quick bounded sign checks
- `isolate_real_roots` (Descartes rule of signs with quadratic refinement)
- `real_root`, `algebraic_compare`, `algebraic_evaluate_sparse`, and
  `algebraic_sign` for exact sign evaluation across multiple polynomials
- Strictly iterative execution bounded by `poly_mojo`'s deterministic `Budget`

Combined with linear variable elimination (for example, `x + y = 1` collapsing
a 2-variable query down to 1 variable), many proofs finish with **zero Z3
calls**, and `metitarski_judgment` marks those steps `OP_RCF_NATIVE`.

## Literal deletion and core minimization

`RCFEngine` also supports two operations used heavily during saturation:

1. **Algebraic literal deletion (`algebraic_literal_deletion`):** Given a newly
   derived clause $L_1 \lor \dots \lor L_k$ and active algebraic assumptions
   $\mathcal{A}$, any algebraic literal $L_i$ that makes $\mathcal{A} \land L_i$
   unsatisfiable is dropped immediately (tracking split labels so backtracking
   stays sound).
2. **Core minimization (`minimize_unsat_premises`):** When $\mathcal{A}$
   becomes `RCF_UNSAT`, `RCFEngine` trims away unused premises via bounded
   deletion probes. Smaller cores keep proof cones compact and let `SplitStack`
   backjump past irrelevant case splits.

## Retrying after per-query Z3 timeouts

During saturation, individual Z3 queries are capped by
`ProverConfig.rcf_tlimit_ms` so a single tough query does not stall the whole
proof search. If the waiting queue empties after earlier `RCF_UNKNOWN` results
and wall-clock time remains (`ProverConfig.time_limit_ms`), `Prover.prove`
clears the unknown cache and retries the accumulated algebraic clauses once
with the remaining budget.
