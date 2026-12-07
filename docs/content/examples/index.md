# Example gallery

Every example below lives in `docs/examples/` and is compiled and executed in CI
via `pixi run docs-test`.

| Example | File | API layer | What it shows |
|---|---|---|---|
| Quickstart | `docs/examples/quickstart.mojo` | High-level Mojo API (`Context`, `Real`, `prove`) | Proving `exp(x) >= 1 + x`, `x >= 0 => sin(x) <= x`, and `cos(x) >= 1 - x**2 / 2` with natural Mojo operators |
| Tutorial Part 1: First proofs | `docs/examples/tutorial_01_first_proofs.mojo` | High-level `prove` + `Solver` + `TermArena` | Proving `exp`, `ln`, `sin`, and `cos` inequalities via `prove`, stateful `Solver` (`assume`/`push`/`pop`), and low-level `TermArena`, plus `MTProof.extract_cone` |
| Tutorial Part 2: Special functions & bounds | `docs/examples/tutorial_02_special_functions.mojo` | High-level `staged=True` + `axioms` | `Abs`, `Min`/`Max`, `sqrt`, `cbrt`, `arctan`, `tanh`, `pi`, exact decimal `RealVal`, `between`, Tier-0 vs Tier-1 axioms, and `collect_all_audit_bounds` |
| Tutorial Part 3: RCF & counterexamples | `docs/examples/tutorial_03_rcf_and_counterexamples.mojo` | `RCFEngine` + `SplitStack` + `prove` | Calling all 4 RCF tiers directly (`ModelHistory`, ICP, `poly_mojo` 1D CAD, `z3_mojo`), case splitting with backtracking, and `< 1 ms` counterexample refutation |
| Tutorial Part 4: Proof reconstruction | `docs/examples/tutorial_04_proof_reconstruction.mojo` | `metitarski_judgment` + high-level API | Finite-real `real_vars` enforcement, `MetiTarskiEngine.prove_checked`, native vs `DEP_EXTERNAL` recipes, and division-by-zero soundness |

## Running the examples

Run all examples from the repository root:

```sh
pixi run docs-test
```

Or run a single file directly:

```sh
pixi run mojo run -I src -I third_party/fp_mojo/src -I ../z3_mojo/src docs/examples/quickstart.mojo
```
