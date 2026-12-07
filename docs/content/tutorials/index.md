# Tutorials

These four hands-on walkthroughs take you from your first special-function
proofs to direct RCF solving, case splitting, and independent proof
verification.

Every snippet comes from a runnable `.mojo` file under `docs/examples/` that
runs via `pixi run docs-test`.

| Part | Topic | Runnable file |
|---|---|---|
| [Part 1: First proofs](part1-first-proofs.md) | `Context`, `Real`, `prove`, stateful `Solver` (`assume`/`push`/`pop`), low-level `TermArena`, `ProveResult`, and `MTProof.extract_cone` | `docs/examples/tutorial_01_first_proofs.mojo` |
| [Part 2: Special functions & bounds](part2-bounds-and-special-functions.md) | `Abs`, `Min`/`Max`, `sqrt`, `cbrt`, `arctan`, `tanh`, `pi`, exact decimal `RealVal`, `between`, `staged=True`, and tiered bound axioms | `docs/examples/tutorial_02_special_functions.mojo` |
| [Part 3: RCF cascade & counterexamples](part3-rcf-and-counterexamples.md) | Calling `RCFEngine` directly across all 4 tiers, `SplitStack` backtracking, and pre-flight counterexample refutation | `docs/examples/tutorial_03_rcf_and_counterexamples.mojo` |
| [Part 4: Proof reconstruction](part4-proof-reconstruction.md) | `MetiTarskiEngine.prove_checked`, finite-real `real_vars` / `DomainContext` guards, `reconstruct_recipe`, and `DEP_EXTERNAL` tracking | `docs/examples/tutorial_04_proof_reconstruction.mojo` |

## Prerequisites

Complete [Installation](../start/installation.md) first (including fetching
`libz3` in `../z3_mojo`). Run any tutorial directly from the repository root:

```sh
pixi run mojo run -I src -I third_party/fp_mojo/src -I ../z3_mojo/src docs/examples/tutorial_01_first_proofs.mojo
```
