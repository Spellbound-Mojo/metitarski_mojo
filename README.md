# MetiTarski Mojo

MetiTarski Mojo is a native Mojo 1.2 implementation of
[MetiTarski](https://www.cl.cam.ac.uk/~lp15/papers/Arith/), an automatic theorem
prover for real-valued inequalities involving special functions like `exp`, `ln`,
`sin`, `cos`, `arctan`, `sqrt`, and `abs`. Everything runs in memory, without
spawning external solver processes.

Given an inequality, the prover replaces transcendental functions with verified
rational bounds and checks the resulting polynomial constraints using exact
rational arithmetic, interval propagation, 1D root isolation (`poly_mojo`), and
Z3 (`libz3`) when multivariate nonlinear solving is needed.

![Mojo 1.2.0](https://img.shields.io/badge/Mojo-1.2.0-orange)
![poly_mojo 1.0.2](https://img.shields.io/badge/poly__mojo-1.0.2-blue)
![Z3 5.3.3](https://img.shields.io/badge/Z3-5.3.3-blue)
![Platform](https://img.shields.io/badge/platform-Linux%20%7C%20macOS%20Apple%20Silicon-blue)
![License](https://img.shields.io/badge/license-Apache%202.0%20with%20LLVM%20exceptions-green)

## A quick taste

Write inequalities directly in Mojo using normal arithmetic and comparison
operators:

```mojo
from std.testing import assert_true
from metitarski import Context, Real, exp, sin, cos, prove

def main() raises:
    var ctx = Context()
    var x = Real("x", ctx)

    assert_true(prove(exp(x) >= 1 + x).is_proved())
    assert_true(prove(sin(x) <= x, assume=[x >= 0]).is_proved())
    assert_true(prove(cos(x) >= 1 - x**2 / 2).is_proved())
```

Variables and expressions live inside an explicit `Context`, so there is no
hidden global state. Constants use exact arbitrary-precision rationals
(`apn_mojo.Rational`) rather than rounded floats.

## Ways to use it

- **Mojo API (`from metitarski import ...`)** — Build expressions with standard
  operators and built-in special functions (`exp`, `ln`, `log`, `sin`, `cos`,
  `tan`, `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh`, `sqrt`, `cbrt`,
  `nthrt`, `Abs`, `Min`, `Max`, `pi`). Prove one-off claims with `prove(...)`,
  manage shared assumptions with a `Solver` (`assume`, `push`, `pop`), extract
  counterexamples with `refute(...)`, add custom functions and bounds, or check
  polynomial systems directly with `check_sat(...)`.
- **TPTP files and CLI (`build/metit_bench`)** — Parse and run standard
  MetiTarski 2.4 `.tptp` problems and `.ax` axiom files from the command line
  or from Mojo (`parse_tptp_file`).
- **Independent proof checking (`from metitarski_judgment import ...`)** — Run
  `MetiTarskiEngine.prove_checked(...)` when you want more than a yes/no answer.
  It checks that every variable in ordered or transcendental goals is explicitly
  declared finite real, rejects unguarded divisions by zero, replays every step
  of the proof independently, and flags any step that relied on Z3.

## How it works

- **Fast counterexample check.** Before searching for a proof, the prover
  samples the inequality numerically with strict safety margins. Most false
  conjectures are caught in under a millisecond without calling Z3.
- **Verified rational bounds.** Special functions are replaced by polynomial
  and rational upper/lower bounds. All 111 built-in bounds are tested against
  11,655 domain samples in the test suite.
- **Resolution and case splitting.** An iterative resolution loop simplifies
  rational expressions under division-safe guards, rewrites equalities, and
  splits disjunctive goals with backjumping when branches close early.
- **In-memory polynomial solving.** Polynomial subgoals go through cheap exact
  checks first — cached models, exact interval propagation, and 1D root
  isolation via `poly_mojo` — calling `libz3` in process only for harder
  multivariate systems.

## Getting started

`metitarski_mojo` targets **Mojo 1.2.0**, **APN Mojo 1.0.2**,
**FP Mojo nightly `7d9465a`**, **Poly Mojo 1.0.2**, and **Z3 5.3.3** (`z3_mojo`) on Linux (`linux-64`,
`linux-aarch64`) and macOS Apple Silicon (`osx-arm64`).

Clone [`z3_mojo`](https://github.com/Spellbound-Mojo/z3_mojo) next to this repo
and fetch `libz3`, then install and run the tests with [Pixi](https://pixi.sh/):

```sh
git clone https://github.com/Spellbound-Mojo/z3_mojo.git
(cd z3_mojo && pixi install && pixi run fetch)

git clone --recurse-submodules https://github.com/Spellbound-Mojo/metitarski_mojo.git
cd metitarski_mojo
pixi install
pixi run test          # run all 10 test suites
pixi run docs-test     # compile and run every example in docs/examples/
pixi run build-bench   # build the -O3 TPTP CLI runner (build/metit_bench)
```

The `third_party/fp_mojo` submodule pins the tested FP Mojo nightly source revision.
For an existing checkout, run `git submodule update --init --recursive` after pulling.

## Documentation

Read the docs at
[spellbound-mojo.github.io/metitarski_mojo](https://spellbound-mojo.github.io/metitarski_mojo/)
or preview them locally with `pixi run -e docs docs-serve`.

| Page | What it covers |
|---|---|
| [Installation](docs/content/start/installation.md) | Setting up Pixi, `z3_mojo`, tests, and the CLI runner |
| [Soundness & verification](docs/content/start/soundness.md) | Domain and division-by-zero checks, bound auditing, counterexamples, and proof replay |
| [Tutorials (Parts 1–4)](docs/content/tutorials/index.md) | Four runnable walkthroughs from first proofs to RCF tiers and proof verification |
| [High-level Mojo API guide](docs/content/guides/mojo-api.md) | Expressions, special functions, `Solver`, custom axioms, `check_sat`, and `refute` |
| [TPTP & CLI runner](docs/content/guides/tptp-and-cli.md) | MetiTarski TPTP syntax, `include('Axioms/...')`, and running benchmark suites |
| [In-process RCF cascade](docs/content/guides/rcf-cascade.md) | How polynomial checks move from cached models and ICP to 1D CAD and Z3 |
| [Benchmarks](docs/content/guides/benchmarks.md) | Results on the 885-problem TPTP benchmark suite |
| [Example gallery](docs/content/examples/index.md) | Runnable `.mojo` programs tested by `pixi run docs-test` |
| [High-level Mojo API reference](docs/content/reference/mojo-api.md) | Quick-lookup reference for `Context`, `Solver`, `Expr`, `Formula`, special functions, `prove`, `check_sat`, and `refute` |
| [Prover, TPTP & Term Arena](docs/content/reference/prover-api.md) | Reference for `ProverConfig`, `ProveResult`, `Prover`, TPTP parsers, `TermArena`, `Clause`, and `MTProof` |
| [RCF, splitting & axioms](docs/content/reference/rcf-and-axioms.md) | Reference for `RCFEngine`, `univar_cad`, `SplitStack`, `AxiomDef`, and KBO |
| [Proof verification](docs/content/reference/judgment-bridge.md) | Reference for `MetiTarskiEngine`, `DomainContext`, and `reconstruct_recipe` |
| [Architecture overview](docs/content/architecture/overview.md) | Module layout, saturation loop, and test suites |

## Development tasks

```sh
pixi run test               # run all 10 test suites and the bound soundness audit
pixi run build-bench        # build the -O3 TPTP CLI runner
pixi run docs-gen           # regenerate API reference pages from Mojo sources
pixi run docs-test          # compile and run every example in docs/examples/
pixi run -e docs docs-check # strict MkDocs build + link and search audit
pixi run -e docs docs-serve # preview docs locally with live reload
```

## License

Apache License 2.0 with LLVM Exceptions. See [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
