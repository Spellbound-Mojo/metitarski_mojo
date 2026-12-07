# MetiTarski Mojo

<div class="hero" markdown="1">

A native Mojo 1.2 implementation of
[MetiTarski](https://www.cl.cam.ac.uk/~lp15/papers/Arith/) — an automatic
theorem prover for real-valued inequalities involving special functions (`exp`,
`ln`, `sin`, `cos`, `arctan`, `sqrt`, `abs`, and more). Everything runs in
memory using exact rational arithmetic, 1D root isolation (`poly_mojo`), and Z3
(`libz3`).

```sh
pixi run mojo run -I src -I third_party/fp_mojo/src -I ../z3_mojo/src docs/examples/quickstart.mojo
```

<div class="hero-actions" markdown="1">
[Get started](start/installation.md){ .button .primary }
[Read the tutorials](tutorials/index.md){ .button }
[Browse API reference](reference/mojo-api.md){ .button }
</div>

</div>

<div class="cards" markdown="1">
<div class="card" markdown="1">
[High-level Mojo API](guides/mojo-api.md)

Write inequalities with normal Mojo operators, exact rationals, stateful
`Solver` scopes, custom functions, and counterexample search.
</div>
<div class="card" markdown="1">
[In-memory polynomial solver](guides/rcf-cascade.md)

Cached witness models, interval propagation, exact 1D root isolation via
`poly_mojo`, and in-process `libz3` — no external solver binaries.
</div>
<div class="card" markdown="1">
[Soundness & verification](start/soundness.md)

Finite-real domain and division-by-zero checks, 111 audited special-function
bounds, fast counterexample refutation, and independent proof replay.
</div>
</div>

## First program

After [setting up a checkout](start/installation.md), run
`docs/examples/quickstart.mojo` from the repository root:

```mojo
from std.testing import assert_true
from metitarski import Context, Real, exp, sin, cos, prove

def main() raises:
    var ctx = Context()
    var x = Real("x", ctx)

    var r1 = prove(exp(x) >= 1 + x).get[0]().value.copy()
    assert_true(r1.is_proved())
    print("Proved exp(x) >= 1 + x | given:", r1.given_steps, "| smt:", r1.rcf_stats.smt_calls)

    var r2 = prove(sin(x) <= x, assume=[x >= 0]).get[0]().value.copy()
    assert_true(r2.is_proved())
    print("Proved x >= 0 => sin(x) <= x | given:", r2.given_steps, "| smt:", r2.rcf_stats.smt_calls)

    var r3 = prove(cos(x) >= 1 - x**2 / 2).get[0]().value.copy()
    assert_true(r3.is_proved())
    print("Proved cos(x) >= 1 - x^2/2 | given:", r3.given_steps, "| smt:", r3.rcf_stats.smt_calls)
```

Variables and formulas live inside an explicit `Context`, so there is no hidden
global state. `prove(...)` loads the rational bounds needed for the functions
in your goal, runs the resolution prover, and records a compact `MTProof` DAG
of the refutation.

## What is supported

| Area | Details |
|---|---|
| Special functions | `exp`, `ln`, `log`, `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh`, `sqrt`, `cbrt`, `nthrt`, `Abs`, `Min`, `Max`, `pi`, plus user-defined functions |
| Quantifiers & TPTP | Universal `! [X, Y]`, existential `? [X]`, mixed `! [Y] : ? [X]`, intervals `t : (= a, b =)`, leading-dot decimals, `include('Axioms/...')`, `fof`/`cnf` |
| Prover | Ordered resolution, paramodulation, unit demodulation, factoring, reflexivity resolution, and `SplitStack` case splitting with backjumping |
| Polynomial solving | Cached models, subset UNSAT cache, exact rational ICP, `poly_mojo` 1D Descartes CAD, and in-process `z3_mojo` (`qfnra-nlsat`, `QF_NRA`, `NRA`) |
| Proof checking | Independent proof-cone replay (`reconstruct_recipe`), finite-real domain checks, and explicit marking of any step that used Z3 (`DEP_EXTERNAL`) |

## Where to go next

| I want to... | Read |
|---|---|
| Install Pixi, `z3_mojo`, tests, and `build/metit_bench` | [Installation](start/installation.md) |
| Learn how domain safety, bound auditing, and proof checking work | [Soundness & verification](start/soundness.md) |
| Follow 4 hands-on runnable tutorials | [Tutorials](tutorials/index.md) |
| Use `Context`, `Solver`, custom axioms, `check_sat`, and `refute` | [High-level Mojo API guide](guides/mojo-api.md) |
| Run `.tptp` files from Mojo or the CLI | [TPTP & CLI runner](guides/tptp-and-cli.md) |
| See how the in-memory polynomial solver works | [In-process RCF cascade](guides/rcf-cascade.md) |
| Browse complete runnable `.mojo` programs | [Example gallery](examples/index.md) |
| Look up `Context`, `Solver`, `Expr`, `Formula`, `prove`, or special functions | [High-level Mojo API](reference/mojo-api.md) |
| Look up `ProverConfig`, `ProveResult`, `Prover`, TPTP parsers, or `TermArena` | [Prover, TPTP & Term Arena](reference/prover-api.md) |
| Look up `RCFEngine`, `univar_cad`, `SplitStack`, or `AxiomDef` | [RCF, splitting & axioms](reference/rcf-and-axioms.md) |
| Verify proofs with `MetiTarskiEngine` & `DomainContext` | [Proof verification](reference/judgment-bridge.md) |
| Read the module layout and saturation loop overview | [Architecture overview](architecture/overview.md) |
