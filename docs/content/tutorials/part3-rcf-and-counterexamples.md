# Part 3: RCF cascade & counterexamples

Once special functions are bounded away by resolution and paramodulation, the
remaining ground polynomial clauses are decided by `RCFEngine`. This tutorial
exercises all four tiers of `RCFEngine` directly via `check_sat`, demonstrates
`SplitStack` case splitting on conjunctive goals, and shows pre-flight
counterexample refutation with witness extraction.

Runnable source: `docs/examples/tutorial_03_rcf_and_counterexamples.mojo`.

## 1. Calling the 4-tier `RCFEngine` directly

`check_sat(rcf, [...])` routes each polynomial system through cheapest-first
exact tiers so `z3_mojo` is only invoked when multivariate nonlinear solving is
genuinely required:

```mojo
from std.testing import assert_equal, assert_true
from metitarski import Context, Real, Eq, RCFEngine, RCF_SAT, RCF_UNSAT, check_sat

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)
var rcf = RCFEngine()

# Tier 0: SAT populates ModelHistory; repeated queries hit ModelHistory (0 SMT calls).
assert_equal(check_sat(rcf, [x > 0]), RCF_SAT)
var smt_before = rcf.stats.smt_calls
assert_equal(check_sat(rcf, [x > 0]), RCF_SAT)
assert_equal(rcf.stats.smt_calls, smt_before)

# Tier 1: Exact-rational ICP refutes contradictory bounds (x > 2 & x <= 1).
assert_equal(check_sat(rcf, [x > 2, x <= 1]), RCF_UNSAT)
assert_true(rcf.stats.icp_unsats >= 1)

# Tier 1.5: poly_mojo 1D Descartes CAD decides irrational-root systems with 0 Z3 calls!
assert_equal(check_sat(rcf, [Eq(x**2, 2), x > 0, x**2 >= 3]), RCF_UNSAT)
assert_equal(rcf.stats.smt_calls, 0)

# Tier 2/3: Multivariate nonlinear system escalates to in-process z3_mojo qfnra-nlsat.
assert_equal(check_sat(rcf, [(x - y) ** 2 + 1 <= 0]), RCF_UNSAT)
assert_true(rcf.stats.smt_unsats >= 1)
```

For a complete breakdown of every internal filter (including linear variable
elimination, univariate relaxation, subset UNSAT caching, and BAP ICP), see
[In-process RCF cascade](../guides/rcf-cascade.md).

## 2. Case splitting with `SplitStack`

When the prover derives a ground clause with two or more non-algebraic literals
(for example from a conjunctive goal or piecewise `Abs`/`Min`/`Max` axiom),
`Prover` pushes a `SplitFrame` onto `SplitStack`, assumes the KBO-smallest
literal on the left branch, and attaches the split-level label to derived
clauses.

When the left branch yields a contradiction:

- If the refutation does **not** depend on the top split level, `SplitStack`
  non-chronologically backjumps past irrelevant frames and restores still-valid
  parent clauses (`saved_parents`) to the waiting queue.
- Otherwise it pops the frame, learns `~L1` on the right branch, and continues
  until all branches close at root level.

```mojo
from metitarski import Context, Real, Min, Max, prove

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)

var r1 = prove(
    (Min(x, y) + Max(x, y) <= x + y) & (x + y <= Min(x, y) + Max(x, y)),
    staged=True,
).get[0]().value.copy()
assert_true(r1.is_proved())
assert_true(r1.total_splits >= 1)
assert_true(r1.total_backtracks >= 1)
```

## 3. Fast pre-flight counterexample refutation & witness extraction

Because saturation on a false conjecture can waste the entire clause budget,
`Prover.prove` runs `preflight_refute` first (controlled by
`ProverConfig.use_preflight_refute`, enabled by default). False universal
inequalities are caught immediately with `0` Z3 calls, and `refute(...)` returns
the concrete witness keyed by variable name:

```mojo
from metitarski import ProverConfig, STATUS_COUNTEREXAMPLE, sin, refute

var r2 = prove(sin(x) >= x, assume=[x > 0], config=ProverConfig(max_given=50)).get[0]().value.copy()
assert_equal(r2.status, STATUS_COUNTEREXAMPLE)
assert_equal(r2.rcf_stats.smt_calls, 0)

var wit = refute(sin(x) >= x, assume=[x > 0])
if case .Some(pt) = wit:
    print("Counterexample x =", pt["x"])
```

Next: [Part 4: Proof reconstruction](part4-proof-reconstruction.md).
