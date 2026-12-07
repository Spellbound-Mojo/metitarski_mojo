# Part 2: Special functions & bounds

MetiTarski proves transcendental and piecewise inequalities by replacing special
functions with sound polynomial and rational upper/lower bounds. This tutorial
covers the built-in special-function families, exact decimal constants
(`RealVal`), interval constraints (`between`), two-stage search
(`prove(..., staged=True)`), and inspecting the tiered bound library.

Runnable source: `docs/examples/tutorial_02_special_functions.mojo`.

## 1. Special-function families & two-stage proving (`staged=True`)

Harder inequalities sometimes need higher-order continued-fraction or Taylor
bounds (`axiom_tier=1`) or deeper `SplitStack` case splitting. Rather than
loading expensive Tier-1 axioms up front on every problem, `staged=True`
(backed by `prove_staged`) runs:

1. **Stage 0 (`axiom_tier=0`):** Compact, low-degree rational bounds with
   pre-flight counterexample checking.
2. **Stage 1 (`axiom_tier=1`):** Higher-order continued fractions (CF7–CF9),
   higher-degree Taylor polynomials, and deeper `SplitStack` splitting if Stage 0
   did not close the proof.

```mojo
from std.testing import assert_true
from metitarski import (
    Context, Real, RealVal, pi, prove,
    exp, arctan, tanh, sqrt, cbrt, Abs, Min, Max,
)

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)

# abs + exp (uses paramodulation on abs)
assert_true(prove(Abs(exp(x) - 1) <= exp(Abs(x)) - 1, staged=True).get[0]().value.copy().is_proved())

# min/max identity (triggers SplitStack case splitting)
assert_true(prove(
    (Min(x, y) + Max(x, y) <= x + y) & (x + y <= Min(x, y) + Max(x, y)),
    staged=True,
).get[0]().value.copy().is_proved())

# sqrt with exact decimal rational `RealVal("3.15", ctx)` == 63/20
assert_true(prove(
    sqrt(x) + sqrt(RealVal(3, ctx)) < RealVal("3.15", ctx),
    assume=[x.between(0, 2)],
    staged=True,
).get[0]().value.copy().is_proved())

# cbrt AM-GM upper bound, arctan product bound, hyperbolic tanh upper bound
assert_true(prove(cbrt(x) <= (x + 2) / 3, assume=[x >= 0], staged=True).get[0]().value.copy().is_proved())
assert_true(prove((x + 1 / x) * arctan(x) > 1, assume=[x > 0], staged=True).get[0]().value.copy().is_proved())
assert_true(prove(tanh(x) < x, assume=[x > 0], staged=True).get[0]().value.copy().is_proved())

# Closed interval with exact decimal string endpoints and symbolic `pi(ctx)`
assert_true(prove(exp(x) < pi(ctx), assume=[x.between(".1", ".5")], staged=True).get[0]().value.copy().is_proved())
```

### Supported built-in symbols

| Category | Mojo API helpers (`from metitarski import ...`) |
|---|---|
| Exponential & logarithmic | `exp`, `ln`, `log` (base-10 via sound two-sided rational enclosures of `1/ln(10)`) |
| Trigonometric | `sin`, `cos`, `tan`, `arcsin`, `arccos`, `arctan`, `pi(ctx)` |
| Hyperbolic | `sinh`, `cosh`, `tanh` |
| Roots & piecewise | `sqrt`, `cbrt`, `nthrt`, `Abs`, `Min`, `Max` |
| User-defined | `ctx.func("f", ...)` paired with inline or included `cnf`/`fof` axioms |

Note that `pi(ctx)` is handled natively by the RCF backend via a tight rational
enclosure (`314159265358979/10^14 < pi < 314159265358980/10^14`), so
inequalities involving `pi(ctx)` need no extra setup.

## 2. Inspecting `auto_include_axioms` and audited bounds

You can inspect exactly which bound clauses `auto_include_axioms` generates for
a given goal at `tier=0` vs `tier=1`, or enumerate every structured
`BoundRecord` verified by `pixi run test-audit`:

```mojo
from metitarski import (
    Context, Real, build_goal_clauses, exp, arctan,
    TermArena, auto_include_axioms, collect_all_audit_bounds,
)

var ax_ctx = Context()
var z = Real("z", ax_ctx)
var sample_clauses = build_goal_clauses(arctan(z) < exp(z), assume=[z > 0])
var tier0 = auto_include_axioms(ax_ctx.arena(), sample_clauses, tier=0)
var tier1 = auto_include_axioms(ax_ctx.arena(), sample_clauses, tier=1)
assert_true(len(tier1) > len(tier0))

var audit_arena = TermArena()
var bounds = collect_all_audit_bounds(audit_arena)
assert_true(len(bounds) >= 100)  # 111 audited bounds across all families
```

`auto_include_axioms` also resolves transitive family dependencies automatically
(`arccos -> arcsin -> sqrt`, `log -> ln`) and always includes the 8 division
elimination axioms from `general.ax`.

Next: [Part 3: RCF cascade & counterexamples](part3-rcf-and-counterexamples.md).
