# High-level Mojo API guide

The high-level Mojo API (`from metitarski import ...`) lets you write real
inequalities using ordinary Mojo operators instead of formatting TPTP strings.
Everything lives inside an explicit `Context`, so there is no hidden global
state.

## 1. Context, variables, and exact constants

Every expression (`Expr`), function (`Func`), and formula (`Formula`) belongs
to an explicit `Context` backed by a reference-counted `TermArena`. Child
handles keep their `Context` alive automatically, and combining handles from
two different contexts raises an `Error`.

```mojo
from apn_mojo import Integer, Rational
from metitarski import Context, Real, Reals, ExistsReal, RealVal, RatVal, pi

var ctx = Context()
var x = Real("x", ctx)              # universally quantified real variable
var vars = Reals("a b c", ctx)      # multiple variables from a space-separated list
var y = ExistsReal("y", ctx)        # existentially quantified real variable

# Exact rational constants (never rounded through Float64)
var half = RatVal(1, 2, ctx)        # exact 1/2
var d = RealVal("3.15", ctx)        # exact 63/20 (supports ".1", "-1e-5", "22/7")
var n = RealVal(Integer(42), ctx)   # arbitrary-precision Integer
var r = RealVal(Rational(Integer(22), Integer(7)), ctx)
var p = pi(ctx)                     # symbolic pi (tight rational enclosure in RCF)
```

Calling `Real("x", ctx)` twice with the same name in the same `Context` returns
the same hash-consed handle (`x == Real("x", ctx)`). Both `Expr` and `Formula`
implement `Writable`, so `print(exp(x) + 1)` and `print(Implies(x >= 0, sin(x) <= x))`
format directly into human-readable notation.

## 2. Arithmetic operators and special functions

`Expr` overloads `+`, `-`, `*`, `/`, `**`, unary `-`, and unary `+` against
other `Expr` values as well as `Int`, `apn_mojo.Integer`, and
`apn_mojo.Rational` literals on either side (`1 + x`, `2 * x`, `x**2 / 2`).

| Family | Free functions (`from metitarski import ...`) |
|---|---|
| Exponential & logarithmic | `exp(x)`, `ln(x)`, `log(x)` (base-10; use `ln` for natural log) |
| Trigonometric | `sin(x)`, `cos(x)`, `tan(x)`, `arcsin(x)`, `arccos(x)`, `arctan(x)`, `pi(ctx)` |
| Hyperbolic | `sinh(x)`, `cosh(x)`, `tanh(x)` |
| Roots & piecewise | `sqrt(x)`, `cbrt(x)`, `nthrt(n, x)`, `Abs(x)`, `Min(a, b)`, `Max(a, b)` |
| User-defined | `var f = Function("f", ctx); f(x, y)` (or `ctx.func("f", x, y)`) |

`Abs`, `Min`, and `Max` are capitalized so they do not shadow Mojo's built-in
`abs`, `min`, and `max`. `Min` and `Max` accept `Int`, `Integer`, and `Rational`
literals on either side (`Min(0, x)`, `Max(x, 1)`).

## 3. Inequalities, intervals, and logical connectives

Comparisons on `Expr` produce `Formula` handles:

| Operator / helper | Mathematical meaning | Notes |
|---|---|---|
| `a <= b`, `a < b`, `a >= b`, `a > b` | Real inequalities | Accept `Expr`, `Int`, `Integer`, `Rational` on the right |
| `Le(a, b)`, `Lt(a, b)`, `Ge(a, b)`, `Gt(a, b)` | Symmetric inequality helpers | Accept literals on either side (useful when putting a literal on the left, e.g. `Le(0, x)`, since Mojo does not reflect `0 <= x` on `IntLiteral`) |
| `Eq(a, b)` / `a.eq(b)` | Logical equality $a = b$ | Accepts literals on either side; keeps `==` on `Expr` as handle identity |
| `Ne(a, b)` / `a.ne(b)` | Logical disequality $a \neq b$ | Accepts literals on either side; keeps `!=` on `Expr` as handle inequality |
| `x.between(lo, hi)` | Closed/open interval $lo \le x \le hi$ | Accepts `Expr`, `Int`, `Rational`, or exact strings (`x.between(".1", ".5")`); pass `lo_closed=False` / `hi_closed=False` for strict endpoints |
| `~f` / `Not(f)` | $\neg f$ | |
| `f & g` / `And(f1, f2, ...)` / `And([...])` | $f_1 \wedge f_2 \wedge \dots$ | Variadic or list form |
| `f \| g` / `Or(f1, f2, ...)` / `Or([...])` | $f_1 \vee f_2 \vee \dots$ | Variadic or list form |
| `Implies(p, q)` | $p \Rightarrow q$ | |
| `Iff(p, q)` | $p \Leftrightarrow q$ | |

## 4. Proving with `prove(...)` and stateful `Solver`

All proving APIs return `Result[ProveResult, KBOFailure]`. The examples below project
known-successful proofs with `get[0]()`; production callers should use `is_ok`,
`fold`, or `fold_owned` to handle typed evaluation failures explicitly.

For one-off conjectures, call `prove(claim, assume=[...], axioms=[...], config=..., staged=...)`:

```mojo
from std.testing import assert_true
from metitarski import Context, Real, exp, sin, arctan, prove

var ctx = Context()
var x = Real("x", ctx)

var res = prove(exp(x) >= 1 + x).get[0]().value.copy()
assert_true(res.is_proved())
print(ctx.format_proof(res))  # human-readable refutation cone

assert_true(prove(sin(x) <= x, assume=[x >= 0]).get[0]().value.copy().is_proved())
assert_true(prove(arctan(x) <= x, assume=[x >= 0], staged=True).get[0]().value.copy().is_proved())
```

When proving multiple claims under shared assumptions, use the stateful
`Solver` with `assume` / `add`, `push`, `pop`, and `reset`:

```mojo
from std.testing import assert_true
from metitarski import Context, Real, ProverConfig, Solver, exp, sin, pi

var ctx = Context()
var x = Real("x", ctx)
var s = Solver(ctx, ProverConfig(max_given=200))

s.assume(x >= 0)
assert_true(s.prove(sin(x) <= x).get[0]().value.copy().is_proved())

s.push()
s.add(x <= 1)
assert_true(s.prove(exp(x - x**2) <= 1 + x).get[0]().value.copy().is_proved())
s.pop()  # back to just `x >= 0`

s.reset()
s.assume(x.between(".1", ".5"))
assert_true(s.prove_staged(exp(x) < pi(ctx)).get[0]().value.copy().is_proved())
```

For configuration assembled from external input, call `validate_prover_config` before
constructing a `Prover` or `Solver`. It returns
`Result[ValidatedProverConfig, Choice[ConfigError]]`; match the result with
`to_optional()` or `fold()` rather than relying on an exception. The constructors
that accept raw `ProverConfig` remain validating compatibility adapters until the
next major API revision.

## 5. User-defined functions and quantified axioms

Declare custom functions with `Function("f", ctx)` and universally quantified
axiom variables with `AxiomVar("u", ctx)` / `AxiomVars("u v", ctx)`. Register
Horn inequality bounds with `Solver.add_lower_bound` / `Solver.add_upper_bound`
(or `LowerBoundAxiom` / `UpperBoundAxiom`), and equational or Horn axioms with
`Solver.add_axiom` / `Axiom` (all scoped across `push`/`pop`):

```mojo
from std.testing import assert_true
from metitarski import Context, Function, AxiomVar, Real, Eq, Solver, ProverConfig

var ctx = Context()
var f = Function("f", ctx)
var g = Function("g", ctx)
var u = AxiomVar("u", ctx)
var x = Real("x", ctx)

var s = Solver(ctx, ProverConfig(max_given=100))
s.add_lower_bound("f_lb", f(u), u**2 + 1)     # emits <= and < Horn bound clauses
assert_true(s.prove(f(x) > 0).get[0]().value.copy().is_proved())

s.add_axiom("g_def", Eq(g(u), u**2 + 1))      # equational definition
assert_true(s.prove(g(x) > 0).get[0]().value.copy().is_proved())
```

## 6. Direct RCF satisfiability (`check_sat`) and counterexamples (`refute`)

Run the 4-tier in-process `RCFEngine` directly on `Formula` constraints, or
extract concrete numerical counterexample witnesses for false universal claims:

```mojo
from std.testing import assert_equal, assert_true
from metitarski import Context, Real, RCFEngine, RCF_UNSAT, Eq, exp, check_sat, refute

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)

# Reuse an RCFEngine across high-level Formula queries (preserves ModelHistory & stats):
var rcf = RCFEngine()
assert_equal(check_sat(rcf, [Eq(x**2, 2), x > 0, x**2 >= 3]), RCF_UNSAT)
assert_equal(rcf.stats.smt_calls, 0)  # decided by poly_mojo 1D CAD
assert_equal(check_sat(rcf, [(x - y) ** 2 + 1 <= 0]), RCF_UNSAT)

# Extract a concrete counterexample assignment keyed by variable name:
var wit = refute(exp(x) >= 2 + x)
if case .Some(point) = wit:
    print("Counterexample x =", point["x"])
```

## 7. Proof-checked verification with `metitarski_judgment`

`MetiTarskiEngine.prove_checked` accepts high-level `Formula` goals (and
stateful `Solver` instances) directly along with the list of variables certified
finite real (`real_vars`) and optional `assume` hypotheses:

```mojo
from std.testing import assert_true, assert_equal
from metitarski import Context, Expr, Real, RatVal, Solver, exp, cos, sin, ln
from metitarski_judgment import MetiTarskiEngine, ENGINE_REFUSED_DOMAIN

var ctx = Context()
var x = Real("x", ctx)
var y = Real("y", ctx)
var engine = MetiTarskiEngine()

# Refused without declaring x as finite real:
assert_equal(
    engine.prove_checked(exp(x) > 0, real_vars=List[Expr]()).get[0]().value.copy().status,
    ENGINE_REFUSED_DOMAIN,
)

# Certified native proof (0 external Z3 claims):
var out = engine.prove_checked(cos(x) - 1 + x**2 / 2 >= 0, real_vars=[x]).get[0]().value.copy()
assert_true(out.is_checked())

# Certified proof from a stateful Solver:
var s = Solver(ctx)
s.assume(x >= 0)
assert_true(engine.prove_checked(s, sin(x) <= x, real_vars=[x]).get[0]().value.copy().is_checked())

# Certified multivariate proof with assumptions (explicit DEP_EXTERNAL tagging):
var out2 = engine.prove_checked(
    RatVal(1, 2, ctx) * ln(x / y) > (x - y) / (x + y),
    real_vars=[x, y],
    assume=[y > 0, y < x],
).get[0]().value.copy()
assert_true(out2.is_checked())
```

## 8. Interoperating with `TermArena` and `RCFEngine`

Nothing is locked behind the high-level wrapper:

- `expr.term_id()` returns the underlying hash-consed `TermId`.
- `formula.to_clauses(negate=True)` and `build_goal_clauses(claim, assume=[...])`
  return `List[List[Literal]]` ready for `Prover.prove`, `prove_staged`,
  `auto_include_axioms`, or `RCFEngine.check_sat`.
- `ctx.arena()` borrows the context's underlying `TermArena`.

For complete signatures and overloads, see the
[High-level Mojo API reference](../reference/mojo-api.md).
