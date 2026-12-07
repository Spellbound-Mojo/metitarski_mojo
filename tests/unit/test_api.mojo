"""Unit tests for the high-level Mojo expression, formula, and proving API."""

from std.math import exp as f64_exp
from std.testing import TestSuite, assert_equal, assert_false, assert_raises, assert_true
from apn_mojo import Integer, Rational
from metitarski import (
    Context, Func, Expr, Formula, Solver, ProverConfig,
    RCFEngine, RCF_SAT, RCF_UNSAT,
    Real, Reals, AxiomVar, AxiomVars, Function, Axiom, LowerBoundAxiom, UpperBoundAxiom,
    RealVal, RatVal, pi,
    Not, And, Or, Implies, Iff, Eq, Ne, Le, Lt, Ge, Gt,
    exp, ln, sin, cos, arctan, cosh, tanh, sqrt, cbrt, Abs, Min, Max,
    check_sat, refute, format_proof, prove, prove_result_proof,
)
from metitarski_judgment import (
    DomainContext, MetiTarskiEngine,
    engine_outcome_status, engine_outcome_is_checked, engine_outcome_recipe, engine_outcome_prove_result,
    ENGINE_PROVED_CHECKED, ENGINE_REFUSED_DOMAIN,
    DEP_EXTERNAL, EVIDENCE_CHECKED,
)


def test_real_vars_and_exact_rationals() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var x_again = Real("x", ctx)
    assert_true(x == x_again)

    var vars = Reals("a b c", ctx)
    assert_equal(len(vars), 3)
    assert_false(vars[0] == vars[1])

    var half = RatVal(1, 2, ctx)
    var r = Rational(Integer(1), Integer(2))
    assert_true(half == RealVal(r, ctx))
    assert_true(half == RealVal("0.5", ctx))
    assert_true(half == RealVal(".5", ctx))
    assert_true(half == RealVal("1/2", ctx))
    assert_true(RatVal(-1, 100000, ctx) == RealVal("-1e-5", ctx))
    assert_true(RatVal(63, 20, ctx) == RealVal("3.15", ctx))
    with assert_raises():
        _ = RealVal("", ctx)
    with assert_raises():
        _ = RealVal("1/0", ctx)
    with assert_raises():
        _ = RealVal("not_a_number", ctx)
    assert_true(String(x + 1).byte_length() > 0)


def test_exp_sin_cos_ln_proofs() raises:
    var ctx = Context()
    var x = Real("x", ctx)

    assert_true(prove(exp(x) >= 1 + x).get[0]().value.copy().is_proved())
    assert_true(prove(sin(x) <= x, assume=[x >= 0]).get[0]().value.copy().is_proved())
    assert_true(prove(Implies(x >= 0, sin(x) <= x)).get[0]().value.copy().is_proved())
    assert_true(prove(cos(x) >= 1 - x**2 / 2).get[0]().value.copy().is_proved())
    assert_true(prove(ln(x) <= x - 1, assume=[x > 0]).get[0]().value.copy().is_proved())


def test_special_functions_and_combinators() raises:
    var ctx = Context()
    var x = Real("x", ctx)

    assert_true(prove(Abs(x) >= 0).get[0]().value.copy().is_proved())
    assert_true(prove(cosh(x) >= 1).get[0]().value.copy().is_proved())
    assert_true(prove(And(tanh(x) >= -1, tanh(x) <= 1)).get[0]().value.copy().is_proved())
    assert_true(prove(sqrt(x) >= 0, assume=[x >= 0]).get[0]().value.copy().is_proved())
    assert_true(prove(pi(ctx) > RatVal(314, 100, ctx)).get[0]().value.copy().is_proved())
    assert_true(prove(Min(x, x + 1) <= x).get[0]().value.copy().is_proved())
    assert_true(prove(Max(x, -x) >= 0).get[0]().value.copy().is_proved())

    # Interval helper + exact Rational literal arithmetic.
    var half = Rational(Integer(1), Integer(2))
    assert_true(prove(exp(x) >= 1 + x + half * x**2, assume=[x.between(0, 1)]).get[0]().value.copy().is_proved())

    # Disjunction, negation, equality/disequality, and staged proving.
    var y = Real("y", ctx)
    assert_true(prove(Or(y <= 0, y > 0)).get[0]().value.copy().is_proved())
    assert_true(prove(Implies(Eq(y, 2), y * y >= 4)).get[0]().value.copy().is_proved())
    assert_true(prove(Implies(y > 0, Ne(y, 0))).get[0]().value.copy().is_proved())
    assert_true(prove(Not(y * y < 0)).get[0]().value.copy().is_proved())
    assert_true(prove(arctan(x) <= x, assume=[x >= 0], staged=True).get[0]().value.copy().is_proved())


def test_counterexample_and_context_safety() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var bad = prove(exp(x) >= 2 + x).get[0]().value.copy()
    assert_true(bad.is_counterexample())
    assert_false(Bool(prove_result_proof(bad)))

    # Combining expressions or formulas from different Contexts must raise.
    var ctx2 = Context()
    var y = Real("y", ctx2)
    with assert_raises():
        _ = x + y
    with assert_raises():
        _ = (x >= 0) & (y >= 0)
    with assert_raises():
        _ = prove(x >= 0, assume=[y >= 0]).get[0]().value.copy()


def test_solver_push_pop_and_decimal_intervals() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var s = Solver(ctx, ProverConfig(max_given=200))

    s.assume(x >= 0)
    assert_equal(s.num_assumptions(), 1)
    assert_true(s.prove(sin(x) <= x).get[0]().value.copy().is_proved())

    s.push()
    s.add(x <= 1)
    assert_equal(s.num_assumptions(), 2)
    assert_true(s.prove(exp(x - x**2) <= 1 + x).get[0]().value.copy().is_proved())
    s.pop()
    assert_equal(s.num_assumptions(), 1)

    with assert_raises():
        s.pop()

    s.reset()
    assert_equal(s.num_assumptions(), 0)
    s.assume(x.between(".1", ".5"))
    assert_true(s.prove_staged(exp(x) < pi(ctx)).get[0]().value.copy().is_proved())

    with assert_raises():
        _ = Solver(ctx, ProverConfig(max_given=0))


def test_judgment_high_level_prove_checked() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)
    var engine = MetiTarskiEngine()

    # Refused without declaring real(x) (Gate MT-G5).
    var empty_vars = List[Expr]()
    var refused = engine.prove_checked(exp(x) > 0, real_vars=empty_vars).get[0]().value.copy()
    assert_equal(engine_outcome_status(refused), ENGINE_REFUSED_DOMAIN)
    assert_false(Bool(engine_outcome_recipe(refused)))
    assert_false(Bool(engine_outcome_prove_result(refused)))

    # Native checked proof with real(x) certified (Gate MT-G6).
    var out1 = engine.prove_checked(cos(x) - 1 + x**2 / 2 >= 0, real_vars=[x]).get[0]().value.copy()
    assert_equal(engine_outcome_status(out1), ENGINE_PROVED_CHECKED)
    var rec1 = engine_outcome_recipe(out1).value().copy()
    assert_true(rec1.verified)
    assert_equal(rec1.evidence_level, EVIDENCE_CHECKED)
    assert_false(rec1.has_external_claims())

    # Multivariate checked proof with assumptions and explicit DEP_EXTERNAL tagging.
    var out2 = engine.prove_checked(
        RatVal(1, 2, ctx) * ln(x / y) > (x - y) / (x + y),
        real_vars=[x, y],
        assume=[y > 0, y < x],
    ).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(out2))
    var rec2 = engine_outcome_recipe(out2).value().copy()
    assert_true(rec2.has_external_claims())
    assert_true(rec2.has_dependency_class(DEP_EXTERNAL))

    # DomainContext.declare_real(Expr) rejects compound expressions.
    var dctx = DomainContext()
    with assert_raises():
        dctx.declare_real(x + 1)

    # Solver overload of prove_checked.
    var s = Solver(ctx)
    s.assume(x >= 0)
    assert_true(engine_outcome_is_checked(engine.prove_checked(s, sin(x) <= x, real_vars=[x]).get[0]().value.copy()))


def test_user_functions_and_axioms() raises:
    var ctx = Context()
    var f = Function("my_fn", ctx)
    var g = Function("my_def", ctx)
    var u = AxiomVar("u", ctx)
    var x = Real("x", ctx)

    # 1. Horn lower/upper bound axioms on a user-defined function (`add_lower_bound` / `add_upper_bound`).
    var s = Solver(ctx, ProverConfig(max_given=100))
    s.add_lower_bound("my_fn_lb", f(u), u**2 + 1)
    assert_equal(s.num_axioms(), 2)
    assert_true(s.prove(f(x) > 0).get[0]().value.copy().is_proved())

    # Scoped axiom push/pop.
    s.push()
    s.add_upper_bound("my_fn_ub", f(u), u**2 + 2)
    assert_equal(s.num_axioms(), 4)
    assert_true(s.prove(f(x) <= x**2 + 2).get[0]().value.copy().is_proved())
    s.pop()
    assert_equal(s.num_axioms(), 2)

    # 2. Equational definition via `add_axiom` (discharged by paramodulation/demodulation).
    s.add_axiom("my_def_eq", Eq(g(u), u**2 + 1))
    assert_true(s.prove(g(x) > 0).get[0]().value.copy().is_proved())

    # 3. Direct `prove(..., axioms=...)` with `LowerBoundAxiom`.
    var axs = LowerBoundAxiom("my_fn_lb", f(u), u**2 + 1)
    assert_true(prove(f(x) >= 1, axioms=axs).get[0]().value.copy().is_proved())


def test_formula_writable_variadic_and_overloads() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var half = Rational(Integer(1), Integer(2))

    # Formula Writable formatting.
    var f1 = x >= 0
    var f2 = Implies(f1, sin(x) <= x)
    var s1 = String(f1)
    var s2 = String(f2)
    assert_true(s1.find("<=") >= 0)
    assert_true(s2.find("=>") >= 0)
    assert_true(String(~(x < 0)).find("~(") >= 0)

    # Variadic And / Or (3+ positional arguments).
    var conj3 = And(x >= 0, x <= 1, exp(x) >= 1)
    assert_true(String(conj3).find("&") >= 0)
    assert_true(prove(Or(x < 0, Eq(0, x), x > 0)).get[0]().value.copy().is_proved())

    # Reflected & symmetric overloads: RealVal(Integer), Min/Max(Int/Rational, Expr), Eq/Ne(Int, Expr).
    assert_true(RealVal(Integer(5), ctx) == RealVal(5, ctx))
    assert_true(prove(Min(0, x) <= 0).get[0]().value.copy().is_proved())
    assert_true(prove(Max(0, x) >= 0).get[0]().value.copy().is_proved())
    assert_true(prove(Min(half, x) <= half).get[0]().value.copy().is_proved())
    assert_true(prove(Max(half, x) >= half).get[0]().value.copy().is_proved())
    assert_true(prove(Implies(Eq(2, x), x * x >= 4)).get[0]().value.copy().is_proved())
    assert_true(prove(Implies(x > 0, Ne(0, x))).get[0]().value.copy().is_proved())

    # Symmetric inequality helpers for literals on the left (`Le(0, x)`, `Lt(0, x)`, etc.) and reflected arithmetic (`1 + x`).
    assert_true(prove(sin(x) <= x, assume=[Le(0, x)]).get[0]().value.copy().is_proved())
    assert_true(prove(ln(x) <= x - 1, assume=[Lt(0, x)]).get[0]().value.copy().is_proved())
    assert_true(prove(Ge(1, cos(x))).get[0]().value.copy().is_proved())
    assert_true(prove(Gt(2, cos(x))).get[0]().value.copy().is_proved())
    assert_true(prove(1 + x <= exp(x)).get[0]().value.copy().is_proved())


def test_high_level_check_sat_refute_and_format_proof() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)

    # 4-tier RCFEngine directly on high-level Formula constraints.
    var rcf = RCFEngine()
    assert_equal(check_sat(rcf, [x > 0]), RCF_SAT)
    assert_equal(check_sat(rcf, [x > 2, x <= 1]), RCF_UNSAT)
    assert_equal(check_sat(rcf, [Eq(x**2, 2), x > 0, x**2 >= 3]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)
    assert_equal(check_sat(rcf, [(x - y) ** 2 + 1 <= 0]), RCF_UNSAT)
    assert_true(rcf.stats.smt_unsats >= 1)

    # Solver.check_sat() on active assumptions.
    var s = Solver(ctx)
    s.assume(x > 2)
    s.assume(x <= 1)
    assert_equal(s.check_sat(), RCF_UNSAT)

    # Concrete counterexample witness extraction via refute(...) and Solver.refute(...).
    var wit_opt = refute(exp(x) >= 2 + x)
    assert_true(Bool(wit_opt))
    if case .Some(wit) = wit_opt:
        assert_true("x" in wit)
        var xv = wit["x"]
        assert_true(f64_exp(xv) < 2.0 + xv)

    s.reset()
    s.assume(x > 0)
    var wit2 = s.refute(sin(x) >= x)
    assert_true(Bool(wit2))

    # Human-readable proof cone formatting.
    var res = prove(exp(x) >= 1 + x).get[0]().value.copy()
    assert_true(res.is_proved())
    var trace = ctx.format_proof(res)
    assert_true(trace.find("ASSUME") >= 0)
    assert_true(trace.find("$false") >= 0)
    assert_equal(trace, format_proof(ctx, res))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
