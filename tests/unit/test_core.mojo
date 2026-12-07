"""Unit tests for term arena, unification, extended KBO, and guarded arithmetic normalization."""

from std.testing import assert_equal, assert_true, assert_false, TestSuite
from apn_mojo import Integer, Rational
from metitarski.kbo import KBOStats, _capture_exact_failure
from metitarski.rewrite import rewrite_neq_convs_one_step
from metitarski import (
    TermArena, Subst, Literal, Clause, LiteralNet,
    TermId, kbo_compare, select_maximal_literals, kbo_error_message,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_POW, SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_ARCTAN,
    kbo_compare, KBO_GREATER, KBO_LESS, KBO_EQUAL, select_maximal_literals,
    simplify_clause_arith, simplify_clause_arith,
    product_split_clause, product_split_clause, clause_subsumes,
)


def test_hash_consing_and_unification() raises:
    var a = TermArena()
    var x = a.mk_var_named("X")
    var y = a.mk_var_named("Y")
    var sx = a.fresh_skolem("x")
    var exp_x = a.mk_unary(SYM_EXP, x)
    var exp_sx = a.mk_unary(SYM_EXP, sx)
    assert_equal(exp_x, a.mk_unary(SYM_EXP, x))

    var t1 = a.mk_binary(SYM_LE, y, exp_x)
    var t2 = a.mk_binary(SYM_LE, a.mk_int(1), exp_sx)
    var subst = Subst()
    assert_true(a.unify(t1, t2, subst))
    assert_equal(a.apply_subst(t1, subst), t2)

    # Occurs check rejects X = exp(X).
    var s2 = Subst()
    assert_false(a.unify(x, exp_x, s2))


def test_kbo_subterm_coefficients() raises:
    var a = TermArena()
    var x = a.mk_var_named("X")
    var y = a.mk_var_named("Y")
    var ln_x = a.mk_unary(SYM_LN, x)
    # Rational bound (X + 5)*(X - 1) / (4*X + 2) has 3 occurrences of X, while ln(X) has 1.
    # Ludwig-Waldmann subterm_coeff(ln) = 100 ensures ln(X) >_KBO rational bound!
    var num = a.mk_binary(SYM_MUL, a.mk_binary(SYM_ADD, x, a.mk_int(5)), a.mk_binary(SYM_SUB, x, a.mk_int(1)))
    var den = a.mk_binary(SYM_ADD, a.mk_binary(SYM_MUL, a.mk_int(4), x), a.mk_int(2))
    var bound = a.mk_binary(SYM_DIV, num, den)
    assert_equal(kbo_compare(a, ln_x, bound).get[0]().value.copy(), KBO_GREATER)

    var lit_ln = Literal(False, a.mk_binary(SYM_LE, ln_x, y))
    var lit_bd = Literal(True, a.mk_binary(SYM_LE, bound, y))
    var sel = select_maximal_literals(a, [lit_bd, lit_ln]).get[0]().value.copy()
    assert_equal(len(sel), 1)
    assert_equal(sel[0], 1)


def test_checked_kbo_results() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    var comparison = kbo_compare(a, x, y)
    assert_true(comparison.is_ok())
    assert_equal(comparison.get[0]().value, KBO_LESS)

    var selection = select_maximal_literals(a, [Literal(False, x)])
    assert_true(selection.is_ok())
    assert_equal(len(selection.get[0]().value), 1)

    def injected_failure() raises -> KBOStats:
        raise Error("injected exact failure")

    var failed = _capture_exact_failure(TermId(7), injected_failure)
    assert_true(failed.is_err())
    var message = kbo_error_message(failed.get[1]().value)
    assert_true("Exact KBO evaluation failed" in message)
    assert_true("injected exact failure" in message)
    assert_true("term 7" in message)


def test_checked_rewrite_and_index_results() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var exp_x = a.mk_unary(SYM_EXP, x)
    var zero = a.mk_int(0)
    var neq = Literal(True, a.mk_binary(SYM_EQ, exp_x, x))
    var sibling = Literal(False, a.mk_binary(SYM_LE, exp_x, zero))
    var rewritten = rewrite_neq_convs_one_step(a, [neq, sibling])
    assert_true(rewritten.is_ok())
    if case .Some(lits) = rewritten.get[0]().value:
        assert_equal(len(lits), 2)
        assert_equal(lits[1].atom, a.mk_binary(SYM_LE, x, zero))
    else:
        assert_true(False)

    var net = LiteralNet()
    var inserted = net.insert_clause(a, 0, Clause(0, [sibling]))
    assert_true(inserted.is_ok())
    var candidates = net.query_complementary(a, Clause(1, [Literal(True, sibling.atom)]))
    assert_true(candidates.is_ok())
    assert_equal(candidates.get[0]().value, [0])


def test_checked_arithmetic_results() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var ln_x = a.mk_unary(SYM_LN, x)
    var lhs = a.mk_binary(SYM_MUL, a.mk_int(-2), ln_x)
    var lit = Literal(False, a.mk_binary(SYM_LE, lhs, a.mk_int(4)))
    var simplified = simplify_clause_arith(a, [lit])
    assert_true(simplified.is_ok())
    if case .Some(lits) = simplified.get[0]().value:
        assert_equal(len(lits), 1)
    else:
        assert_true(False)

    var y = a.fresh_skolem("y")
    var z = a.fresh_skolem("z")
    var product = a.mk_binary(SYM_MUL, a.mk_unary(SYM_EXP, x), y)
    var product_lit = Literal(False, a.mk_binary(SYM_LE, product, z))
    var splits = product_split_clause(a, [product_lit])
    assert_true(splits.is_ok())
    assert_equal(len(splits.get[0]().value), 3)


def test_arith_isolation_and_scalar_guards() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var ln_x = a.mk_unary(SYM_LN, x)
    # `-2 * ln(x) <= 4` should isolate to `-2 <= ln(x)`!
    var lhs = a.mk_binary(SYM_MUL, a.mk_int(-2), ln_x)
    var lit = Literal(False, a.mk_binary(SYM_LE, lhs, a.mk_int(4)))
    var res = simplify_clause_arith(a, [lit]).get[0]().value.copy()
    assert_true(Bool(res))
    var out = res.value().copy()
    assert_equal(len(out), 1)
    assert_equal(a.arg(out[0].atom, 1), ln_x)
    assert_equal(a.rat_value(a.arg(out[0].atom, 0)), Rational(-2))

    # Guarded fraction flattening: `(1 / x) * (1 / x) <= 1` MUST preserve `x = 0` guard!
    var inv_x = a.mk_binary(SYM_DIV, a.mk_int(1), x)
    var prod = a.mk_binary(SYM_MUL, inv_x, inv_x)
    var lit_div = Literal(False, a.mk_binary(SYM_LE, prod, a.mk_int(1)))
    var res_div = simplify_clause_arith(a, [lit_div]).get[0]().value.copy()
    assert_true(Bool(res_div))
    var out_div = res_div.value().copy()
    # Expect both the flattened inequality AND the `x = 0` guard literal!
    var has_eq_zero = False
    for i in range(len(out_div)):
        if a.nodes[Int(out_div[i].atom)].sym == SYM_EQ and not out_div[i].negated:
            has_eq_zero = True
    assert_true(has_eq_zero)


def test_product_splitting() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var atan_x = a.mk_unary(SYM_ARCTAN, x)
    var fac = a.mk_binary(SYM_ADD, a.mk_int(1), a.mk_binary(SYM_POW, x, a.mk_int(2)))
    var prod = a.mk_binary(SYM_MUL, atan_x, fac)
    var lit = Literal(False, a.mk_binary(SYM_LE, prod, x))
    var branches = product_split_clause(a, [lit]).get[0]().value.copy()
    assert_equal(len(branches), 3)


def test_phase_b_poly_sml_parity() raises:
    """Verify Phase B Poly.sml parity: pi-multiple trig folding, SYM_POW > 36, cancel_common
    with Scalar guards, and quotient-preserving isolation.
    """
    from metitarski import SYM_SIN, SYM_COS, SYM_PI, SYM_DIV, SYM_EQ, SYM_SUB, lower_rfrac

    var a = TermArena()
    var pi_t = a.mk_const(SYM_PI)
    # 1. Integer & half-integer multiples of pi: `sin(2*pi) = 0`, `cos(3*pi) = -1`, `cos(4*pi) = 1`.
    var two_pi = a.mk_binary(SYM_MUL, a.mk_int(2), pi_t)
    var three_pi = a.mk_binary(SYM_MUL, a.mk_int(3), pi_t)
    var four_pi = a.mk_binary(SYM_MUL, a.mk_int(4), pi_t)
    var lit_sin = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, two_pi), a.mk_int(0)))
    assert_false(Bool(simplify_clause_arith(a, [lit_sin]).get[0]().value.copy()))  # tautology 0 = 0!
    var lit_cos3 = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_COS, three_pi), a.mk_int(-1)))
    assert_false(Bool(simplify_clause_arith(a, [lit_cos3]).get[0]().value.copy()))  # tautology -1 = -1!
    var lit_cos4 = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_COS, four_pi), a.mk_int(1)))
    assert_false(Bool(simplify_clause_arith(a, [lit_cos4]).get[0]().value.copy()))  # tautology 1 = 1!

    # 2. High exponent expansion `(1 - t/60)^60` (`exp-362-60*`, cap raised from 36 to 128).
    var t = a.fresh_skolem("t")
    var base = a.mk_binary(SYM_SUB, a.mk_int(1), a.mk_binary(SYM_DIV, t, a.mk_int(60)))
    var p60 = a.mk_binary(SYM_POW, base, a.mk_int(60))
    var rf60 = lower_rfrac(a, p60)
    assert_true(Bool(rf60))
    assert_equal(len(rf60.value().num.terms), 61)

    # 3. `cancel_common`: `(x * (x + 1)) / (x * (x + 2))` cancels `x` while preserving `x = 0` guard!
    var x = a.fresh_skolem("x")
    var num = a.mk_binary(SYM_MUL, x, a.mk_binary(SYM_ADD, x, a.mk_int(1)))
    var den = a.mk_binary(SYM_MUL, x, a.mk_binary(SYM_ADD, x, a.mk_int(2)))
    var q_canc = a.mk_binary(SYM_DIV, num, den)
    var rf_c = lower_rfrac(a, q_canc)
    assert_true(Bool(rf_c))
    assert_equal(len(rf_c.value().num.terms), 2)
    assert_equal(len(rf_c.value().den.terms), 2)
    var has_x_guard = False
    for gi in range(len(rf_c.value().guards)):
        if rf_c.value().guards[gi] == x:
            has_x_guard = True
    assert_true(has_x_guard)

    # 4. Quotient-preserving isolation: `1/sin(x) - 3 <= 0` keeps `1/sin(x) <= 3` with `sin(x)=0` guard!
    var sx = a.mk_unary(SYM_SIN, x)
    var inv_sx = a.mk_binary(SYM_DIV, a.mk_int(1), sx)
    var lit_q = Literal(False, a.mk_binary(SYM_LE, a.mk_binary(SYM_SUB, inv_sx, a.mk_int(3)), a.mk_int(0)))
    var res_q = simplify_clause_arith(a, [lit_q]).get[0]().value.copy()
    assert_true(Bool(res_q))
    var has_isolated_div = False
    for li in range(len(res_q.value())):
        var at = res_q.value()[li].atom
        if a.nodes[Int(at)].sym == SYM_LE and a.nodes[Int(a.arg(at, 0))].sym == SYM_DIV:
            has_isolated_div = True
    assert_true(has_isolated_div)
    print("  [PASS] Phase B Poly.sml parity (pi-folding, pow 60, cancel_common + guards, quotient isolation)")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
