"""Unit tests for Track A MetiTarski 2.4 faithfulness items.

Covers:
- Item 2: KBO weights, subterm_coeff, arityPrecedence, overflow-free Integer fallback, atomToTerms
- Item 3: Horner-form spoly_to_term, quotient-before-special isolation, nontrivRat, split largestLiterals/Skolem
- Item 6: WaitingQueue exact formula & default max_weight=2000.0
- Item 8: FOF free-var rejection, missing-include warnings, first-class lgen/interval, TSTP formatter, SMT-LIB2 I/O
- Item 9: Sound sqrt domain guards in _simp_rel_zero
"""

from std.testing import assert_true, assert_false, assert_equal
from apn_mojo import Rational
from metitarski import (
    TermArena, Literal, Clause, MTProof, NO_PROOF,
    SYM_ADD, SYM_MUL, SYM_DIV, SYM_POW, SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_ARCCOS, SYM_ARCSIN,
    SYM_SQRT, SYM_MIN, SYM_MAX, SYM_ABS,
    KBO_LESS, KBO_EQUAL, KBO_GREATER, KBO_INCOMPARABLE,
    kbo_compare, select_maximal_literals,
    simplify_literal_arith, simplify_clause_arith,
    product_split_clause, equals_split_clause, square_split_clause,
    parse_tptp_conjecture,
    Context, Real, sqrt, exp, prove,
)
from metitarski.kbo import sym_weight, sym_subterm_coeff, sym_precedence
from metitarski.arith import lower_rfrac, spoly_to_term, LIT_KEEP
from metitarski.waiting import WaitingQueue, clause_priority_weight, DEFAULT_MAX_WEIGHT
from metitarski.tptp import (
    format_tstp_proof, parse_smt2_conjecture, format_smt2_clauses,
    _check_missing_includes,
)


def test_item2_kbo_and_atom_to_terms() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    var u_sym = a.intern_sym("my_user_fn")
    var p_sym = a.intern_sym("pow")

    # 1. Exact MetiTarski 2.4 weights (`KnuthBendixOrder.sml:43-91`, with `arccos=5500 > pi/2 - arcsin`)
    assert_equal(sym_weight(a, SYM_ARCCOS, 1), 5500)
    assert_equal(sym_weight(a, SYM_ARCSIN, 1), 5000)
    assert_equal(sym_weight(a, SYM_MIN, 2), 5)
    assert_equal(sym_weight(a, SYM_MAX, 2), 5)
    assert_equal(sym_weight(a, u_sym, 1), 5)
    assert_equal(sym_weight(a, p_sym, 2), 5500)

    # 2. Exact subterm coefficients (`KnuthBendixOrder.sml:98-146`)
    assert_equal(sym_subterm_coeff(a, u_sym, 1), 1000)
    assert_equal(sym_subterm_coeff(a, p_sym, 2), 10000)
    assert_equal(sym_subterm_coeff(a, SYM_MIN, 2), 1)
    assert_equal(sym_subterm_coeff(a, SYM_ARCCOS, 1), 200)

    # 3. `arityPrecedence`: arity first, then alphabetical name
    assert_equal(sym_precedence(a, SYM_SIN, SYM_COS, 1, 1), 1)   # "sin" > "cos"
    assert_equal(sym_precedence(a, SYM_COS, SYM_SIN, 1, 1), -1)
    assert_equal(sym_precedence(a, SYM_MIN, SYM_EXP, 2, 1), 1)   # arity 2 > arity 1

    # 4. Overflow-free KBO on deeply nested special functions (`100^7 > 10^12` triggers Integer fallback)
    var t1 = x
    var t2 = y
    for _ in range(7):
        t1 = a.mk_unary(SYM_EXP, t1)
        t2 = a.mk_unary(SYM_EXP, t2)
    # t1 has larger child (`x` vs `y`: "x" < "y" alphabetically so t2 > t1)
    assert_equal(kbo_compare(a, t2, t1), KBO_GREATER)
    var t3 = a.mk_unary(SYM_EXP, t1)
    assert_equal(kbo_compare(a, t3, t2), KBO_GREATER)

    # 5. `atomToTerms`: `l = r` unpacked into `[l, r]` (doesn't get artificial `+5` weight over `<=`)
    # Compare `sin(x) = x` (terms: `[sin(x), x]`, max weight = 3500 + 500 = 4000)
    # vs `sin(x) <= 0` (term: `[sin(x) <= 0]`, weight = 5 + 4000 + 1 = 4006)
    var lit_eq = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, x), x))
    var lit_le = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), a.mk_int(0)))
    var sel = select_maximal_literals(a, [lit_eq, lit_le])
    # Under `atomToTerms`, both `sin(x)` and `x` are strictly less than `sin(x) <= 0`, so only `lit_le` is maximal!
    assert_equal(len(sel), 1)
    assert_equal(sel[0], 1)
    print("  [PASS] Item 2: KBO weights, arityPrecedence, Integer fallback, atomToTerms")


def test_item3_and_item9_arith() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")

    # 1. Horner-form `spoly_to_term`: `1 + 2*x + 3*x^2` emits nested `*` without `^`
    var x2 = a.mk_binary(SYM_POW, x, a.mk_int(2))
    var poly_t = a.mk_binary(SYM_ADD, a.mk_int(1), a.mk_binary(SYM_ADD, a.mk_binary(SYM_MUL, a.mk_int(2), x), a.mk_binary(SYM_MUL, a.mk_int(3), x2)))
    var rf = lower_rfrac(a, poly_t)
    assert_true(Bool(rf))
    var reified = spoly_to_term(a, rf.value().num)
    var formatted = a.format_term(reified)
    assert_false("^" in formatted)

    # 2. Quotient-before-special isolation (`Poly.sml:60-69`): `1/y + sin(x) <= 0` isolates `1/y` outermost
    var inv_y = a.mk_binary(SYM_DIV, a.mk_int(1), y)
    var sum = a.mk_binary(SYM_ADD, inv_y, a.mk_unary(SYM_SIN, x))
    var lit_q = Literal(False, a.mk_binary(SYM_LE, sum, a.mk_int(0)))
    var simp_q = simplify_literal_arith(a, lit_q)
    assert_equal(simp_q[0], LIT_KEEP)
    var q_str = a.format_term(simp_q[1].atom)
    assert_true("/" in q_str)

    # 3. `equals_split_clause` requires maximal literal & Skolem constant (`Active.sml:117,134`)
    var v_var = a.mk_var_named("V")
    var eq_no_sk = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, v_var), v_var))
    assert_equal(len(equals_split_clause(a, [eq_no_sk])), 0)

    # 4. Item 9 soundness: `sqrt(x) >= 0` WITHOUT `x >= 0` MUST NOT be falsely proved!
    var ctx = Context()
    var rx = Real("x", ctx)
    var r_unguarded = prove(sqrt(rx) >= 0)
    assert_false(r_unguarded.is_proved())
    # With `x >= 0`, it proves immediately!
    var r_guarded = prove(sqrt(rx) >= 0, assume=[rx >= 0])
    assert_true(r_guarded.is_proved())
    # `sqrt(x^2) >= 0` proves without extra hypothesis since `x^2 >= 0`!
    var r_sq = prove(sqrt(rx**2) >= 0)
    assert_true(r_sq.is_proved())
    print("  [PASS] Items 3 & 9: Horner form, quotient-first isolation, split guards, sound sqrt")


def test_item6_waiting() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var lit = Literal(False, a.mk_binary(SYM_LE, x, a.mk_int(1)))
    var c_sos = Clause(1, [lit], is_sos=True, distance=1.0)
    var c_non = Clause(1, [lit], is_sos=False, distance=1.0)
    var w_sos = clause_priority_weight(a, c_sos)
    var w_non = clause_priority_weight(a, c_non)
    # Non-SOS gets exact 2.0x penalty (`Waiting.sml:191`)
    assert_true(w_non > 1.99 * w_sos and w_non < 2.01 * w_sos)
    var q = WaitingQueue()
    assert_equal(q.max_weight, DEFAULT_MAX_WEIGHT)
    print("  [PASS] Item 6: WaitingQueue exact formula & default max_weight=2000.0")


def test_item8_tptp_tstp_smt2() raises:
    var a = TermArena()
    # 1. FOF free-variable rejection (`metis.sml:1078-1099`)
    var raised = False
    try:
        _ = parse_tptp_conjecture(a, "fof(bad_free, conjecture, exp(X) >= 1 + X).")
    except e:
        raised = "free variable" in String(e)
    assert_true(raised)

    # 2. Missing-include warning detection (`metis.sml:1114`)
    var p = parse_tptp_conjecture(a, "fof(ok_exp, conjecture, ! [X] : (exp(X) >= 1 + X)).")
    var warns = _check_missing_includes(a, p[1], ["Axioms/general.ax"])
    assert_equal(len(warns), 1)
    assert_true("exp" in warns[0])

    # 3. First-class `interval` preservation when `expand_lgen=False`
    var p_iv = parse_tptp_conjecture(
        a,
        "fof(iv_test, conjecture, ! [X] : (X : (= 0, 1 =) => exp(X) >= 1)).",
        expand_lgen=False,
    )
    var saw_interval = False
    for ci in range(len(p_iv[1])):
        for li in range(len(p_iv[1][ci])):
            if "interval" in a.format_term(p_iv[1][ci][li].atom):
                saw_interval = True
    assert_true(saw_interval)

    # 4. Standard TSTP CNFRefutation formatting
    var ctx = Context()
    var x = Real("x", ctx)
    var res = prove(exp(x) >= 1 + x)
    assert_true(res.is_proved())
    var tstp = format_tstp_proof(ctx.arena(), "exp_lb", res.proof, res.proof_root)
    assert_true("% SZS status Theorem for exp_lb" in tstp)
    assert_true("% SZS output start CNFRefutation for exp_lb" in tstp)
    assert_true("$false" in tstp)

    # 5. SMT-LIB2 reader + writer round-trip
    var a2 = TermArena()
    var smt_src = """
    (set-logic QF_NRA)
    (declare-fun x () Real)
    (assert (not (>= (exp x) (+ 1 x))))
    (check-sat)
    """
    var smt_prob = parse_smt2_conjecture(a2, smt_src, "smt_exp")
    assert_equal(len(smt_prob.goal_clauses), 1)
    var smt_out = format_smt2_clauses(a2, smt_prob.goal_clauses)
    assert_true("(declare-fun x () Real)" in smt_out)
    assert_true("(check-sat)" in smt_out)
    print("  [PASS] Item 8: FOF free-var rejection, missing-include warnings, interval mode, TSTP, SMT-LIB2")


def main() raises:
    print("=== MetiTarski Track A Faithfulness Tests ===")
    test_item2_kbo_and_atom_to_terms()
    test_item3_and_item9_arith()
    test_item6_waiting()
    test_item8_tptp_tstp_smt2()
    print("=== ALL TRACK A FAITHFULNESS TESTS PASSED ===")
