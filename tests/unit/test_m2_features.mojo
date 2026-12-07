"""Milestone M2 tests: Tier-1.5 Sturm RCF, SplitStack backtracking (MT-G7),
Pre-flight counterexample refutation (MT-G4), and extended special-function families.
"""

from std.testing import assert_true, assert_equal, TestSuite
from metitarski import (
    TermArena, Literal, RCFEngine, RCF_UNSAT, RCF_SAT,
    Prover, ProverConfig, prove_staged, parse_tptp_conjecture,
    prove_result_status, prove_result_proof, prove_result_proof_root,
    STATUS_PROVED, STATUS_COUNTEREXAMPLE,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_POW, SYM_LE,
)


def test_sturm_univariate_tier() raises:
    """Tier-1.5 poly_mojo 1D CAD refutes univariate degree >= 2 polynomials with ZERO SMT calls!"""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var two = a.mk_int(2)
    var five = a.mk_int(5)

    var rcf = RCFEngine()
    # x^2 - 4x + 5 <= 0 is UNSAT everywhere (discriminant < 0), NOT caught by simple even-power check!
    var x2 = a.mk_binary(SYM_POW, x, two)
    var p1 = a.mk_binary(SYM_ADD, a.mk_binary(SYM_SUB, x2, a.mk_binary(SYM_MUL, a.mk_int(4), x)), five)
    var c1 = Literal(False, a.mk_binary(SYM_LE, p1, zero))
    assert_equal(rcf.check_sat(a, [[c1]]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)
    assert_true(rcf.stats.sturm_unsats >= 1)

    # Bounded interval Sturm: 0 <= x <= 2 & x^3 - 3x - 5 >= 0 is UNSAT (max on [0,2] is -3 < 0)!
    var x3 = a.mk_binary(SYM_POW, x, a.mk_int(3))
    var p2 = a.mk_binary(SYM_SUB, a.mk_binary(SYM_SUB, x3, a.mk_binary(SYM_MUL, a.mk_int(3), x)), five)
    var h_lo = Literal(False, a.mk_binary(SYM_LE, zero, x))
    var h_hi = Literal(False, a.mk_binary(SYM_LE, x, two))
    var c2 = Literal(False, a.mk_binary(SYM_LE, zero, p2))
    assert_equal(rcf.check_sat(a, [[h_lo], [h_hi], [c2]]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)
    assert_true(rcf.stats.sturm_unsats >= 2)
    print("  [PASS] Tier-1.5 Sturm refuted deg-2 and bounded deg-3 with 0 SMT calls | sturm_unsats:", rcf.stats.sturm_unsats)


def test_preflight_counterexample_refutation() raises:
    """Gate MT-G4: False special-function inequalities are refuted in < 1 ms with 0 SMT calls!"""
    var false_problems: List[String] = [
        "fof(f1, conjecture, ! [X] : (cos(X) >= 1 - X^2/2 + X^4/25)).",
        "fof(f2, conjecture, ! [X] : (0 < X => exp(X) <= 1 + X + X^2/2)).",
        "fof(f3, conjecture, ! [X] : (0 < X => ln(1 + X) >= X)).",
        "fof(f4, conjecture, ! [X] : (0 < X => sin(X) >= X)).",
        "fof(f5, conjecture, ! [X] : (0 < X => arctan(X) >= X)).",
        "fof(f6, conjecture, ! [X] : (0 < X => sinh(X) <= X)).",
        "fof(f7, conjecture, ! [X] : (0 < X => cosh(X) <= 1 + X^2/3)).",
        "fof(f8, conjecture, ! [X] : (0 < X => tanh(X) >= X)).",
        "fof(f9, conjecture, ! [X] : ((0 < X & X < 1) => tan(X) <= X)).",
        "fof(f10, conjecture, ! [X] : (0 < X => sqrt(X) >= (X + 1)/2)).",
        "fof(f11, conjecture, ! [X] : (0 < X => cbrt(X) >= (X + 2)/3)).",
        "fof(f12, conjecture, ! [X, Y] : ((0 < X & 0 < Y) => exp(X + Y) <= exp(X) + exp(Y))).",
    ]
    for i in range(len(false_problems)):
        var a = TermArena()
        var parsed = parse_tptp_conjecture(a, false_problems[i])
        var prover = Prover(ProverConfig(max_given=50))
        var res = prover.prove(a, parsed[1]).get[0]().value.copy()
        assert_true(res.is_counterexample())
        assert_equal(res.rcf_stats.smt_calls, 0)
    print("  [PASS] Gate MT-G4: All", len(false_problems), "false conjectures refuted pre-flight with 0 SMT calls")


def test_split_stack_backtracking_and_minmax() raises:
    """Gate MT-G7: Disjunctive / piecewise case-splitting with SplitStack backtracking."""
    # Piecewise hypothesis: (X <= -1 | 1 <= X) => exp(abs(X)) >= 2
    var src1 = "fof(split_disj, conjecture, ! [X] : ((X <= -1 | 1 <= X) => exp(abs(X)) >= 2))."
    var a1 = TermArena()
    var p1 = parse_tptp_conjecture(a1, src1)
    var r1 = prove_staged(a1, p1[1]).get[0]().value.copy()
    assert_true(r1.is_proved())
    var cone1 = prove_result_proof(r1).value().extract_cone(prove_result_proof_root(r1))
    assert_true(len(cone1) >= 3)
    print("  [PASS] Piecewise abs/exp | splits:", r1.total_splits, "backtracks:", r1.total_backtracks, "proof:", len(cone1))

    # min/max conjunction (negated -> 2 non-algebraic literals -> triggers SplitStack!):
    var src2 = "fof(minmax_sum, conjecture, ! [X, Y] : (min(X, Y) + max(X, Y) <= X + Y & X + Y <= min(X, Y) + max(X, Y)))."
    var a2 = TermArena()
    var p2 = parse_tptp_conjecture(a2, src2)
    var r2 = prove_staged(a2, p2[1]).get[0]().value.copy()
    assert_true(r2.is_proved())
    assert_true(r2.total_splits >= 1)
    assert_true(r2.total_backtracks >= 1)
    print("  [PASS] SplitStack min(X,Y) + max(X,Y) = X + Y | splits:", r2.total_splits, "backtracks:", r2.total_backtracks)


def test_extended_special_function_families() raises:
    """Verify M2 extended families: tan, sinh, cosh, tanh, cbrt, arcsin, arccos, log, nested ln."""
    var problems: List[String] = [
        # tan(x) > x on (0, 1)
        "fof(tan_pos, conjecture, ! [X] : ((0 < X & X < 1) => X < tan(X))).",
        # sinh(x) > x on (0, 1)
        "fof(sinh_pos, conjecture, ! [X] : ((0 < X & X < 1) => X < sinh(X))).",
        # cosh(x) >= 1 + x^2/2 on [-1, 1]
        "fof(cosh_quad, conjecture, ! [X] : ((-1 <= X & X <= 1) => 1 + X^2/2 <= cosh(X))).",
        # tanh(x) < x for x > 0
        "fof(tanh_pos, conjecture, ! [X] : (0 < X => tanh(X) < X)).",
        # cbrt(x) <= (x + 2)/3 for x >= 0
        "fof(cbrt_amgm, conjecture, ! [X] : (0 <= X => cbrt(X) <= (X + 2)/3)).",
        # arcsin(x) > x on (0, 1)
        "fof(arcsin_pos, conjecture, ! [X] : ((0 < X & X < 1) => X < arcsin(X))).",
        # arccos(x) + arcsin(x) >= 1.57 on [0, 1]
        "fof(arccos_sum, conjecture, ! [X] : ((0 <= X & X <= 1) => 1.57 < arccos(X) + arcsin(X))).",
        # log(1 + x) < 0.44 * x for x > 0
        "fof(log_upper, conjecture, ! [X] : (0 < X => log(1 + X) < 0.44 * X)).",
        # Nested ln: 1 < X => 1 <= ln(2.79 + ln(X)) (MetiTarski log-problem-1!)
        "fof(log_problem_1, conjecture, ! [X] : (1 < X => 1 <= ln(2.79 + ln(X)))).",
    ]
    for i in range(len(problems)):
        var a = TermArena()
        var parsed = parse_tptp_conjecture(a, problems[i])
        var res = prove_staged(a, parsed[1]).get[0]().value.copy()
        if not res.is_proved():
            print("  [FAIL]", parsed[0], "status:", Int(prove_result_status(res)), "given:", res.given_steps)
        assert_true(res.is_proved())
        print("  [PASS]", parsed[0], "| given:", res.given_steps, "smt:", res.rcf_stats.smt_calls, "sturm:", res.rcf_stats.sturm_unsats)


def test_faithful_tptp_dialect_and_rules() raises:
    """Verify MetiTarski 2.4 dialect parity: leading-dot decimals, interval syntax,
    existential `? [X]` RCF refutation, `tanh(X)^2 <= X^2`, `equals_split`, `square_split`.
    """
    from metitarski import equals_split_clause, square_split_clause, SYM_EQ, SYM_SIN, SYM_POW, Literal

    # 1. Leading-dot decimal + interval syntax `X : (= a, b =)`.
    var a1 = TermArena()
    var p1 = parse_tptp_conjecture(
        a1,
        "fof(interval_dec, conjecture, ! [X] : (X : (= .1, .5 =) => exp(X) > 1 + .1)).",
    )
    var r1 = prove_staged(a1, p1[1]).get[0]().value.copy()
    assert_true(r1.is_proved())

    # 2. Existential conjecture `? [X] : cosh(X) > 100`.
    var a2 = TermArena()
    var p2 = parse_tptp_conjecture(
        a2,
        "fof(exists_cosh, conjecture, ? [X] : (0 < X & cosh(X) > 100)).",
    )
    var r2 = prove_staged(a2, p2[1]).get[0]().value.copy()
    assert_true(r2.is_proved())

    # 3. Squared special function `tanh(X)^2 <= X^2` (tests `sf <= A/sf` preservation!).
    var a3 = TermArena()
    var p3 = parse_tptp_conjecture(
        a3,
        "fof(tanh_sq, conjecture, ! [X] : tanh(X)^2 <= X^2).",
    )
    var r3 = prove_staged(a3, p3[1]).get[0]().value.copy()
    assert_true(r3.is_proved())

    # 4. `equals_split_clause` and `square_split_clause` unit checks.
    var a4 = TermArena()
    var x = a4.fresh_skolem("x")
    var sx = a4.mk_unary(SYM_SIN, x)
    var sx2 = a4.mk_binary(SYM_POW, sx, a4.mk_int(2))
    var eq_lit = Literal(False, a4.mk_binary(SYM_EQ, sx, x))
    assert_equal(len(equals_split_clause(a4, [eq_lit]).get[0]().value.copy()), 2)
    var sq_lit = Literal(False, a4.mk_binary(SYM_EQ, sx2, a4.mk_int(0)))
    var sq_br = square_split_clause(a4, [sq_lit]).get[0]().value.copy()
    assert_equal(len(sq_br), 1)
    assert_equal(len(sq_br[0]), 1)
    print("  [PASS] Faithful TPTP dialect (intervals, leading-dot, existential ?, tanh^2, equals/square split)")


def test_phase_a_calculus_parity() raises:
    """Verify Phase A prover calculus parity: RewriteSet demodulation, non-ground UnitStore,
    binary factoring (`INF_SUBST`), reflexivity resolution (`INF_REFL`), and proof reconstruction.
    """
    from metitarski import Prover, ProverConfig, RewriteSet, UnitStore, SYM_ADD, SYM_POW, SYM_LE, SYM_EQ, Literal
    from metitarski_judgment import reconstruct_recipe

    # 1. Eager ordered unit demodulation: `a = 2` + `~(a^2 <= 4)` -> demodulates to `~(4 <= 4)` -> []!
    var a1 = TermArena()
    var p1 = parse_tptp_conjecture(
        a1,
        "fof(demod_const, conjecture, ! [X] : (X = 2 => X^2 <= 4)).",
    )
    var pr1 = Prover(ProverConfig(max_given=50, use_preflight_refute=False))
    var r1 = pr1.prove(a1, p1[1], use_auto_axioms=False).get[0]().value.copy()
    assert_true(r1.is_proved())
    var rec1 = reconstruct_recipe(a1, p1[1], prove_result_proof(r1).value(), prove_result_proof_root(r1))
    assert_true(rec1.verified)

    # 2. Definitional function expansion via RewriteSet: `f(X) = X^2 + 1` & `f(a) <= 0` -> UNSAT!
    var a2 = TermArena()
    var fn_f = a2.intern_sym("myfn")
    var vx = a2.mk_var(0)
    var x2p1 = a2.mk_binary(SYM_ADD, a2.mk_binary(SYM_POW, vx, a2.mk_int(2)), a2.mk_int(1))
    var def_lit = Literal(False, a2.mk_binary(SYM_EQ, a2.mk_unary(fn_f, vx), x2p1))
    var sk_a = a2.fresh_skolem("a")
    var goal_lit = Literal(False, a2.mk_binary(SYM_LE, a2.mk_unary(fn_f, sk_a), a2.mk_int(0)))
    var goals2: List[List[Literal]] = [[def_lit], [goal_lit]]
    var pr2 = Prover(ProverConfig(max_given=50, use_preflight_refute=False))
    var r2 = pr2.prove(a2, goals2, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r2.is_proved())
    var rec2 = reconstruct_recipe(a2, goals2, prove_result_proof(r2).value(), prove_result_proof_root(r2))
    assert_true(rec2.verified)

    # 3. Reflexivity resolution: `~(X = 1) | 2 <= X` -> unifies `X = 1` -> `2 <= 1` -> []!
    var a3 = TermArena()
    var v3 = a3.mk_var(0)
    var neq_lit = Literal(True, a3.mk_binary(SYM_EQ, v3, a3.mk_int(1)))
    var bad_le = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(2), v3))
    var goals3: List[List[Literal]] = [[neq_lit, bad_le]]
    var pr3 = Prover(ProverConfig(max_given=50, use_preflight_refute=False))
    var r3 = pr3.prove(a3, goals3, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r3.is_proved())
    var rec3 = reconstruct_recipe(a3, goals3, prove_result_proof(r3).value(), prove_result_proof_root(r3))
    assert_true(rec3.verified)

    # 4. Non-ground UnitStore deletion: unit `p(X)` deletes `~p(a)`!
    var a4 = TermArena()
    var sym_p = a4.intern_sym("pred_p")
    var us = UnitStore()
    var u_lit = Literal(False, a4.mk_unary(sym_p, a4.mk_var(0)))
    var empty_lbl = List[Int32]()
    us.add(a4, u_lit, 1, empty_lbl)
    var sk4 = a4.fresh_skolem("a")
    var pos_chk = us.check_literal(a4, Literal(False, a4.mk_unary(sym_p, sk4)), empty_lbl)
    var neg_chk = us.check_literal(a4, Literal(True, a4.mk_unary(sym_p, sk4)), empty_lbl)
    assert_equal(Int(pos_chk[0]), 1)  # subsumed
    assert_equal(Int(neg_chk[0]), 2)  # falsified
    print("  [PASS] Phase A calculus parity (RewriteSet demod, def expansion, refl_resolve, UnitStore)")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
