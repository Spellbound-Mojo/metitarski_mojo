"""End-to-end MetiTarski prover tests on classic real-valued special-function inequalities
from Table 1 of Akbarpour & Paulson (`MetiTarski-jar.pdf`).
"""

from std.testing import assert_equal, assert_false, assert_raises, assert_true, TestSuite
from metitarski import (
    TermArena, Literal, Prover, ProverConfig, ValidatedProverConfig, Context, Solver,
    parse_tptp_conjecture,
    parse_tptp_conjecture_checked, tptp_error_message, tptp_error_location,
    validate_prover_config, config_error_field, config_validation_message,
    prove_result_proof, prove_result_proof_root,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW, SYM_LE,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_ARCTAN, SYM_SQRT, SYM_ABS,
)


def test_cos_taylor_inequality() raises:
    """Prove: forall x. cos(x) - 1 + x^2 / 2 >= 0  (Table 1)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var cos_x = a.mk_unary(SYM_COS, x)
    var half_x2 = a.mk_binary(SYM_MUL, a.mk_frac(1, 2), a.mk_binary(SYM_POW, x, a.mk_int(2)))
    var lhs = a.mk_binary(SYM_ADD, a.mk_binary(SYM_SUB, cos_x, a.mk_int(1)), half_x2)
    # Negated conjecture: lhs < 0, i.e., ~(0 <= lhs)
    var neg_goal = Literal(True, a.mk_binary(SYM_LE, a.mk_int(0), lhs))
    var prover = Prover(ProverConfig(max_given=100))
    var res = prover.prove(a, [[neg_goal]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] cos(x) - 1 + x^2/2 >= 0 | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_exp_lower_bound_inequality() raises:
    """Prove: forall x. 0 <= x <= 1 => exp(x - x^2) <= 1 + x  (Table 1)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var h1 = Literal(False, a.mk_binary(SYM_LE, zero, x))  # 0 <= x
    var h2 = Literal(False, a.mk_binary(SYM_LE, x, one))   # x <= 1
    var arg = a.mk_binary(SYM_SUB, x, a.mk_binary(SYM_POW, x, a.mk_int(2)))
    var exp_arg = a.mk_unary(SYM_EXP, arg)
    var rhs = a.mk_binary(SYM_ADD, one, x)
    # Negated conclusion: ~(exp(x - x^2) <= 1 + x)
    var neg_c = Literal(True, a.mk_binary(SYM_LE, exp_arg, rhs))
    var prover = Prover(ProverConfig(max_given=200))
    var res = prover.prove(a, [[h1], [h2], [neg_c]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] 0 <= x <= 1 => exp(x - x^2) <= 1 + x | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_ln_rational_lower_bound() raises:
    """Prove: forall x. 0 <= x => 2*x/(2 + x) <= ln(1 + x)  (Table 1)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var two = a.mk_int(2)
    var h1 = Literal(False, a.mk_binary(SYM_LE, zero, x))  # 0 <= x
    var lhs = a.mk_binary(SYM_DIV, a.mk_binary(SYM_MUL, two, x), a.mk_binary(SYM_ADD, two, x))
    var rhs = a.mk_unary(SYM_LN, a.mk_binary(SYM_ADD, one, x))
    var neg_c = Literal(True, a.mk_binary(SYM_LE, lhs, rhs))
    var prover = Prover(ProverConfig(max_given=200))
    var res = prover.prove(a, [[h1], [neg_c]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] 0 <= x => 2x/(2+x) <= ln(1+x) | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_ln_ratio_two_vars() raises:
    """Prove: forall x, y. 0 < y < x => (1/2)*ln(x/y) > (x - y)/(x + y)  (Table 1, 2 variables)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    var zero = a.mk_int(0)
    var h1 = Literal(True, a.mk_binary(SYM_LE, y, zero))  # 0 < y
    var h2 = Literal(True, a.mk_binary(SYM_LE, x, y))     # y < x
    var lhs = a.mk_binary(SYM_MUL, a.mk_frac(1, 2), a.mk_unary(SYM_LN, a.mk_binary(SYM_DIV, x, y)))
    var rhs = a.mk_binary(SYM_DIV, a.mk_binary(SYM_SUB, x, y), a.mk_binary(SYM_ADD, x, y))
    # Negated `lhs > rhs` is `lhs <= rhs`.
    var neg_c = Literal(False, a.mk_binary(SYM_LE, lhs, rhs))
    var prover = Prover(ProverConfig(max_given=250))
    var res = prover.prove(a, [[h1], [h2], [neg_c]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] 0 < y < x => (1/2)ln(x/y) > (x-y)/(x+y) | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_arctan_product_split() raises:
    """Prove: forall x. x > 0 => (x + 1/x) * arctan(x) > 1  (Table 1 + Appendix A sample proof!)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var h1 = Literal(True, a.mk_binary(SYM_LE, x, zero))  # x > 0
    var fac = a.mk_binary(SYM_ADD, x, a.mk_binary(SYM_DIV, one, x))
    var lhs = a.mk_binary(SYM_MUL, fac, a.mk_unary(SYM_ARCTAN, x))
    # Negated `lhs > 1` is `lhs <= 1`.
    var neg_c = Literal(False, a.mk_binary(SYM_LE, lhs, one))
    var prover = Prover(ProverConfig(max_given=250))
    var res = prover.prove(a, [[h1], [neg_c]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] x > 0 => (x + 1/x)*arctan(x) > 1 | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_abs_exp_inequality() raises:
    """Prove: forall x. |exp(x) - 1| <= exp(|x|) - 1  (Blog + Table 1, requires paramodulation on abs!)."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var one = a.mk_int(1)
    var lhs = a.mk_unary(SYM_ABS, a.mk_binary(SYM_SUB, a.mk_unary(SYM_EXP, x), one))
    var rhs = a.mk_binary(SYM_SUB, a.mk_unary(SYM_EXP, a.mk_unary(SYM_ABS, x)), one)
    var neg_c = Literal(True, a.mk_binary(SYM_LE, lhs, rhs))
    var prover = Prover(ProverConfig(max_given=350))
    var res = prover.prove(a, [[neg_c]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("  [PASS] |exp(x) - 1| <= exp(|x|) - 1 | given:", res.given_steps, "proof_steps:", len(cone), "smt:", res.rcf_stats.smt_calls)


def test_tptp_parser_and_exp_problem_1() raises:
    """Parse and prove MetiTarski 2.4 `exp-problem-1.tptp` + `-X^2` precedence + `sqrt-problem-1.tptp`."""
    # 1. exp-problem-1.tptp: forall X. (0 <= X & X <= 1) => exp(X) - (1 + X) <= X^2 * exp(X)
    var src1 = """
% MetiTarski 2.4 exp-problem-1.tptp
fof(exp_problem_1, conjecture, ! [X] : ((0 <= X & X <= 1) => exp(X) - (1 + X) <= X^2 * exp(X))).
include('Axioms/general.ax').
include('Axioms/exp-upper.ax').
"""
    var a1 = TermArena()
    var parsed1 = parse_tptp_conjecture(a1, src1)
    var p1 = Prover(ProverConfig(max_given=200))
    var r1 = p1.prove(a1, parsed1[1]).get[0]().value.copy()
    assert_true(r1.is_proved())
    print("  [PASS] TPTP exp-problem-1 | given:", r1.given_steps, "smt:", r1.rcf_stats.smt_calls)

    # 2. sqrt-problem-1.tptp: forall X. (0 <= X & X <= 2) => sqrt(X) + sqrt(3) < 3.15
    var src2 = """
fof(sqrt_problem_1, conjecture, ! [X] : ((0 <= X & X <= 2) => sqrt(X) + sqrt(3) < 3.15)).
"""
    var a2 = TermArena()
    var parsed2 = parse_tptp_conjecture(a2, src2)
    var p2 = Prover(ProverConfig(max_given=200))
    var r2 = p2.prove(a2, parsed2[1]).get[0]().value.copy()
    assert_true(r2.is_proved())
    print("  [PASS] TPTP sqrt-problem-1 | given:", r2.given_steps, "smt:", r2.rcf_stats.smt_calls)

    # 3. Verify `-X^2 == -(X^2)` precedence: forall X. exp(-X^2) <= 1
    var src3 = "fof(neg_pow, conjecture, ! [X] : (exp(-X^2) <= 1))."
    var a3 = TermArena()
    var parsed3 = parse_tptp_conjecture(a3, src3)
    var p3 = Prover(ProverConfig(max_given=100))
    var r3 = p3.prove(a3, parsed3[1]).get[0]().value.copy()
    assert_true(r3.is_proved())
    print("  [PASS] TPTP exp(-X^2) <= 1 | given:", r3.given_steps, "smt:", r3.rcf_stats.smt_calls)


def test_checked_prover_result() raises:
    var arena = TermArena()
    var x = arena.fresh_skolem("x")
    var negated = Literal(True, arena.mk_binary(SYM_LE, arena.mk_int(0), arena.mk_binary(SYM_POW, x, arena.mk_int(2))))
    var prover = Prover(ProverConfig(max_given=20))
    var result = prover.prove(arena, [[negated]])
    assert_true(result.is_ok())
    assert_true(result.get[0]().value.is_proved())


def _assert_config_error(config: ProverConfig, field: String) raises:
    var result = validate_prover_config(config)
    assert_false(result.is_ok())
    assert_true(String(t"ProverConfig.{field}") in config_validation_message(result))
    var error = result^.swap().to_optional()
    if case .Some(value) = error:
        assert_equal(config_error_field(value), field)
    else:
        assert_true(False)


def test_prover_config_validation() raises:
    _assert_config_error(ProverConfig(max_given=0), "max_given")
    _assert_config_error(ProverConfig(max_clauses=0), "max_clauses")
    _assert_config_error(ProverConfig(max_alg_clause_syms=-1), "max_alg_clause_syms")
    _assert_config_error(ProverConfig(rcf_rlimit=-1), "rcf_rlimit")
    _assert_config_error(ProverConfig(rcf_tlimit_ms=-1), "rcf_tlimit_ms")
    _assert_config_error(ProverConfig(time_limit_ms=-1), "time_limit_ms")
    _assert_config_error(ProverConfig(axiom_tier=2), "axiom_tier")
    _assert_config_error(ProverConfig(max_split_depth=-1), "max_split_depth")
    _assert_config_error(ProverConfig(max_run_outside_sos=-1), "max_run_outside_sos")
    _assert_config_error(ProverConfig(max_weight=-1.0), "max_weight")

    var optional_limits = validate_prover_config(
        ProverConfig(
            max_alg_clause_syms=0,
            rcf_rlimit=0,
            rcf_tlimit_ms=0,
            time_limit_ms=0,
            max_split_depth=0,
            max_run_outside_sos=0,
            max_weight=0.0,
        )
    )
    assert_true(optional_limits.is_ok())

    var faithful = validate_prover_config(ProverConfig.faithful())
    assert_true(faithful.is_ok())
    var validated = faithful^.to_optional()
    if case .Some(config) = validated:
        var prover = Prover(config)
        assert_true(prover.config.faithful_nonground_arith)
        assert_false(prover.config.quick_alg_simp)
    else:
        assert_true(False)

    with assert_raises():
        _ = Prover(ProverConfig(max_given=0))
    with assert_raises():
        _ = Prover(ValidatedProverConfig(ProverConfig(max_given=0)))

    var ctx = Context()
    var valid_solver_config = validate_prover_config(ProverConfig())
    if case .Some(config) = valid_solver_config^.to_optional():
        _ = Solver(ctx, config)
    else:
        assert_true(False)
    with assert_raises():
        _ = Solver(ctx, ValidatedProverConfig(ProverConfig(axiom_tier=2)))


def _assert_tptp_error_location(src: String, line: Int, column: Int) raises:
    var arena = TermArena()
    var result = parse_tptp_conjecture_checked(arena, src)
    assert_false(result.is_ok())
    var error = result^.swap().to_optional()
    if case .Some(value) = error:
        var location = tptp_error_location(value)
        if case .Some(found) = location:
            assert_equal(found.line, line)
            assert_equal(found.column, column)
            assert_true(String(t"line {line}, column {column}") in tptp_error_message(value))
        else:
            assert_true(False)
    else:
        assert_true(False)


def test_tptp_checked_errors() raises:
    var arena = TermArena()
    var valid = parse_tptp_conjecture_checked(
        arena, "fof(c, conjecture, ! [X] : (exp(X) >= 1 + X))."
    )
    assert_true(valid.is_ok())

    _assert_tptp_error_location(
        "fof(c, conjecture, ! [X] : (exp(X) >= 1 + X)).\n@", 2, 1
    )
    _assert_tptp_error_location("\n/* never ends", 2, 1)
    _assert_tptp_error_location("\ninclude('Axioms/exp.ax)", 2, 9)

    var grammar = parse_tptp_conjecture_checked(
        arena, "fof(c, conjecture, ! [X] : (exp(X) >= 1 + X))"
    )
    assert_false(grammar.is_ok())
    var error = grammar^.swap().to_optional()
    if case .Some(value) = error:
        assert_false(Bool(tptp_error_location(value)))
        assert_true("expected '.'" in tptp_error_message(value))
    else:
        assert_true(False)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
