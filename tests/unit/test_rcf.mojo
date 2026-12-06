"""Unit tests for the in-process 4-tier RCF cascade (ModelHistory, ICP, poly_mojo 1D CAD, z3_mojo QF_NRA)."""

from std.testing import assert_equal, assert_true, assert_false, TestSuite
from z3_mojo import Context as Z3Context, Tactic as Z3Tactic
from metitarski.z3_backend import Z3Backend
from metitarski import (
    TermArena, Literal,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_POW, SYM_LE, SYM_EQ,
    RCFEngine, RCF_SAT, RCF_UNSAT,
)


def test_icp_and_z3_nra() raises:
    var a = TermArena()
    var rcf = RCFEngine()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var two = a.mk_int(2)
    var one = a.mk_int(1)

    # x > 2 AND x <= 1 -> UNSAT via Tier-1 ICP!
    var l1 = Literal(True, a.mk_binary(SYM_LE, x, two))    # x > 2
    var l2 = Literal(False, a.mk_binary(SYM_LE, x, one))   # x <= 1
    assert_equal(rcf.check_sat(a, [[l1], [l2]]), RCF_UNSAT)
    assert_true(rcf.stats.icp_unsats >= 1)

    # Nonlinear x^2 + 1 <= 0 -> UNSAT (definite positive!)
    var x2_p1 = a.mk_binary(SYM_ADD, a.mk_binary(SYM_POW, x, two), one)
    var neg_sq = Literal(False, a.mk_binary(SYM_LE, x2_p1, zero))
    assert_equal(rcf.check_sat(a, [[neg_sq]]), RCF_UNSAT)

    # Univariate nonlinear x > 0 AND x^2 - 2*x + 2 <= 0 -> UNSAT via Tier-1.5 Sturm (0 SMT calls)!
    var q = a.mk_binary(SYM_ADD, a.mk_binary(SYM_SUB, a.mk_binary(SYM_POW, x, two), a.mk_binary(SYM_MUL, two, x)), two)
    var q_le_0 = Literal(False, a.mk_binary(SYM_LE, q, zero))
    var x_gt_0 = Literal(True, a.mk_binary(SYM_LE, x, zero))
    assert_equal(rcf.check_sat(a, [[x_gt_0], [q_le_0]]), RCF_UNSAT)
    assert_true(rcf.stats.sturm_unsats >= 1)

    # Multivariate nonlinear (x - y)^2 + 1 <= 0 -> UNSAT via Tier-2/3 z3_mojo QF_NRA!
    var y = a.fresh_skolem("y")
    var xmy = a.mk_binary(SYM_SUB, x, y)
    var mv = a.mk_binary(SYM_ADD, a.mk_binary(SYM_POW, xmy, two), one)
    var mv_le_0 = Literal(False, a.mk_binary(SYM_LE, mv, zero))
    assert_equal(rcf.check_sat(a, [[mv_le_0]]), RCF_UNSAT)
    assert_true(rcf.stats.smt_unsats >= 1)


def test_model_history_and_literal_deletion() raises:
    var a = TermArena()
    var rcf = RCFEngine()
    var x = a.fresh_skolem("x")
    var zero = a.mk_int(0)
    var two = a.mk_int(2)
    var one = a.mk_int(1)

    # SAT query populates Tier-0 ModelHistory; repeat query hits ModelHistory with 0 extra SMT calls!
    var x_gt_0 = Literal(True, a.mk_binary(SYM_LE, x, zero))
    assert_equal(rcf.check_sat(a, [[x_gt_0]]), RCF_SAT)
    var smt_before = rcf.stats.smt_calls
    assert_equal(rcf.check_sat(a, [[x_gt_0]]), RCF_SAT)
    assert_equal(rcf.stats.smt_calls, smt_before)
    assert_true(rcf.stats.model_hits >= 1)

    # Algebraic literal deletion: given `x > 2`, clause `x <= 1 | x^2 <= 10` deletes `x <= 1`!
    var x_gt_2 = Literal(True, a.mk_binary(SYM_LE, x, two))
    var x_le_1 = Literal(False, a.mk_binary(SYM_LE, x, one))
    var x2_le_10 = Literal(False, a.mk_binary(SYM_LE, a.mk_binary(SYM_POW, x, two), a.mk_int(10)))
    var del_res = rcf.algebraic_literal_deletion(a, [x_le_1, x2_le_10], [[x_gt_2]])
    assert_true(del_res[1])
    assert_equal(len(del_res[0]), 1)
    assert_true(del_res[0][0] == x2_le_10)


def test_phase_c_internal_rcf_parity() raises:
    """Verify Phase C internal RCF parity: complete multi-poly univariate CAD (0 SMT calls),
    subset UNSAT cache, linear variable elimination, univariate relaxation SAT filter,
    and nonlinear branch-and-prune multivariate ICP.
    """
    var a = TermArena()
    var rcf = RCFEngine()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var two = a.mk_int(2)
    var three = a.mk_int(3)

    # 1. Complete multi-polynomial univariate CAD: irrational root SAT & UNSAT with 0 SMT calls!
    var x2 = a.mk_binary(SYM_POW, x, two)
    var x2_eq_2 = Literal(False, a.mk_binary(SYM_EQ, x2, two))           # x^2 = 2
    var x_gt_0 = Literal(True, a.mk_binary(SYM_LE, x, zero))             # x > 0
    var x2_ge_3 = Literal(False, a.mk_binary(SYM_LE, three, x2))         # 3 <= x^2
    var x2_le_3 = Literal(False, a.mk_binary(SYM_LE, x2, three))         # x^2 <= 3
    assert_equal(rcf.check_sat(a, [[x2_eq_2], [x_gt_0], [x2_ge_3]]), RCF_UNSAT)
    assert_equal(rcf.check_sat(a, [[x2_eq_2], [x_gt_0], [x2_le_3]]), RCF_SAT)
    # Multi-poly disjoint intervals: `x^2 <= 2` and `x^2 - 5x + 6 <= 0` -> UNSAT natively!
    var x2_le_2 = Literal(False, a.mk_binary(SYM_LE, x2, two))
    var q23 = a.mk_binary(SYM_ADD, a.mk_binary(SYM_SUB, x2, a.mk_binary(SYM_MUL, a.mk_int(5), x)), a.mk_int(6))
    var q23_le_0 = Literal(False, a.mk_binary(SYM_LE, q23, zero))
    assert_equal(rcf.check_sat(a, [[x2_le_2], [q23_le_0]]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)

    # 2. Subset UNSAT cache (`rcf_fml_ht`): adding extra clause hits subset cache with 0 SMT calls!
    var cache_before = rcf.stats.cache_hits
    assert_equal(rcf.check_sat(a, [[x2_le_2], [q23_le_0], [x_gt_0]]), RCF_UNSAT)
    assert_true(rcf.stats.cache_hits > cache_before)
    assert_equal(rcf.stats.smt_calls, 0)

    # 3. Linear variable elimination (`x + y = 1` & `2*(x^2 + y^2) < 1`): 2-var -> 1-var CAD (0 SMT)!
    var xpy = a.mk_binary(SYM_ADD, x, y)
    var xpy_eq_1 = Literal(False, a.mk_binary(SYM_EQ, xpy, one))
    var y2 = a.mk_binary(SYM_POW, y, two)
    var two_sq = a.mk_binary(SYM_MUL, two, a.mk_binary(SYM_ADD, x2, y2))
    var lt_one = Literal(True, a.mk_binary(SYM_LE, one, two_sq))         # ~(1 <= 2*(x^2+y^2)) <=> 2(x^2+y^2) < 1
    assert_equal(rcf.check_sat(a, [[xpy_eq_1], [lt_one]]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)

    # 4. Univariate relaxation SAT filter: 2-var `{x^2 + y^2 <= 2, 1 <= x + y}` -> diagonal SAT (0 SMT)!
    var sq_le_2 = Literal(False, a.mk_binary(SYM_LE, a.mk_binary(SYM_ADD, x2, y2), two))
    var sum_ge_1 = Literal(False, a.mk_binary(SYM_LE, one, xpy))
    assert_equal(rcf.check_sat(a, [[sq_le_2], [sum_ge_1]]), RCF_SAT)
    assert_equal(rcf.stats.smt_calls, 0)

    # 5. Nonlinear branch-and-prune multivariate ICP: `0 <= x <= 1, 0 <= y <= 1, 3 <= x^2 + y^2` -> UNSAT (0 SMT)!
    var x_ge_0 = Literal(False, a.mk_binary(SYM_LE, zero, x))
    var x_le_1 = Literal(False, a.mk_binary(SYM_LE, x, one))
    var y_ge_0 = Literal(False, a.mk_binary(SYM_LE, zero, y))
    var y_le_1 = Literal(False, a.mk_binary(SYM_LE, y, one))
    var sq_ge_3 = Literal(False, a.mk_binary(SYM_LE, three, a.mk_binary(SYM_ADD, x2, y2)))
    assert_equal(rcf.check_sat(a, [[x_ge_0], [x_le_1], [y_ge_0], [y_le_1], [sq_ge_3]]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)
    print("  [PASS] Phase C internal RCF parity (univar CAD, subset cache, lin-elim, univ-relax, BAP ICP; 0 SMT calls)")


def _detached_z3_handles() raises -> Tuple[Z3Context, Z3Tactic]:
    var backend = Z3Backend()
    var ctx = backend.context()
    var tactic = backend.tactic(False)
    return (ctx^, tactic^)


def test_z3_backend_handle_ownership_and_cache_reuse() raises:
    var backend = Z3Backend()
    var ctx = backend.context()
    var same_ctx = backend.context()
    assert_true(ctx._owner[].ctx == same_ctx._owner[].ctx)

    var full = backend.tactic(False)
    var full_again = backend.tactic(False)
    assert_true(full._raw == full_again._raw)
    var quick = backend.tactic(False, quick=True)
    assert_true(quick._raw == backend.tactic(False, quick=True)._raw)
    var univ = backend.tactic(True)
    assert_true(univ._raw == backend.tactic(True)._raw)
    var univ_quick = backend.tactic(True, quick=True)
    assert_true(univ_quick._raw == backend.tactic(True, quick=True)._raw)

    var other = Z3Backend()
    assert_false(ctx._owner[].ctx == other.context()._owner[].ctx)
    assert_false(full._raw == other.tactic(False)._raw)

    var moved = backend^
    assert_true(full._raw == moved.tactic(False)._raw)
    assert_true(ctx._owner[].ctx == moved.context()._owner[].ctx)

    var detached = _detached_z3_handles()
    var solver = detached[1].to_solver()
    var zero = detached[0].mk_real(0)
    var one = detached[0].mk_real(1)
    solver.assert_formula(detached[0].mk_le(zero, one))
    assert_true(solver.check().is_sat())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
