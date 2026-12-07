"""Tutorial Part 3: Direct 4-tier RCF cascade, SplitStack case splitting, and counterexample refutation."""

from std.testing import assert_equal, assert_true
from metitarski import (
    Context, Real, Min, Max, sin, Eq,
    RCFEngine, RCF_SAT, RCF_UNSAT,
    ProverConfig, STATUS_COUNTEREXAMPLE, prove_result_status,
    check_sat, refute, prove,
)


def demo_rcf_cascade() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)
    var rcf = RCFEngine()

    # Tier 0: SAT query populates ModelHistory; repeated query hits ModelHistory with 0 SMT calls.
    assert_equal(check_sat(rcf, [x > 0]), RCF_SAT)
    var smt_before = rcf.stats.smt_calls
    assert_equal(check_sat(rcf, [x > 0]), RCF_SAT)
    assert_equal(rcf.stats.smt_calls, smt_before)

    # Tier 1: Exact-rational ICP refutes contradictory bounds (x > 2 & x <= 1) in microseconds.
    assert_equal(check_sat(rcf, [x > 2, x <= 1]), RCF_UNSAT)
    assert_true(rcf.stats.icp_unsats >= 1)

    # Tier 1.5: poly_mojo 1D Descartes CAD decides irrational-root systems with 0 Z3 calls!
    assert_equal(check_sat(rcf, [Eq(x**2, 2), x > 0, x**2 >= 3]), RCF_UNSAT)
    assert_equal(rcf.stats.smt_calls, 0)

    # Tier 2/3: Multivariate nonlinear system escalates to in-process z3_mojo qfnra-nlsat.
    assert_equal(check_sat(rcf, [(x - y) ** 2 + 1 <= 0]), RCF_UNSAT)
    assert_true(rcf.stats.smt_unsats >= 1)

    print(
        "[RCF] queries:", rcf.stats.queries,
        "| model_hits:", rcf.stats.model_hits,
        "| icp_unsats:", rcf.stats.icp_unsats,
        "| cad_unsats:", rcf.stats.sturm_unsats,
        "| z3_unsats:", rcf.stats.smt_unsats,
    )


def demo_split_stack_and_counterexamples() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)

    # Conjunctive min/max goal negates into >= 2 non-algebraic literals, triggering SplitStack.
    var r1 = prove(
        (Min(x, y) + Max(x, y) <= x + y) & (x + y <= Min(x, y) + Max(x, y)),
        staged=True,
    ).get[0]().value.copy()
    assert_true(r1.is_proved())
    assert_true(r1.total_splits >= 1)
    assert_true(r1.total_backtracks >= 1)
    print("[SplitStack] minmax_split | splits:", r1.total_splits, "| backtracks:", r1.total_backtracks)

    # False conjecture: caught pre-flight with 0 Z3 calls, and `refute` returns the witness.
    var r2 = prove(sin(x) >= x, assume=[x > 0], config=ProverConfig(max_given=50)).get[0]().value.copy()
    assert_equal(prove_result_status(r2), STATUS_COUNTEREXAMPLE)
    assert_equal(r2.rcf_stats.smt_calls, 0)
    var wit = refute(sin(x) >= x, assume=[x > 0])
    assert_true(Bool(wit))
    if case .Some(pt) = wit:
        print("[Refuted] false_sin | counterexample x =", pt["x"], "| smt:", r2.rcf_stats.smt_calls)


def main() raises:
    demo_rcf_cascade()
    demo_split_stack_and_counterexamples()
