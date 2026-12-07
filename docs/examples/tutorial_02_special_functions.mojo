"""Tutorial Part 2: Special-function families, exact decimals, intervals, staged proving, and bound axioms."""

from std.testing import assert_true
from metitarski import (
    Context, Real, RealVal, pi, prove, build_goal_clauses,
    exp, arctan, tanh, sqrt, cbrt, Abs, Min, Max,
    TermArena, auto_include_axioms, collect_all_audit_bounds,
)


def main() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)

    # 1. Diverse special-function families proved via two-stage Tier-0/Tier-1 search (`staged=True`).
    var r_abs = prove(Abs(exp(x) - 1) <= exp(Abs(x)) - 1, staged=True).get[0]().value.copy()
    assert_true(r_abs.is_proved())
    print("[Proved] abs_exp | given:", r_abs.given_steps, "| splits:", r_abs.total_splits)

    var r_mm = prove(
        (Min(x, y) + Max(x, y) <= x + y) & (x + y <= Min(x, y) + Max(x, y)),
        staged=True,
    ).get[0]().value.copy()
    assert_true(r_mm.is_proved())
    print("[Proved] minmax_id | given:", r_mm.given_steps, "| splits:", r_mm.total_splits)

    # Exact decimal constant `RealVal("3.15", ctx)` == 63/20 (zero Float64 rounding).
    var r_sqrt = prove(
        sqrt(x) + sqrt(RealVal(3, ctx)) < RealVal("3.15", ctx),
        assume=[x.between(0, 2)],
        staged=True,
    ).get[0]().value.copy()
    assert_true(r_sqrt.is_proved())
    print("[Proved] sqrt_sum | given:", r_sqrt.given_steps, "| smt:", r_sqrt.rcf_stats.smt_calls)

    var r_cbrt = prove(cbrt(x) <= (x + 2) / 3, assume=[x >= 0], staged=True).get[0]().value.copy()
    assert_true(r_cbrt.is_proved())
    print("[Proved] cbrt_amgm | given:", r_cbrt.given_steps, "| smt:", r_cbrt.rcf_stats.smt_calls)

    var r_atan = prove((x + 1 / x) * arctan(x) > 1, assume=[x > 0], staged=True).get[0]().value.copy()
    assert_true(r_atan.is_proved())
    print("[Proved] arctan_prod | given:", r_atan.given_steps, "| smt:", r_atan.rcf_stats.smt_calls)

    var r_tanh = prove(tanh(x) < x, assume=[x > 0], staged=True).get[0]().value.copy()
    assert_true(r_tanh.is_proved())
    print("[Proved] tanh_ub | given:", r_tanh.given_steps, "| smt:", r_tanh.rcf_stats.smt_calls)

    # Closed interval with exact decimal string endpoints and symbolic `pi(ctx)`.
    var r_pi = prove(exp(x) < pi(ctx), assume=[x.between(".1", ".5")], staged=True).get[0]().value.copy()
    assert_true(r_pi.is_proved())
    print("[Proved] interval_pi | given:", r_pi.given_steps, "| smt:", r_pi.rcf_stats.smt_calls)

    # 2. Inspect tiered auto-included axioms for an exp + arctan goal.
    var ax_ctx = Context()
    var z = Real("z", ax_ctx)
    var sample_clauses = build_goal_clauses(arctan(z) < exp(z), assume=[z > 0])
    var tier0 = auto_include_axioms(ax_ctx.arena(), sample_clauses, tier=0)
    var tier1 = auto_include_axioms(ax_ctx.arena(), sample_clauses, tier=1)
    assert_true(len(tier1) > len(tier0))
    print("Auto-included axioms for arctan+exp | Tier 0:", len(tier0), "| Tier 1:", len(tier1))

    # 3. Inspect the complete audited bound catalog.
    var audit_arena = TermArena()
    var bounds = collect_all_audit_bounds(audit_arena)
    assert_true(len(bounds) >= 100)
    print("Audited special-function bounds:", len(bounds))
