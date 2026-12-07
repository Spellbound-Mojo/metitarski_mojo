"""Quickstart: prove real-valued special-function inequalities in process."""

from std.testing import assert_true
from metitarski import Context, Real, exp, sin, cos, prove


def main() raises:
    var ctx = Context()
    var x = Real("x", ctx)

    var r1 = prove(exp(x) >= 1 + x).get[0]().value.copy()
    assert_true(r1.is_proved())
    print("Proved exp(x) >= 1 + x | given:", r1.given_steps, "| smt:", r1.rcf_stats.smt_calls)

    var r2 = prove(sin(x) <= x, assume=[x >= 0]).get[0]().value.copy()
    assert_true(r2.is_proved())
    print("Proved x >= 0 => sin(x) <= x | given:", r2.given_steps, "| smt:", r2.rcf_stats.smt_calls)

    var r3 = prove(cos(x) >= 1 - x**2 / 2).get[0]().value.copy()
    assert_true(r3.is_proved())
    print("Proved cos(x) >= 1 - x^2/2 | given:", r3.given_steps, "| smt:", r3.rcf_stats.smt_calls)
