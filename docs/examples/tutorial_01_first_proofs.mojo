"""Tutorial Part 1: Proving exp, ln, sin, and cos inequalities with the high-level Mojo API, Solver, and TermArena."""

from std.testing import assert_true
from metitarski import (
    Context, Real, Solver, ProverConfig, prove,
    prove_result_proof, prove_result_proof_root,
    exp, ln, sin, cos,
    TermArena, Literal, Prover,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_POW, SYM_LE, SYM_COS,
)


def prove_high_level_examples() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var cfg = ProverConfig(max_given=200)

    # 1. One-shot `prove(claim, assume=[...])` for classic transcendental inequalities.
    var r_cos = prove(cos(x) - 1 + x**2 / 2 >= 0, config=cfg).get[0]().value.copy()
    assert_true(r_cos.is_proved())
    var cone = prove_result_proof(r_cos).value().extract_cone(prove_result_proof_root(r_cos))
    print(
        "[Mojo API] cos_taylor | given:", r_cos.given_steps,
        "| proof_steps:", len(cone),
        "| smt:", r_cos.rcf_stats.smt_calls,
    )

    # 2. Stateful `Solver` with shared assumptions and scoped `push()` / `pop()`.
    var s = Solver(ctx, cfg)
    s.assume(x >= 0)

    var r_sin = s.prove(sin(x) <= x).get[0]().value.copy()
    assert_true(r_sin.is_proved())
    print("[Solver] sin_le_x | given:", r_sin.given_steps, "| smt:", r_sin.rcf_stats.smt_calls)

    var r_ln = s.prove(2 * x / (2 + x) <= ln(1 + x)).get[0]().value.copy()
    assert_true(r_ln.is_proved())
    print("[Solver] ln_pade | given:", r_ln.given_steps, "| smt:", r_ln.rcf_stats.smt_calls)

    s.push()
    s.add(x <= 1)
    var r_exp = s.prove(exp(x - x**2) <= 1 + x).get[0]().value.copy()
    assert_true(r_exp.is_proved())
    print("[Solver] exp_quad | given:", r_exp.given_steps, "| smt:", r_exp.rcf_stats.smt_calls)
    s.pop()


def prove_with_term_arena() raises:
    """Build and prove `forall x. cos(x) - 1 + x^2 / 2 >= 0` directly on low-level TermArena."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var cos_x = a.mk_unary(SYM_COS, x)
    var half_x2 = a.mk_binary(SYM_MUL, a.mk_frac(1, 2), a.mk_binary(SYM_POW, x, a.mk_int(2)))
    var lhs = a.mk_binary(SYM_ADD, a.mk_binary(SYM_SUB, cos_x, a.mk_int(1)), half_x2)

    # Negate the universal goal `0 <= lhs` -> `~(0 <= lhs)` for refutation.
    var neg_goal = Literal(True, a.mk_binary(SYM_LE, a.mk_int(0), lhs))
    var prover = Prover(ProverConfig(max_given=100))
    var res = prover.prove(a, [[neg_goal]]).get[0]().value.copy()
    assert_true(res.is_proved())
    var cone = prove_result_proof(res).value().extract_cone(prove_result_proof_root(res))
    print("[TermArena] cos(x) - 1 + x^2/2 >= 0 | proof_steps:", len(cone))


def main() raises:
    prove_high_level_examples()
    prove_with_term_arena()
