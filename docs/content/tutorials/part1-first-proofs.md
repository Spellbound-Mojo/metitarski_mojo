# Part 1: First proofs

In this tutorial you will prove classic inequalities over `exp`, `ln`, `sin`,
and `cos` using the high-level Mojo API (`Context`, `Real`, `prove`, and
stateful `Solver`), see how the lower-level `TermArena` works underneath, and
inspect the resulting `ProveResult` and extracted `MTProof` cone.

Runnable source: `docs/examples/tutorial_01_first_proofs.mojo`.

## 1. Proving inequalities with `prove(...)` and stateful `Solver`

Start by creating a `Context`, declaring real variables with `Real("x", ctx)`,
and proving inequalities directly with natural Mojo operators — no TPTP string
parsing required:

```mojo
from std.testing import assert_true
from metitarski import (
    Context, Real, Solver, ProverConfig, prove, exp, ln, sin, cos,
    prove_result_proof, prove_result_proof_root,
)

def prove_high_level_examples() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var cfg = ProverConfig(max_given=200)

    # 1. One-shot `prove(claim, assume=[...]).get[0]().value.copy()` for classic transcendental inequalities.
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

    var r_ln = s.prove(2 * x / (2 + x) <= ln(1 + x)).get[0]().value.copy()
    assert_true(r_ln.is_proved())

    s.push()
    s.add(x <= 1)
    var r_exp = s.prove(exp(x - x**2) <= 1 + x).get[0]().value.copy()
    assert_true(r_exp.is_proved())
    s.pop()
```

Notice three details:

- `Context` owns the hash-consed `TermArena` and exact `apn_mojo.Rational`
  constants (no hidden global state). Multiple `prove(...)` calls and `Solver`
  frames can share the same `Context` and variables cleanly.
- `Solver.assume` (or `Solver.add`), `push()`, and `pop()` let you reuse a
  shared set of hypotheses (`x >= 0`) across several proofs without mutating
  earlier assumptions.
- `prove_result_proof_root(res)` and `prove_result_proof(res)` expose the refutation root and proof DAG only for a proved result; `prove_result_proof(res).value().extract_cone(...)` walks backwards from `$false` to return only the steps used.

*(If you already have MetiTarski TPTP strings or `.tptp` files, you can also
parse them directly with `parse_tptp_conjecture` / `parse_tptp_file` — see the
[TPTP & CLI runner guide](../guides/tptp-and-cli.md).)*

## 2. Building goals directly on `TermArena`

Under the hood, `Context` interns every term into `TermArena` and normalizes
all inequalities to `SYM_LE` (`<=`) and `SYM_EQ` (`=`):

- `a <= b` is `Literal(False, a.mk_binary(SYM_LE, a_term, b_term))`
- `a > b` (equivalently `~(a <= b)`) is `Literal(True, a.mk_binary(SYM_LE, a_term, b_term))`
- `a < b` (equivalently `~(b <= a)`) is `Literal(True, a.mk_binary(SYM_LE, b_term, a_term))`

When integrating MetiTarski Mojo inside a larger symbolic engine, you can build
terms and negated goal clauses directly on `TermArena`. Here is
$\forall x.\ \cos(x) - 1 + \frac{1}{2} x^2 \ge 0$ negated to
$\neg(0 \le \cos(x) - 1 + \frac{1}{2} x^2)$:

```mojo
from metitarski import (
    TermArena, Literal, Prover, ProverConfig,
    prove_result_proof, prove_result_proof_root, prove_result_status,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_POW, SYM_LE, SYM_COS,
)

def prove_with_term_arena() raises:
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
```

## 3. Reading `ProveResult`

`ProveResult` reports both the logical outcome and detailed search telemetry:

| Field / method | Meaning |
|---|---|
| `res.is_proved()` / `prove_result_status(res)` | `STATUS_PROVED` (`0`), `STATUS_EXHAUSTED` (`1`), `STATUS_LIMIT` (`2`), or `STATUS_COUNTEREXAMPLE` (`3`) |
| `res.given_steps` | Number of given-clause iterations executed |
| `res.clauses_generated` | Total clauses admitted to the waiting queue |
| `res.total_splits` / `res.total_backtracks` | `SplitStack` case-split pushes and backjumps |
| `res.rcf_stats` | Per-tier RCF counts (`queries`, `model_hits`, `cache_hits`, `icp_unsats`, `sturm_unsats`, `smt_calls`, `smt_unsats`) |
| `res.proof` / `res.proof_root` | Compact `MTProof` refutation DAG and root `ProofId` |

Next: [Part 2: Special functions & bounds](part2-bounds-and-special-functions.md).
