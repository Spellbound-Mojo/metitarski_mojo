"""Gate MT-G1: Automated high-precision soundness audit across 100% of ported special-function bounds.

Tests every `BoundRecord` from `collect_all_audit_bounds` (Tier 0 + Tier 1 across `exp`, `ln`,
`sin`, `cos`, `tan`, `sqrt`, `cbrt`, `arctan`, `arcsin`, `sinh`, `cosh`, `tanh`) over dense
domain samples, endpoints, and near-boundary points. Any sign flip, coefficient typo, or
uncaught pole inside a bound's declared domain fails the audit immediately.
"""

from std.collections import Dict
from std.math import (
    exp, log, sin, cos, tan, asin, acos, atan,
    sinh, cosh, tanh, sqrt, cbrt, pow, isnan, isinf,
)
from std.testing import assert_true, TestSuite
from metitarski import (
    TermArena, TermId, SymId, BoundRecord, collect_all_audit_bounds,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCTAN, SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_PI,
)
from metitarski.term import KIND_VAR, KIND_RAT, KIND_APP


comptime _PI: Float64 = 3.14159265358979323846


def _abs(x: Float64) -> Float64:
    return -x if x < 0.0 else x


def _eval_true_fn(sym: SymId, x: Float64) -> Float64:
    if sym == SYM_EXP:
        return exp(x)
    if sym == SYM_LN:
        return log(x)
    if sym == SYM_SIN:
        return sin(x)
    if sym == SYM_COS:
        return cos(x)
    if sym == SYM_TAN:
        return tan(x)
    if sym == SYM_SQRT:
        return sqrt(x)
    if sym == SYM_CBRT:
        return cbrt(x)
    if sym == SYM_ARCTAN:
        return atan(x)
    if sym == SYM_ARCSIN:
        return asin(x)
    if sym == SYM_SINH:
        return sinh(x)
    if sym == SYM_COSH:
        return cosh(x)
    if sym == SYM_TANH:
        return tanh(x)
    return 0.0


def _eval_bound_at(arena: TermArena, root: TermId, x_val: Float64) raises -> Optional[Float64]:
    """Iterative evaluation of a univariate bound term (variable `AX_X` -> `x_val`)."""
    var memo = Dict[TermId, Float64]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var vis = item[1]
        if cur in memo:
            continue
        ref nd = arena.nodes[Int(cur)]
        if nd.kind == KIND_VAR:
            memo[cur] = x_val
            continue
        if nd.kind == KIND_RAT:
            var r = arena.rat_value(cur)
            var nf = Float64(String(r.numerator()))
            var df = Float64(String(r.denominator()))
            memo[cur] = nf / df
            continue
        var sym = nd.sym
        var ar = Int(nd.arity)
        if ar == 0 and sym == SYM_PI:
            memo[cur] = _PI
            continue
        if not vis:
            work.append((cur, True))
            var start = Int(nd.data)
            for k in range(ar - 1, -1, -1):
                work.append((arena.arg_pool[start + k], False))
            continue
        var start = Int(nd.data)
        var v: Float64
        if sym == SYM_NEG and ar == 1:
            v = -memo[arena.arg_pool[start]]
        elif sym == SYM_ADD and ar == 2:
            v = memo[arena.arg_pool[start]] + memo[arena.arg_pool[start + 1]]
        elif sym == SYM_SUB and ar == 2:
            v = memo[arena.arg_pool[start]] - memo[arena.arg_pool[start + 1]]
        elif sym == SYM_MUL and ar == 2:
            v = memo[arena.arg_pool[start]] * memo[arena.arg_pool[start + 1]]
        elif sym == SYM_DIV and ar == 2:
            var d = memo[arena.arg_pool[start + 1]]
            if _abs(d) < 1.0e-12:
                return None  # Pole inside domain!
            v = memo[arena.arg_pool[start]] / d
        elif sym == SYM_POW and ar == 2:
            v = pow(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
        elif sym == SYM_SQRT and ar == 1:
            var a = memo[arena.arg_pool[start]]
            if a < 0.0:
                return None
            v = sqrt(a)
        else:
            raise Error(String("Unsupported sym in bound audit: ", Int(sym)))
        if isnan(v) or isinf(v):
            return None
        memo[cur] = v
    return memo[root]


def _sample_points(rec: BoundRecord) -> List[Float64]:
    var lo = rec.dom_lo if rec.has_lo else -8.0
    var hi = rec.dom_hi if rec.has_hi else 8.0
    if rec.fn_sym == SYM_EXP and not rec.has_hi:
        hi = 6.0
    if rec.fn_sym == SYM_SINH or rec.fn_sym == SYM_COSH:
        if not rec.has_hi:
            hi = 6.0
        if not rec.has_lo:
            lo = -6.0
    if rec.fn_sym == SYM_LN or rec.fn_sym == SYM_SQRT or rec.fn_sym == SYM_CBRT:
        if not rec.has_hi:
            hi = 50.0
    if rec.lo_strict:
        lo += 1.0e-4
    if rec.hi_strict:
        hi -= 1.0e-4

    var pts = List[Float64](capacity=120)
    var steps = 100
    for i in range(steps + 1):
        var t = Float64(i) / Float64(steps)
        pts.append(lo + t * (hi - lo))
    # Add fine near-endpoint and small-x samples.
    if lo + 1.0e-3 < hi:
        pts.append(lo + 1.0e-3)
        pts.append(lo + 1.0e-2)
    if hi - 1.0e-3 > lo:
        pts.append(hi - 1.0e-3)
        pts.append(hi - 1.0e-2)
    return pts^


def test_audit_all_special_function_bounds() raises:
    var arena = TermArena()
    var records = collect_all_audit_bounds(arena)
    assert_true(len(records) >= 60)

    var total_checks = 0
    var failures = 0
    for i in range(len(records)):
        ref rec = records[i]
        var pts = _sample_points(rec)
        for j in range(len(pts)):
            var x = pts[j]
            var b_opt = _eval_bound_at(arena, rec.bound_term, x)
            if not b_opt:
                print("  [POLE/DOMAIN FAIL]", rec.name, "at x =", x)
                failures += 1
                break
            var bv = b_opt.value()
            var fv = _eval_true_fn(rec.fn_sym, x)
            var tol = 1.0e-10 * (1.0 + _abs(fv) + _abs(bv))
            total_checks += 1
            if rec.is_lower:
                if bv > fv + tol:
                    print("  [LOWER BOUND VIOLATION]", rec.name, "at x =", x, "bound =", bv, "> true =", fv)
                    failures += 1
                    break
            else:
                if fv > bv + tol:
                    print("  [UPPER BOUND VIOLATION]", rec.name, "at x =", x, "true =", fv, "> bound =", bv)
                    failures += 1
                    break
    print("  [MT-G1 AUDIT] Verified", len(records), "bounds across", total_checks, "domain samples | failures:", failures)
    assert_true(failures == 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
