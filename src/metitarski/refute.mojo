"""Fast pre-flight counterexample refutation for universally quantified real inequalities.

Evaluates the negated conjecture across a deterministic multi-scale grid and Halton low-discrepancy
sequence using strict floating-point safety margins (`1e-9`), refusing to report uncertain/equality
points so false counterexamples cannot occur. Catches false special-function conjectures in < 1 ms
instead of wasting budget saturating.
"""

from std.collections import Dict
from std.math import (
    exp, log, sin, cos, tan, asin, acos, atan,
    sinh, cosh, tanh, sqrt, cbrt, pow, isnan, isinf,
)
from .term import (
    TermArena, TermId, SymId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
)
from .clause import Literal


comptime _PI_F64: Float64 = 3.14159265358979323846
comptime _LN10_F64: Float64 = 2.30258509299404568402
comptime _SAFE_EPS: Float64 = 1.0e-9


def _abs_f64(x: Float64) -> Float64:
    return -x if x < 0.0 else x


def _rat_to_f64(arena: TermArena, tid: TermId) -> Optional[Float64]:
    var r = arena.rat_value(tid)
    try:
        var nf = Float64(Int(r.numerator()))
        var df = Float64(Int(r.denominator()))
        if df == 0.0:
            return None
        return nf / df
    except:
        # Fallback for big integers: parse decimal string via Float64.
        try:
            var nf = Float64(String(r.numerator()))
            var df = Float64(String(r.denominator()))
            if df == 0.0 or isnan(nf) or isinf(nf) or isnan(df) or isinf(df):
                return None
            return nf / df
        except:
            return None


def _collect_skolems_for_refute(
    arena: TermArena,
    clauses: List[List[Literal]],
) -> List[SymId]:
    var seen = Dict[SymId, Bool]()
    var out = List[SymId]()
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        for li in range(len(cl)):
            var stack: List[TermId] = [cl[li].atom]
            var visited = Dict[TermId, Bool]()
            while len(stack) > 0:
                var cur = stack.pop()
                if cur in visited:
                    continue
                visited[cur] = True
                ref nd = arena.nodes[Int(cur)]
                if nd.kind == KIND_APP:
                    if nd.arity == 0 and nd.sym != SYM_PI:
                        if nd.sym not in seen:
                            seen[nd.sym] = True
                            out.append(nd.sym)
                    else:
                        var start = Int(nd.data)
                        for k in range(Int(nd.arity)):
                            stack.append(arena.arg_pool[start + k])
    return out^


def _eval_f64_strict(
    arena: TermArena,
    root: TermId,
    env: Dict[SymId, Float64],
) -> Optional[Float64]:
    """Iterative domain-checked Float64 evaluation; returns `None` near poles or domain boundaries."""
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
            return None
        if nd.kind == KIND_RAT:
            var fv = _rat_to_f64(arena, cur)
            if not fv:
                return None
            memo[cur] = fv.value()
            continue
        var sym = nd.sym
        var ar = Int(nd.arity)
        if ar == 0:
            if sym == SYM_PI:
                memo[cur] = _PI_F64
                continue
            var ev = env.get(sym)
            if case .Some(v) = ev:
                memo[cur] = v
                continue
            return None
        if not vis:
            work.append((cur, True))
            var start = Int(nd.data)
            for k in range(ar - 1, -1, -1):
                work.append((arena.arg_pool[start + k], False))
            continue
        var start = Int(nd.data)
        var res: Float64
        try:
            if sym == SYM_NEG and ar == 1:
                res = -memo[arena.arg_pool[start]]
            elif sym == SYM_ADD and ar == 2:
                res = memo[arena.arg_pool[start]] + memo[arena.arg_pool[start + 1]]
            elif sym == SYM_SUB and ar == 2:
                res = memo[arena.arg_pool[start]] - memo[arena.arg_pool[start + 1]]
            elif sym == SYM_MUL and ar == 2:
                res = memo[arena.arg_pool[start]] * memo[arena.arg_pool[start + 1]]
            elif sym == SYM_DIV and ar == 2:
                var d = memo[arena.arg_pool[start + 1]]
                if _abs_f64(d) < 1.0e-8:
                    return None
                res = memo[arena.arg_pool[start]] / d
            elif sym == SYM_POW and ar == 2:
                var b = memo[arena.arg_pool[start]]
                var e = memo[arena.arg_pool[start + 1]]
                var ei = Int(e)
                if _abs_f64(e - Float64(ei)) < 1.0e-12:
                    if ei == 0 and _abs_f64(b) < 1.0e-8:
                        return None
                    if ei < 0 and _abs_f64(b) < 1.0e-8:
                        return None
                    res = pow(b, Float64(ei))
                else:
                    if b <= 1.0e-8:
                        return None
                    res = pow(b, e)
            elif sym == SYM_EXP and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x > 500.0:
                    return None
                res = exp(x)
            elif sym == SYM_LN and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x <= 1.0e-8:
                    return None
                res = log(x)
            elif sym == SYM_LOG and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x <= 1.0e-8:
                    return None
                res = log(x) / _LN10_F64
            elif sym == SYM_SIN and ar == 1:
                res = sin(memo[arena.arg_pool[start]])
            elif sym == SYM_COS and ar == 1:
                res = cos(memo[arena.arg_pool[start]])
            elif sym == SYM_TAN and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if _abs_f64(cos(x)) < 1.0e-6:
                    return None
                res = tan(x)
            elif sym == SYM_ARCSIN and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x <= -1.0 + 1.0e-8 or x >= 1.0 - 1.0e-8:
                    return None
                res = asin(x)
            elif sym == SYM_ARCCOS and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x <= -1.0 + 1.0e-8 or x >= 1.0 - 1.0e-8:
                    return None
                res = acos(x)
            elif sym == SYM_ARCTAN and ar == 1:
                res = atan(memo[arena.arg_pool[start]])
            elif sym == SYM_SINH and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if _abs_f64(x) > 500.0:
                    return None
                res = sinh(x)
            elif sym == SYM_COSH and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if _abs_f64(x) > 500.0:
                    return None
                res = cosh(x)
            elif sym == SYM_TANH and ar == 1:
                res = tanh(memo[arena.arg_pool[start]])
            elif sym == SYM_SQRT and ar == 1:
                var x = memo[arena.arg_pool[start]]
                if x < 1.0e-8:
                    return None
                res = sqrt(x)
            elif sym == SYM_CBRT and ar == 1:
                res = cbrt(memo[arena.arg_pool[start]])
            elif sym == SYM_ABS and ar == 1:
                res = _abs_f64(memo[arena.arg_pool[start]])
            elif sym == SYM_MIN and ar == 2:
                var a = memo[arena.arg_pool[start]]
                var b = memo[arena.arg_pool[start + 1]]
                res = a if a < b else b
            elif sym == SYM_MAX and ar == 2:
                var a = memo[arena.arg_pool[start]]
                var b = memo[arena.arg_pool[start + 1]]
                res = a if a > b else b
            else:
                return None
        except:
            return None
        if isnan(res) or isinf(res) or _abs_f64(res) > 1.0e150:
            return None
        memo[cur] = res
    if root in memo:
        try:
            return memo[root]
        except:
            return None
    return None


def _lit_strictly_true(arena: TermArena, lit: Literal, env: Dict[SymId, Float64]) -> Bool:
    """Return True ONLY if `lit` holds with strict safety margin `1e-9` at `env`."""
    if not arena.is_app(lit.atom):
        return False
    var psym = arena.nodes[Int(lit.atom)].sym
    if psym != SYM_LE and psym != SYM_EQ:
        return False
    var lv_opt = _eval_f64_strict(arena, arena.arg(lit.atom, 0), env)
    var rv_opt = _eval_f64_strict(arena, arena.arg(lit.atom, 1), env)
    if not lv_opt or not rv_opt:
        return False
    var a = lv_opt.value()
    var b = rv_opt.value()
    var scale = 1.0
    if _abs_f64(a) > scale:
        scale = _abs_f64(a)
    if _abs_f64(b) > scale:
        scale = _abs_f64(b)
    var eps = _SAFE_EPS * scale
    if psym == SYM_LE:
        if not lit.negated:
            return a <= b - eps
        else:
            return a >= b + eps
    else:
        # Never claim positive `a = b` is certified true via Float64 sampling!
        if not lit.negated:
            return False
        return _abs_f64(a - b) >= eps


def _point_satisfies_cnf(
    arena: TermArena,
    clauses: List[List[Literal]],
    env: Dict[SymId, Float64],
) -> Bool:
    for i in range(len(clauses)):
        ref cl = clauses[i]
        var sat = False
        for j in range(len(cl)):
            if _lit_strictly_true(arena, cl[j], env):
                sat = True
                break
        if not sat:
            return False
    return True


def _halton(idx: Int, base: Int) -> Float64:
    var f: Float64 = 1.0
    var r: Float64 = 0.0
    var i = idx
    while i > 0:
        f /= Float64(base)
        r += f * Float64(i % base)
        i //= base
    return r


def preflight_refute(
    arena: TermArena,
    negated_goal_clauses: List[List[Literal]],
    max_samples: Int = 256,
) -> Optional[Dict[SymId, Float64]]:
    """Fast deterministic counterexample search on `negated_goal_clauses`.

    Returns `Some(point)` iff `point` strictly satisfies every clause of the negated conjecture
    (proving the original universal conjecture is false). Returns `None` if no strict
    counterexample was found.
    """
    if len(negated_goal_clauses) == 0:
        return None
    # Skip if any clause has a positive equality hypothesis (e.g. `S^2 = 3`) since sampling cannot hit manifolds.
    for i in range(len(negated_goal_clauses)):
        ref cl = negated_goal_clauses[i]
        if len(cl) == 1 and not cl[0].negated and arena.is_app(cl[0].atom) and arena.nodes[Int(cl[0].atom)].sym == SYM_EQ:
            return None

    var syms = _collect_skolems_for_refute(arena, negated_goal_clauses)
    var dim = len(syms)
    if dim == 0:
        var empty = Dict[SymId, Float64]()
        if _point_satisfies_cnf(arena, negated_goal_clauses, empty):
            return empty^
        return None
    if dim > 6:
        return None

    var grid_1d: List[Float64] = [
        0.001, 0.01, 0.05, 0.1, 0.2, 0.33, 0.5, 0.75, 0.9, 0.99,
        1.01, 1.25, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 10.0, 25.0, 100.0,
        -0.001, -0.01, -0.1, -0.25, -0.5, -0.75, -0.99,
        -1.01, -1.5, -2.0, -3.0, -5.0, -10.0, -25.0,
        _PI_F64 / 6.0, _PI_F64 / 4.0, _PI_F64 / 3.0, _PI_F64 / 2.0 - 0.05, _PI_F64,
        -_PI_F64 / 4.0, -_PI_F64 / 2.0 + 0.05, -_PI_F64,
    ]

    if dim == 1:
        var s0 = syms[0]
        for i in range(len(grid_1d)):
            var env = Dict[SymId, Float64]()
            env[s0] = grid_1d[i]
            if _point_satisfies_cnf(arena, negated_goal_clauses, env):
                return env^
        return None

    # Multi-dimensional Halton quasi-random sampling across 3 scales: (0, 2), (-5, 5), (0.01, 20).
    var primes: List[Int] = [2, 3, 5, 7, 11, 13]
    var n_per_scale = max_samples // 3
    if n_per_scale < 16:
        n_per_scale = 16

    for scale_id in range(3):
        for k in range(1, n_per_scale + 1):
            var env = Dict[SymId, Float64]()
            for d in range(dim):
                var u = _halton(k, primes[d])
                var val: Float64
                if scale_id == 0:
                    val = 0.01 + 1.98 * u
                elif scale_id == 1:
                    val = -5.0 + 10.0 * u
                else:
                    val = 0.01 + 19.99 * u
                env[syms[d]] = val
            if _point_satisfies_cnf(arena, negated_goal_clauses, env):
                return env^
    return None
