"""Fast pre-flight counterexample refutation for universally quantified real inequalities.

Evaluates the negated conjecture across a deterministic multi-scale grid and Halton low-discrepancy
sequence using outward-rounded Float64 interval arithmetic (enclosing `pi` and propagating rounding
error through `+`, `-`, `*`, `/`, `^`, and all special functions), so catastrophic cancellation
(`(X + 1e16) - 1e16`), `pi` phase amplification (`sin(1e10 * pi)`), poles, and domain boundaries
NEVER produce false counterexamples.
"""

from std.collections import Dict
from std.math import (
    exp, log, sin, cos, asin, acos, atan,
    sinh, cosh, tanh, sqrt, cbrt, isnan, isinf,
)
from apn_mojo import Integer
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
from .formula import rational_to_f64


# Exact IEEE-754 Float64 enclosures for `pi` and `ln(10)`.
comptime _PI_LO: Float64 = 3.141592653589793
comptime _PI_HI: Float64 = 3.1415926535897936
comptime _PI_MID: Float64 = 3.14159265358979323846
comptime _LN10_LO: Float64 = 2.3025850929940455
comptime _LN10_HI: Float64 = 2.302585092994046
comptime _TWO_PI_LO: Float64 = 6.283185307179586
comptime _ARITH_REL: Float64 = 1.0e-14
comptime _TRANS_REL: Float64 = 1.0e-12
comptime _MIN_ABS: Float64 = 1.0e-300
comptime _MAX_MAG: Float64 = 1.0e150


@fieldwise_init
struct _Iv(Copyable, ImplicitlyCopyable, Movable):
    """Outward-rounded closed Float64 interval `[lo, hi]`."""

    var lo: Float64
    var hi: Float64


def _abs_f64(x: Float64) -> Float64:
    return -x if x < 0.0 else x


def _dn_arith(x: Float64) -> Float64:
    return x - (_abs_f64(x) * _ARITH_REL + _MIN_ABS)


def _up_arith(x: Float64) -> Float64:
    return x + (_abs_f64(x) * _ARITH_REL + _MIN_ABS)


def _dn_trans(x: Float64) -> Float64:
    return x - (_abs_f64(x) * _TRANS_REL + _MIN_ABS)


def _up_trans(x: Float64) -> Float64:
    return x + (_abs_f64(x) * _TRANS_REL + _MIN_ABS)


def _iv_valid(iv: _Iv) -> Bool:
    if isnan(iv.lo) or isnan(iv.hi) or isinf(iv.lo) or isinf(iv.hi):
        return False
    if iv.lo > iv.hi:
        return False
    if _abs_f64(iv.lo) > _MAX_MAG or _abs_f64(iv.hi) > _MAX_MAG:
        return False
    return True


def _iv_add(a: _Iv, b: _Iv) -> Optional[_Iv]:
    var r = _Iv(_dn_arith(a.lo + b.lo), _up_arith(a.hi + b.hi))
    return r if _iv_valid(r) else None


def _iv_sub(a: _Iv, b: _Iv) -> Optional[_Iv]:
    var r = _Iv(_dn_arith(a.lo - b.hi), _up_arith(a.hi - b.lo))
    return r if _iv_valid(r) else None


def _iv_mul(a: _Iv, b: _Iv) -> Optional[_Iv]:
    var p1 = a.lo * b.lo
    var p2 = a.lo * b.hi
    var p3 = a.hi * b.lo
    var p4 = a.hi * b.hi
    var mn = p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    var mx = p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    var r = _Iv(_dn_arith(mn), _up_arith(mx))
    return r if _iv_valid(r) else None


def _iv_div(a: _Iv, b: _Iv) -> Optional[_Iv]:
    if b.lo <= 0.0 and b.hi >= 0.0:
        return None
    var q1 = a.lo / b.lo
    var q2 = a.lo / b.hi
    var q3 = a.hi / b.lo
    var q4 = a.hi / b.hi
    var mn = q1
    if q2 < mn:
        mn = q2
    if q3 < mn:
        mn = q3
    if q4 < mn:
        mn = q4
    var mx = q1
    if q2 > mx:
        mx = q2
    if q3 > mx:
        mx = q3
    if q4 > mx:
        mx = q4
    var r = _Iv(_dn_arith(mn), _up_arith(mx))
    return r if _iv_valid(r) else None


def _iv_sin(a: _Iv) -> Optional[_Iv]:
    var w = a.hi - a.lo
    if isnan(w) or isinf(w) or w < 0.0:
        return None
    if w >= _TWO_PI_LO or _abs_f64(a.lo) > 1.0e12 or _abs_f64(a.hi) > 1.0e12:
        return _Iv(-1.0, 1.0)
    var mid = a.lo + 0.5 * w
    # By MVT, |sin(x) - sin(mid)| <= |x - mid| <= r everywhere on R.
    var r = 0.5 * w + _abs_f64(mid) * _ARITH_REL + _MIN_ABS
    var sm = sin(mid)
    var lo = sm - r - _TRANS_REL
    var hi = sm + r + _TRANS_REL
    if lo < -1.0:
        lo = -1.0
    if hi > 1.0:
        hi = 1.0
    var res = _Iv(lo, hi)
    return res if _iv_valid(res) else None


def _iv_cos(a: _Iv) -> Optional[_Iv]:
    var w = a.hi - a.lo
    if isnan(w) or isinf(w) or w < 0.0:
        return None
    if w >= _TWO_PI_LO or _abs_f64(a.lo) > 1.0e12 or _abs_f64(a.hi) > 1.0e12:
        return _Iv(-1.0, 1.0)
    var mid = a.lo + 0.5 * w
    # By MVT, |cos(x) - cos(mid)| <= |x - mid| <= r everywhere on R.
    var r = 0.5 * w + _abs_f64(mid) * _ARITH_REL + _MIN_ABS
    var cm = cos(mid)
    var lo = cm - r - _TRANS_REL
    var hi = cm + r + _TRANS_REL
    if lo < -1.0:
        lo = -1.0
    if hi > 1.0:
        hi = 1.0
    var res = _Iv(lo, hi)
    return res if _iv_valid(res) else None


def _iv_pow_pos_int_scalar(x: Float64, n: Int) -> Optional[_Iv]:
    """Outward-rounded interval enclosure for `x^n` (`n >= 1`) via iterative squaring."""
    var acc = _Iv(1.0, 1.0)
    var base = _Iv(x, x)
    var e = n
    while e > 0:
        if (e & 1) != 0:
            var prod = _iv_mul(acc, base)
            if not prod:
                return None
            acc = prod.take()
        e >>= 1
        if e > 0:
            var sq = _iv_mul(base, base)
            if not sq:
                return None
            base = sq.take()
    return acc


def _iv_pow_int(a: _Iv, ei: Int) -> Optional[_Iv]:
    """Sound outward-rounded enclosure for `a^ei` with exact integer `ei`."""
    if ei == 0:
        if a.lo <= 0.0 and a.hi >= 0.0:
            return None
        return _Iv(1.0, 1.0)
    var neg_exp = ei < 0
    var n = -ei if neg_exp else ei
    if n > 1024:
        return None
    if neg_exp and a.lo <= 0.0 and a.hi >= 0.0:
        return None
    var pos_res: _Iv
    if (n & 1) == 1:
        var p_lo = _iv_pow_pos_int_scalar(a.lo, n)
        var p_hi = _iv_pow_pos_int_scalar(a.hi, n)
        if not p_lo or not p_hi:
            return None
        pos_res = _Iv(p_lo.value().lo, p_hi.value().hi)
    else:
        if a.lo >= 0.0:
            var p_lo = _iv_pow_pos_int_scalar(a.lo, n)
            var p_hi = _iv_pow_pos_int_scalar(a.hi, n)
            if not p_lo or not p_hi:
                return None
            pos_res = _Iv(p_lo.value().lo, p_hi.value().hi)
        elif a.hi <= 0.0:
            var p_lo = _iv_pow_pos_int_scalar(a.hi, n)
            var p_hi = _iv_pow_pos_int_scalar(a.lo, n)
            if not p_lo or not p_hi:
                return None
            pos_res = _Iv(p_lo.value().lo, p_hi.value().hi)
        else:
            var m = -a.lo if (-a.lo > a.hi) else a.hi
            var p_hi = _iv_pow_pos_int_scalar(m, n)
            if not p_hi:
                return None
            pos_res = _Iv(0.0, p_hi.value().hi)
    if not _iv_valid(pos_res):
        return None
    if neg_exp:
        return _iv_div(_Iv(1.0, 1.0), pos_res)
    return pos_res


def _extract_exact_int_exp(arena: TermArena, exp_tid: TermId) -> Optional[Int]:
    """Return `Some(k)` ONLY if `exp_tid` is syntactically an exact integer rational (or `-k`)
    with `|k| <= 1024`. Never snaps non-integer floats to integers!
    """
    var sign = 1
    var cur = exp_tid
    if (arena.is_app(cur) and arena.nodes[Int(cur)].sym == SYM_NEG
            and Int(arena.nodes[Int(cur)].arity) == 1):
        sign = -1
        cur = arena.arg(cur, 0)
    if not arena.is_rat(cur):
        return None
    var er = arena.rat_value(cur)
    if er.denominator() != Integer(1):
        return None
    var num = er.numerator()
    if num > Integer(1024) or num < Integer(-1024):
        return None
    try:
        return sign * Int(num)
    except:
        return None


def _collect_skolems_for_refute(
    arena: TermArena,
    clauses: List[List[Literal]],
) -> List[SymId]:
    var seen = Dict[SymId, Bool]()
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        for li in range(len(cl)):
            arena.collect_ground_syms(cl[li].atom, seen)
    var out = List[SymId](capacity=len(seen))
    for entry in seen.items():
        if entry.key != SYM_PI:
            out.append(entry.key)
    return out^


def _eval_iv_strict(
    arena: TermArena,
    root: TermId,
    env: Dict[SymId, Float64],
) -> Optional[_Iv]:
    """Iterative outward-rounded Float64 interval evaluation; returns `None` on poles/domain errors."""
    var memo = Dict[TermId, _Iv]()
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
            var fv = rational_to_f64(arena.rat_value(cur))
            if not fv:
                return None
            var iv_r = _Iv(_dn_arith(fv.value()), _up_arith(fv.value()))
            if not _iv_valid(iv_r):
                return None
            memo[cur] = iv_r
            continue
        var sym = nd.sym
        var ar = Int(nd.arity)
        if ar == 0:
            if sym == SYM_PI:
                memo[cur] = _Iv(_PI_LO, _PI_HI)
                continue
            var ev = env.get(sym)
            if case .Some(v) = ev:
                if isnan(v) or isinf(v) or _abs_f64(v) > _MAX_MAG:
                    return None
                memo[cur] = _Iv(v, v)
                continue
            return None
        if not vis:
            work.append((cur, True))
            var start = Int(nd.data)
            for k in range(ar - 1, -1, -1):
                work.append((arena.arg_pool[start + k], False))
            continue
        var start = Int(nd.data)
        var res_opt: Optional[_Iv] = None
        try:
            if sym == SYM_NEG and ar == 1:
                var a = memo[arena.arg_pool[start]]
                res_opt = _Iv(-a.hi, -a.lo)
            elif sym == SYM_ADD and ar == 2:
                res_opt = _iv_add(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
            elif sym == SYM_SUB and ar == 2:
                res_opt = _iv_sub(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
            elif sym == SYM_MUL and ar == 2:
                res_opt = _iv_mul(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
            elif sym == SYM_DIV and ar == 2:
                res_opt = _iv_div(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
            elif sym == SYM_POW and ar == 2:
                var base_iv = memo[arena.arg_pool[start]]
                var exp_tid = arena.arg_pool[start + 1]
                var ei_opt = _extract_exact_int_exp(arena, exp_tid)
                if case .Some(ei) = ei_opt:
                    res_opt = _iv_pow_int(base_iv, ei)
                else:
                    # Non-integer exponent: strictly require positive base (`b^e = exp(e * ln(b))`).
                    if base_iv.lo <= 0.0:
                        return None
                    var ln_b = _Iv(_dn_trans(log(base_iv.lo)), _up_trans(log(base_iv.hi)))
                    if not _iv_valid(ln_b):
                        return None
                    var e_iv = memo[exp_tid]
                    var prod = _iv_mul(e_iv, ln_b)
                    if not prod or prod.value().hi > 340.0:
                        return None
                    var lo_e = _dn_trans(exp(prod.value().lo))
                    if lo_e < 0.0:
                        lo_e = 0.0
                    res_opt = _Iv(lo_e, _up_trans(exp(prod.value().hi)))
            elif sym == SYM_EXP and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.hi > 340.0:
                    return None
                var lo_e = _dn_trans(exp(a.lo))
                if lo_e < 0.0:
                    lo_e = 0.0
                res_opt = _Iv(lo_e, _up_trans(exp(a.hi)))
            elif sym == SYM_LN and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo <= 0.0:
                    return None
                res_opt = _Iv(_dn_trans(log(a.lo)), _up_trans(log(a.hi)))
            elif sym == SYM_LOG and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo <= 0.0:
                    return None
                var ln_a = _Iv(_dn_trans(log(a.lo)), _up_trans(log(a.hi)))
                if not _iv_valid(ln_a):
                    return None
                res_opt = _iv_div(ln_a, _Iv(_LN10_LO, _LN10_HI))
            elif sym == SYM_SIN and ar == 1:
                res_opt = _iv_sin(memo[arena.arg_pool[start]])
            elif sym == SYM_COS and ar == 1:
                res_opt = _iv_cos(memo[arena.arg_pool[start]])
            elif sym == SYM_TAN and ar == 1:
                var a = memo[arena.arg_pool[start]]
                var sv = _iv_sin(a)
                var cv = _iv_cos(a)
                if sv and cv:
                    res_opt = _iv_div(sv.value(), cv.value())
            elif sym == SYM_ARCSIN and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo < -1.0 or a.hi > 1.0:
                    return None
                res_opt = _Iv(_dn_trans(asin(a.lo)), _up_trans(asin(a.hi)))
            elif sym == SYM_ARCCOS and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo < -1.0 or a.hi > 1.0:
                    return None
                # `arccos` is strictly decreasing on `[-1, 1]`.
                res_opt = _Iv(_dn_trans(acos(a.hi)), _up_trans(acos(a.lo)))
            elif sym == SYM_ARCTAN and ar == 1:
                var a = memo[arena.arg_pool[start]]
                res_opt = _Iv(_dn_trans(atan(a.lo)), _up_trans(atan(a.hi)))
            elif sym == SYM_SINH and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if _abs_f64(a.lo) > 340.0 or _abs_f64(a.hi) > 340.0:
                    return None
                res_opt = _Iv(_dn_trans(sinh(a.lo)), _up_trans(sinh(a.hi)))
            elif sym == SYM_COSH and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if _abs_f64(a.lo) > 340.0 or _abs_f64(a.hi) > 340.0:
                    return None
                if a.lo >= 0.0:
                    res_opt = _Iv(_dn_trans(cosh(a.lo)), _up_trans(cosh(a.hi)))
                elif a.hi <= 0.0:
                    res_opt = _Iv(_dn_trans(cosh(a.hi)), _up_trans(cosh(a.lo)))
                else:
                    var m = -a.lo if (-a.lo > a.hi) else a.hi
                    res_opt = _Iv(1.0, _up_trans(cosh(m)))
            elif sym == SYM_TANH and ar == 1:
                var a = memo[arena.arg_pool[start]]
                var lo_t = _dn_trans(tanh(a.lo))
                var hi_t = _up_trans(tanh(a.hi))
                if lo_t < -1.0:
                    lo_t = -1.0
                if hi_t > 1.0:
                    hi_t = 1.0
                res_opt = _Iv(lo_t, hi_t)
            elif sym == SYM_SQRT and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo < 0.0:
                    return None
                var lo_s = _dn_trans(sqrt(a.lo))
                if lo_s < 0.0:
                    lo_s = 0.0
                res_opt = _Iv(lo_s, _up_trans(sqrt(a.hi)))
            elif sym == SYM_CBRT and ar == 1:
                var a = memo[arena.arg_pool[start]]
                res_opt = _Iv(_dn_trans(cbrt(a.lo)), _up_trans(cbrt(a.hi)))
            elif sym == SYM_ABS and ar == 1:
                var a = memo[arena.arg_pool[start]]
                if a.lo >= 0.0:
                    res_opt = a
                elif a.hi <= 0.0:
                    res_opt = _Iv(-a.hi, -a.lo)
                else:
                    var m = -a.lo if (-a.lo > a.hi) else a.hi
                    res_opt = _Iv(0.0, m)
            elif sym == SYM_MIN and ar == 2:
                var a = memo[arena.arg_pool[start]]
                var b = memo[arena.arg_pool[start + 1]]
                res_opt = _Iv(a.lo if a.lo < b.lo else b.lo, a.hi if a.hi < b.hi else b.hi)
            elif sym == SYM_MAX and ar == 2:
                var a = memo[arena.arg_pool[start]]
                var b = memo[arena.arg_pool[start + 1]]
                res_opt = _Iv(a.lo if a.lo > b.lo else b.lo, a.hi if a.hi > b.hi else b.hi)
            else:
                return None
        except:
            return None
        if not res_opt or not _iv_valid(res_opt.value()):
            return None
        memo[cur] = res_opt.take()
    if root in memo:
        try:
            return memo[root]
        except:
            return None
    return None


def _lit_strictly_true(arena: TermArena, lit: Literal, env: Dict[SymId, Float64]) -> Bool:
    """Return True ONLY if outward-rounded interval evaluation certifies `lit` holds at `env`."""
    if not arena.is_app(lit.atom) or Int(arena.nodes[Int(lit.atom)].arity) != 2:
        return False
    var psym = arena.nodes[Int(lit.atom)].sym
    if psym != SYM_LE and psym != SYM_EQ:
        return False
    var lv_opt = _eval_iv_strict(arena, arena.arg(lit.atom, 0), env)
    var rv_opt = _eval_iv_strict(arena, arena.arg(lit.atom, 1), env)
    if not lv_opt or not rv_opt:
        return False
    var a = lv_opt.value()
    var b = rv_opt.value()
    if psym == SYM_LE:
        if not lit.negated:
            # Certified `a <= b` iff every point in `A` is `<=` every point in `B`, strictly separated
            # except when both are exact identical point intervals (e.g. `0 <= 0`).
            return a.hi < b.lo or (a.lo == a.hi and b.lo == b.hi and a.hi <= b.lo)
        else:
            # Certified `~(a <= b)` (`a > b`) iff `a.lo > b.hi`.
            return a.lo > b.hi
    else:
        # Never claim positive `a = b` is certified true via Float64 interval sampling!
        if not lit.negated:
            return False
        return a.hi < b.lo or b.hi < a.lo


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

    Returns `Some(point)` iff outward-rounded interval evaluation certifies `point` satisfies
    every clause of the negated conjecture (proving the original universal conjecture is false).
    Returns `None` if no certified counterexample was found.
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
        _PI_MID / 6.0, _PI_MID / 4.0, _PI_MID / 3.0, _PI_MID / 2.0 - 0.05, _PI_MID,
        -_PI_MID / 4.0, -_PI_MID / 2.0 + 0.05, -_PI_MID,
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
