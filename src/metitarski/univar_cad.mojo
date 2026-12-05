"""Phase C internal RCF procedures backed by `poly_mojo` (`polynomials`) + nonlinear BAP ICP:
  1. Complete exact multi-polynomial univariate RCF decision (`decide_univariate_rcf`) and
     single-polynomial box refutation (`check_univar_poly_unsat_on_box`) delegating directly to
     `poly_mojo`'s fast 1D `DensePoly[QQ]`, `isolate_real_roots` (Descartes + quadratic refinement),
     `sign_on_interval`, `evaluate_dense`, `real_root`, `algebraic_compare`,
     `algebraic_evaluate_sparse`, and `algebraic_sign` — zero duplicated Sturm/root-isolation code
     and zero multivariate factorization overhead.
  2. Nonlinear branch-and-prune multivariate ICP (`IntvlsFP.sml`, `bap_on_fml`):
     outward-rounded Float64 interval arithmetic over bounded boxes with exact-rational midpoint
     witness verification and sound UNSAT pruning.

Strictly iterative (zero recursion) and bounded by `poly_mojo`'s deterministic `Budget`.
"""

from std.collections import Dict
from std.math import isnan, isinf
from apn_mojo import Integer, Rational
from polynomials import (
    Budget, PolyError, QQ, NoContext,
    DensePoly, Monomial as PolyMono, MonomialOrder, Term as PolyTerm, SparsePoly,
    RealAlgebraic, isolate_real_roots, sign_on_interval, evaluate_dense,
    real_root, real_rational, algebraic_compare, algebraic_sign, algebraic_evaluate_sparse,
)
from .term import (
    TermArena, TermId, SymId,
    SYM_SUB, SYM_LE, SYM_EQ, SYM_PI,
)
from .clause import Literal
from .formula import rational_to_f64
from .arith import lower_rfrac, SPoly


comptime CAD_SAT: UInt8 = 0
comptime CAD_UNSAT: UInt8 = 1
comptime CAD_UNKNOWN: UInt8 = 2


def _eval_lit_sign(s: Int, sym: SymId, negated: Bool) -> Bool:
    var holds = (s <= 0) if sym == SYM_LE else (s == 0)
    return (not holds) if negated else holds


def _make_dense_qq(coeffs: List[Rational], mut budget: Budget) raises PolyError -> DensePoly[QQ]:
    var n = len(coeffs)
    while n > 0 and coeffs[n - 1].sign() == 0:
        n -= 1
    var qq_c = List[QQ](capacity=n)
    for i in range(n):
        qq_c.append(QQ(coeffs[i]))
    return DensePoly[QQ].from_coefficients(Int64(0), NoContext(), qq_c^, budget)


def _make_sparse_qq(coeffs: List[Rational], mut budget: Budget) raises PolyError -> SparsePoly[QQ]:
    var terms = List[PolyTerm[QQ]](capacity=len(coeffs))
    for deg in range(len(coeffs)):
        if coeffs[deg].sign() == 0:
            continue
        if deg == 0:
            terms.append(PolyTerm[QQ](PolyMono(), QQ(coeffs[deg])))
        else:
            var pairs: List[Tuple[Int64, UInt32]] = [(Int64(0), UInt32(deg))]
            terms.append(PolyTerm[QQ](PolyMono(pairs^, budget), QQ(coeffs[deg])))
    return SparsePoly[QQ].from_terms(terms^, MonomialOrder(), NoContext(), budget)


def _dense_coeffs_key(coeffs: List[Rational]) -> String:
    var n = len(coeffs)
    while n > 0 and coeffs[n - 1].sign() == 0:
        n -= 1
    var out = String()
    for i in range(n):
        if i > 0:
            out += ","
        out += String(coeffs[i].numerator(), "/", coeffs[i].denominator())
    return out^


def _in_box(
    q: Rational,
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
) raises -> Bool:
    if has_lo and (q < lo_val or (lo_strict and q == lo_val)):
        return False
    if has_hi and (q > hi_val or (hi_strict and q == hi_val)):
        return False
    return True


def _pick_box_point(
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
) raises -> Optional[Rational]:
    if has_lo and has_hi:
        if lo_val > hi_val:
            return None
        if lo_val == hi_val:
            return None if (lo_strict or hi_strict) else Optional[Rational](lo_val)
        return (lo_val + hi_val) / Rational(2)
    if has_lo:
        return lo_val + Rational(1)
    if has_hi:
        return hi_val - Rational(1)
    return Rational(0)


def _check_univar_poly_unsat_impl(
    coeffs: List[Rational],
    sym: SymId,
    negated: Bool,
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
    max_steps: UInt64,
) raises -> Bool:
    if has_lo and has_hi:
        if lo_val > hi_val or (lo_val == hi_val and (lo_strict or hi_strict)):
            return True

    var budget = Budget(max_steps)
    var f = _make_dense_qq(coeffs, budget)
    if f.degree() < 1:
        var s0 = f.coefficients[0].value.sign() if len(f.coefficients) > 0 else 0
        return not _eval_lit_sign(s0, sym, negated)

    # Fast O(d) sample-point SAT filter BEFORE `sign_on_interval` / exact CAD:
    # if any valid point in the box satisfies the constraint, it is immediately NOT UNSAT!
    if has_lo and not lo_strict:
        var sl = evaluate_dense(f, QQ(lo_val), budget).value.sign()
        if _eval_lit_sign(sl, sym, negated):
            return False
    if has_hi and not hi_strict:
        var sh = evaluate_dense(f, QQ(hi_val), budget).value.sign()
        if _eval_lit_sign(sh, sym, negated):
            return False
    if has_lo and has_hi:
        if lo_val < hi_val:
            var span = hi_val - lo_val
            var p1 = (lo_val + hi_val) / Rational(2)
            if _eval_lit_sign(evaluate_dense(f, QQ(p1), budget).value.sign(), sym, negated):
                return False
            var p2 = lo_val + span / Rational(4)
            if _eval_lit_sign(evaluate_dense(f, QQ(p2), budget).value.sign(), sym, negated):
                return False
            var p3 = hi_val - span / Rational(4)
            if _eval_lit_sign(evaluate_dense(f, QQ(p3), budget).value.sign(), sym, negated):
                return False
    else:
        var pt0 = _pick_box_point(has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict)
        if case .Some(qv) = pt0:
            if _eval_lit_sign(evaluate_dense(f, QQ(qv), budget).value.sign(), sym, negated):
                return False

    # Fast path: closed/bounded interval check via `poly_mojo`'s `sign_on_interval`!
    if has_lo and has_hi:
        var strict_s = sign_on_interval(f, QQ(lo_val), QQ(hi_val), budget)
        if case .Some(sv) = strict_s:
            return not _eval_lit_sign(sv, sym, negated)

    # Exact fallback: delegate to `_decide_univar_poly_mojo_impl`, which inserts box endpoints
    # alongside isolated roots and strictly separates adjacent intervals before sector sampling!
    var clauses_u: List[List[_UnivarLit]] = [[_UnivarLit(0, sym, negated)]]
    var dense_polys: List[DensePoly[QQ]] = [f^]
    var raw_coeffs: List[List[Rational]] = [coeffs.copy()]
    var res = _decide_univar_poly_mojo_impl(
        clauses_u, dense_polys, raw_coeffs,
        has_lo, lo_val, lo_strict,
        has_hi, hi_val, hi_strict,
        budget,
    )
    return res[0] == CAD_UNSAT


def check_univar_poly_unsat_on_box(
    coeffs: List[Rational],
    sym: SymId,
    negated: Bool,
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
    max_steps: UInt64 = 1_000_000,
) -> Bool:
    """Return True iff univariate `P(x) <= 0` / `P(x) > 0` / `P(x) = 0` has NO solution on box,
    delegating directly to `poly_mojo`'s fast 1D `sign_on_interval` and `isolate_real_roots`.
    """
    try:
        return _check_univar_poly_unsat_impl(
            coeffs, sym, negated, has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict, max_steps
        )
    except:
        return False


struct _UnivarLit(Copyable, Movable):
    var poly_idx: Int
    var sym: SymId
    var negated: Bool

    def __init__(out self, poly_idx: Int, sym: SymId, negated: Bool):
        self.poly_idx = poly_idx
        self.sym = sym
        self.negated = negated

    def __init__(out self, *, copy: Self):
        self.poly_idx = copy.poly_idx
        self.sym = copy.sym
        self.negated = copy.negated


def _clauses_sat_at_rat_dense(
    clauses_u: List[List[_UnivarLit]],
    polys: List[DensePoly[QQ]],
    q: Rational,
    mut budget: Budget,
) raises PolyError -> Bool:
    var qq_q = QQ(q)
    var p_signs = List[Int](capacity=len(polys))
    for i in range(len(polys)):
        p_signs.append(evaluate_dense(polys[i], qq_q, budget).value.sign())
    for ci in range(len(clauses_u)):
        ref cl = clauses_u[ci]
        var sat = False
        for li in range(len(cl)):
            ref ul = cl[li]
            if _eval_lit_sign(p_signs[ul.poly_idx], ul.sym, ul.negated):
                sat = True
                break
        if not sat:
            return False
    return True


def _eval_coeffs_interval_f64(coeffs: List[Rational], lo: Rational, hi: Rational) -> Int:
    """Fast sound outward-rounded Float64 interval enclosure over tiny (`< 2^-40`) root interval."""
    var n = len(coeffs)
    if n == 0:
        return 0
    var xl_opt = rational_to_f64(lo)
    var xh_opt = rational_to_f64(hi)
    if not xl_opt or not xh_opt:
        return 0
    var x_lo = xl_opt.value()
    var x_hi = xh_opt.value()
    var dx_lo = abs(x_lo) * 1.0e-12 + 1.0e-300
    var dx_hi = abs(x_hi) * 1.0e-12 + 1.0e-300
    x_lo -= dx_lo
    x_hi += dx_hi
    var ct_opt = rational_to_f64(coeffs[n - 1])
    if not ct_opt:
        return 0
    var ct = ct_opt.value()
    var dc = abs(ct) * 1.0e-12 + 1.0e-300
    var acc_lo = ct - dc
    var acc_hi = ct + dc
    for i in range(n - 2, -1, -1):
        var p1 = acc_lo * x_lo
        var p2 = acc_lo * x_hi
        var p3 = acc_hi * x_lo
        var p4 = acc_hi * x_hi
        if isnan(p1) or isnan(p2) or isnan(p3) or isnan(p4):
            return 0
        var m_lo = p1
        if p2 < m_lo:
            m_lo = p2
        if p3 < m_lo:
            m_lo = p3
        if p4 < m_lo:
            m_lo = p4
        var m_hi = p1
        if p2 > m_hi:
            m_hi = p2
        if p3 > m_hi:
            m_hi = p3
        if p4 > m_hi:
            m_hi = p4
        var ci_opt = rational_to_f64(coeffs[i])
        if not ci_opt or isnan(m_lo) or isinf(m_lo) or isnan(m_hi) or isinf(m_hi):
            return 0
        var ci = ci_opt.value()
        var em = (abs(m_lo) if abs(m_lo) > abs(m_hi) else abs(m_hi)) * 1.0e-12 + 1.0e-300
        var ec = abs(ci) * 1.0e-12 + 1.0e-300
        acc_lo = m_lo - em + ci - ec
        acc_hi = m_hi + em + ci + ec
        var ea = (abs(acc_lo) if abs(acc_lo) > abs(acc_hi) else abs(acc_hi)) * 1.0e-12 + 1.0e-300
        acc_lo -= ea
        acc_hi += ea
    if acc_lo > 0.0:
        return 1
    if acc_hi < 0.0:
        return -1
    return 0


def _strict_midpoint_between(
    left: RealAlgebraic,
    right: RealAlgebraic,
    mut budget: Budget,
) raises -> Optional[Rational]:
    """Find a rational strictly in `(left, right)` given `left < right`.

    `poly_mojo`'s `algebraic_compare` guarantees only `cmp.left.high <= cmp.right.low`, not
    strict `<`. When `cmp.left.high == cmp.right.low` (touching isolating-interval boundary),
    bisect toward the shared boundary using exact `algebraic_compare` until a rational falls
    strictly inside `(left, right)`. Returns `None` only if the safety cap is exceeded.
    """
    var a_hi = left.high.value
    var b_lo = right.low.value
    if a_hi < b_lo:
        return (a_hi + b_lo) / Rational(2)

    var cmp = algebraic_compare(left, right, budget)
    var cur_l = cmp.left.copy()
    var cur_r = cmp.right.copy()
    if cur_l.high.value < cur_r.low.value:
        return (cur_l.high.value + cur_r.low.value) / Rational(2)

    var bd = cur_l.high.value
    if not cur_l.rational:
        var lo = cur_l.low.value
        for _ in range(256):
            if lo >= bd:
                break
            var m = (lo + bd) / Rational(2)
            var cm = algebraic_compare(cur_l, real_rational(QQ(m), budget), budget)
            if cm.relation < 0:
                return m
            if cm.relation == 0:
                return (m + bd) / Rational(2)
            lo = m
            cur_l = cm.left.copy()
    elif not cur_r.rational:
        var hi = cur_r.high.value
        for _ in range(256):
            if bd >= hi:
                break
            var m = (bd + hi) / Rational(2)
            var cm = algebraic_compare(real_rational(QQ(m), budget), cur_r, budget)
            if cm.relation < 0:
                return m
            if cm.relation == 0:
                return (bd + m) / Rational(2)
            hi = m
            cur_r = cm.right.copy()
    return None


def _decide_univar_poly_mojo_impl(
    clauses_u: List[List[_UnivarLit]],
    dense_polys: List[DensePoly[QQ]],
    raw_coeffs: List[List[Rational]],
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
    mut budget: Budget,
) raises -> Tuple[UInt8, Optional[Rational]]:
    # 2. Check closed finite endpoints first (fast rational SAT!).
    if has_lo and not lo_strict and _clauses_sat_at_rat_dense(clauses_u, dense_polys, lo_val, budget):
        return (CAD_SAT, lo_val)
    if has_hi and not hi_strict and _clauses_sat_at_rat_dense(clauses_u, dense_polys, hi_val, budget):
        return (CAD_SAT, hi_val)
    if has_lo and has_hi and lo_val == hi_val:
        return (CAD_UNSAT, None)

    # 3. Isolate all distinct real roots of every polynomial via `poly_mojo`'s Descartes solver!
    var all_roots = List[RealAlgebraic]()
    var root_owner = List[Int]()
    if has_lo:
        all_roots.append(real_rational(QQ(lo_val), budget))
        root_owner.append(-1)
    if has_hi:
        all_roots.append(real_rational(QQ(hi_val), budget))
        root_owner.append(-1)
    for pi in range(len(dense_polys)):
        var iso = isolate_real_roots(dense_polys[pi], budget)
        for ri in range(len(iso.exact_roots)):
            all_roots.append(real_rational(iso.exact_roots[ri], budget))
            root_owner.append(pi)
        for ri in range(len(iso.intervals)):
            all_roots.append(real_root(dense_polys[pi], iso.intervals[ri].low, iso.intervals[ri].high, budget))
            root_owner.append(pi)

    # 4. Sort & deduplicate all distinct real roots (and box endpoints) via `algebraic_compare`!
    var uniq_roots = List[RealAlgebraic](capacity=len(all_roots))
    var uniq_owner = List[Int](capacity=len(all_roots))
    for i in range(len(all_roots)):
        var r = all_roots[i].copy()
        var ow = root_owner[i]
        var pos = len(uniq_roots)
        var dup = False
        for j in range(len(uniq_roots)):
            var cmp = algebraic_compare(r, uniq_roots[j], budget).relation
            if cmp == 0:
                dup = True
                if r.rational and not uniq_roots[j].rational:
                    uniq_roots[j] = r.copy()
                    uniq_owner[j] = ow
                break
            elif cmp < 0:
                pos = j
                break
        if not dup:
            uniq_roots.insert(pos, r^)
            uniq_owner.insert(pos, ow)

    # 5. Build & test ALL exact rational sample points (every rational root + every open sector)!
    var rat_samples = List[Rational](capacity=len(uniq_roots) * 2 + 4)
    if len(uniq_roots) == 0:
        var pt = _pick_box_point(has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict)
        if case .Some(qv) = pt:
            rat_samples.append(qv)
    else:
        if not has_lo:
            rat_samples.append(uniq_roots[0].low.value - Rational(1))

        for i in range(len(uniq_roots)):
            if uniq_roots[i].rational:
                var rv = uniq_roots[i].low.value
                if _in_box(rv, has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict):
                    rat_samples.append(rv)
            if i + 1 < len(uniq_roots):
                var mid_opt = _strict_midpoint_between(uniq_roots[i], uniq_roots[i + 1], budget)
                if not mid_opt:
                    return (CAD_UNKNOWN, None)
                var mid = mid_opt.take()
                if _in_box(mid, has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict):
                    rat_samples.append(mid)

        if not has_hi:
            rat_samples.append(uniq_roots[len(uniq_roots) - 1].high.value + Rational(1))

    for i in range(len(rat_samples)):
        if _clauses_sat_at_rat_dense(clauses_u, dense_polys, rat_samples[i], budget):
            return (CAD_SAT, rat_samples[i])

    # 6. No rational point satisfied the CNF: evaluate irrational roots via `poly_mojo`!
    var sparse_polys = List[SparsePoly[QQ]]()
    var sparse_built = False
    var ra_lo = real_rational(QQ(lo_val), budget) if has_lo else real_rational(QQ(Rational(0)), budget)
    var ra_hi = real_rational(QQ(hi_val), budget) if has_hi else real_rational(QQ(Rational(0)), budget)

    for i in range(len(uniq_roots)):
        ref rr = uniq_roots[i]
        if rr.rational:
            continue
        if has_lo:
            if rr.high.value <= lo_val:
                continue
            if rr.low.value < lo_val and algebraic_compare(rr, ra_lo, budget).relation <= 0:
                continue
        if has_hi:
            if rr.low.value >= hi_val:
                continue
            if rr.high.value > hi_val and algebraic_compare(rr, ra_hi, budget).relation >= 0:
                continue

        var p_signs = List[Int](capacity=len(dense_polys))
        var pt_alg: List[Tuple[Int64, RealAlgebraic]] = [(Int64(0), rr.copy())]
        for pi in range(len(dense_polys)):
            if pi == uniq_owner[i]:
                p_signs.append(0)
                continue
            var fs = _eval_coeffs_interval_f64(raw_coeffs[pi], rr.low.value, rr.high.value)
            if fs != 0:
                p_signs.append(fs)
                continue
            if not sparse_built:
                for spi in range(len(raw_coeffs)):
                    sparse_polys.append(_make_sparse_qq(raw_coeffs[spi], budget))
                sparse_built = True
            var ev = algebraic_evaluate_sparse(sparse_polys[pi], pt_alg, budget)
            var sg = algebraic_sign(ev.value, budget).relation
            p_signs.append(sg)

        var all_sat = True
        for ci in range(len(clauses_u)):
            ref cl = clauses_u[ci]
            var cl_ok = False
            for li in range(len(cl)):
                ref ul = cl[li]
                if _eval_lit_sign(p_signs[ul.poly_idx], ul.sym, ul.negated):
                    cl_ok = True
                    break
            if not cl_ok:
                all_sat = False
                break
        if all_sat:
            return (CAD_SAT, None)

    return (CAD_UNSAT, None)


def decide_univariate_rcf(
    mut arena: TermArena,
    clauses: List[List[Literal]],
    target_sym: SymId,
    has_lo: Bool,
    lo_val: Rational,
    lo_strict: Bool,
    has_hi: Bool,
    hi_val: Rational,
    hi_strict: Bool,
    max_deg: Int = 24,
    max_steps: UInt64 = 1_000_000,
) raises -> Tuple[UInt8, Optional[Rational]]:
    """Complete exact multi-polynomial univariate RCF decision procedure backed by `poly_mojo`.

    Delegates all root isolation, root ordering, and algebraic evaluation directly to
    `poly_mojo`'s fast 1D `DensePoly[QQ]`, `isolate_real_roots` (Descartes + quadratic refinement
    to `< 2^-40`), `real_root`, `algebraic_compare`, `algebraic_evaluate_sparse`, and `algebraic_sign`.
    """
    if has_lo and has_hi:
        if lo_val > hi_val or (lo_val == hi_val and (lo_strict or hi_strict)):
            return (CAD_UNSAT, None)

    var budget = Budget(max_steps)
    var dense_polys = List[DensePoly[QQ]]()
    var raw_coeffs = List[List[Rational]]()
    var poly_idx_map = Dict[String, Int]()
    var clauses_u = List[List[_UnivarLit]](capacity=len(clauses))

    # 1. Extract all distinct univariate polynomials across all clauses.
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        if len(cl) == 0:
            return (CAD_UNSAT, None)
        var cl_u = List[_UnivarLit](capacity=len(cl))
        var clause_true = False
        for li in range(len(cl)):
            ref lit = cl[li]
            if not arena.is_app(lit.atom):
                return (CAD_UNKNOWN, None)
            var sym = arena.nodes[Int(lit.atom)].sym
            if sym != SYM_LE and sym != SYM_EQ:
                return (CAD_UNKNOWN, None)
            var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
            var rf_opt = lower_rfrac(arena, diff, max_terms=256)
            if not rf_opt:
                return (CAD_UNKNOWN, None)
            var rf = rf_opt.take()
            if len(rf.guards) > 0 or not rf.den.is_const():
                return (CAD_UNKNOWN, None)
            var dv = rf.den.const_val()
            if dv.sign() == 0:
                return (CAD_UNKNOWN, None)
            var p = rf.num.copy()
            if p.is_const():
                var cv = p.const_val() / dv
                if _eval_lit_sign(cv.sign(), sym, lit.negated):
                    clause_true = True
                    break
                continue
            var deg_max = 0
            for ti in range(len(p.terms)):
                ref t = p.terms[ti]
                if t.mono.is_one():
                    continue
                if len(t.mono.factors) != 1:
                    return (CAD_UNKNOWN, None)
                var a_id = t.mono.factors[0].atom
                if not arena.is_app(a_id) or Int(arena.nodes[Int(a_id)].arity) != 0 or arena.nodes[Int(a_id)].sym != target_sym:
                    return (CAD_UNKNOWN, None)
                if t.mono.factors[0].exp > deg_max:
                    deg_max = t.mono.factors[0].exp
            if deg_max > max_deg:
                return (CAD_UNKNOWN, None)
            var coeffs = List[Rational](capacity=deg_max + 1)
            for _ in range(deg_max + 1):
                coeffs.append(Rational(0))
            for ti in range(len(p.terms)):
                ref t = p.terms[ti]
                var d = 0 if t.mono.is_one() else t.mono.factors[0].exp
                coeffs[d] = coeffs[d] + (t.coeff / dv)
            var pk = _dense_coeffs_key(coeffs)
            var pidx: Int
            if pk in poly_idx_map:
                pidx = poly_idx_map[pk]
            else:
                try:
                    var dp = _make_dense_qq(coeffs, budget)
                    pidx = len(dense_polys)
                    poly_idx_map[pk] = pidx
                    dense_polys.append(dp^)
                    raw_coeffs.append(coeffs^)
                except:
                    return (CAD_UNKNOWN, None)
            cl_u.append(_UnivarLit(pidx, sym, lit.negated))
        if clause_true:
            continue
        if len(cl_u) == 0:
            return (CAD_UNSAT, None)
        clauses_u.append(cl_u^)

    if len(clauses_u) == 0:
        var pt = _pick_box_point(has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict)
        if case .Some(qv) = pt:
            return (CAD_SAT, qv)
        return (CAD_UNSAT, None)

    try:
        return _decide_univar_poly_mojo_impl(
            clauses_u, dense_polys, raw_coeffs,
            has_lo, lo_val, lo_strict, has_hi, hi_val, hi_strict, budget,
        )
    except:
        return (CAD_UNKNOWN, None)


# ---- Phase C Gap 19: Nonlinear Branch-and-Prune Multivariate ICP (`IntvlsFP.sml`) ----


def _f64_iv_add(a: Tuple[Float64, Float64], b: Tuple[Float64, Float64]) -> Tuple[Float64, Float64]:
    var lo = a[0] + b[0]
    var hi = a[1] + b[1]
    var e = (abs(lo) if abs(lo) > abs(hi) else abs(hi)) * 1.0e-12 + 1.0e-300
    return (lo - e, hi + e)


def _f64_iv_mul(a: Tuple[Float64, Float64], b: Tuple[Float64, Float64]) -> Tuple[Float64, Float64]:
    var p1 = a[0] * b[0]
    var p2 = a[0] * b[1]
    var p3 = a[1] * b[0]
    var p4 = a[1] * b[1]
    if isnan(p1) or isnan(p2) or isnan(p3) or isnan(p4):
        var nan_v = p1 if isnan(p1) else (p2 if isnan(p2) else (p3 if isnan(p3) else p4))
        return (nan_v, nan_v)
    var lo = p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    var hi = p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    var e = (abs(lo) if abs(lo) > abs(hi) else abs(hi)) * 1.0e-12 + 1.0e-300
    return (lo - e, hi + e)


def _f64_iv_pow(a: Tuple[Float64, Float64], exp: Int) -> Tuple[Float64, Float64]:
    if exp == 0:
        return (1.0, 1.0)
    if exp == 1:
        return a
    if exp == 2:
        if isnan(a[0]) or isnan(a[1]):
            return (a[0] + a[1], a[0] + a[1])
        var s0 = a[0] * a[0]
        var s1 = a[1] * a[1]
        var hi = s0 if s0 > s1 else s1
        var lo: Float64
        if a[0] <= 0.0 and a[1] >= 0.0:
            lo = 0.0
        else:
            lo = s0 if s0 < s1 else s1
        var e = abs(hi) * 1.0e-12 + 1.0e-300
        return (lo - e if lo > 0.0 else 0.0, hi + e)
    var acc: Tuple[Float64, Float64] = (1.0, 1.0)
    var cur = a
    var e = exp
    while e > 0:
        if (e & 1) != 0:
            acc = _f64_iv_mul(acc, cur)
        e >>= 1
        if e > 0:
            cur = _f64_iv_mul(cur, cur)
    return acc


def _eval_spoly_exact_rat(p: SPoly, model_tid: Dict[TermId, Rational]) raises -> Optional[Rational]:
    var acc = Rational(0)
    for ti in range(len(p.terms)):
        ref t = p.terms[ti]
        var term_v = t.coeff
        for fi in range(len(t.mono.factors)):
            var aid = t.mono.factors[fi].atom
            var ex = t.mono.factors[fi].exp
            var v_opt = model_tid.get(aid)
            if not v_opt:
                return None
            var b = v_opt.value()
            var pw = Rational(1)
            var e = ex
            while e > 0:
                if (e & 1) != 0:
                    pw = pw * b
                e >>= 1
                if e > 0:
                    b = b * b
            term_v = term_v * pw
        acc = acc + term_v
    return acc


struct _MultiLit(Copyable, Movable):
    var poly: SPoly
    var sym: SymId
    var negated: Bool

    def __init__(out self, var poly: SPoly, sym: SymId, negated: Bool):
        self.poly = poly^
        self.sym = sym
        self.negated = negated

    def __init__(out self, *, copy: Self):
        self.poly = copy.poly.copy()
        self.sym = copy.sym
        self.negated = copy.negated


struct _F64Term(Copyable, Movable):
    var c_lo: Float64
    var c_hi: Float64
    var var_idxs: List[Int]
    var var_exps: List[Int]

    def __init__(out self, c_lo: Float64, c_hi: Float64, var var_idxs: List[Int], var var_exps: List[Int]):
        self.c_lo = c_lo
        self.c_hi = c_hi
        self.var_idxs = var_idxs^
        self.var_exps = var_exps^

    def __init__(out self, *, copy: Self):
        self.c_lo = copy.c_lo
        self.c_hi = copy.c_hi
        self.var_idxs = copy.var_idxs.copy()
        self.var_exps = copy.var_exps.copy()


struct _F64Lit(Copyable, Movable):
    var terms: List[_F64Term]
    var sym: SymId
    var negated: Bool

    def __init__(out self, var terms: List[_F64Term], sym: SymId, negated: Bool):
        self.terms = terms^
        self.sym = sym
        self.negated = negated

    def __init__(out self, *, copy: Self):
        self.terms = copy.terms.copy()
        self.sym = copy.sym
        self.negated = copy.negated


def _compile_f64_lit(lit: _MultiLit, tid_to_idx: Dict[TermId, Int]) -> Optional[_F64Lit]:
    var terms = List[_F64Term](capacity=len(lit.poly.terms))
    for ti in range(len(lit.poly.terms)):
        ref t = lit.poly.terms[ti]
        var cf_opt = rational_to_f64(t.coeff)
        if not cf_opt:
            return None
        var cf = cf_opt.value()
        var dc = abs(cf) * 1.0e-12 + 1.0e-300
        var idxs = List[Int](capacity=len(t.mono.factors))
        var exps = List[Int](capacity=len(t.mono.factors))
        for fi in range(len(t.mono.factors)):
            var idx_opt = tid_to_idx.get(t.mono.factors[fi].atom)
            if not idx_opt:
                return None
            idxs.append(idx_opt.value())
            exps.append(t.mono.factors[fi].exp)
        terms.append(_F64Term(cf - dc, cf + dc, idxs^, exps^))
    return _F64Lit(terms^, lit.sym, lit.negated)


def _eval_f64_lit_iv(
    flit: _F64Lit,
    blo: List[Float64],
    bhi: List[Float64],
) -> Optional[Tuple[Float64, Float64]]:
    var acc: Tuple[Float64, Float64] = (0.0, 0.0)
    for ti in range(len(flit.terms)):
        ref t = flit.terms[ti]
        var term_iv: Tuple[Float64, Float64] = (t.c_lo, t.c_hi)
        for fi in range(len(t.var_idxs)):
            var vi = t.var_idxs[fi]
            var pw = _f64_iv_pow((blo[vi], bhi[vi]), t.var_exps[fi])
            term_iv = _f64_iv_mul(term_iv, pw)
            if isnan(term_iv[0]) or isinf(term_iv[0]) or isnan(term_iv[1]) or isinf(term_iv[1]):
                return None
        acc = _f64_iv_add(acc, term_iv)
        if isnan(acc[0]) or isinf(acc[0]) or isnan(acc[1]) or isinf(acc[1]):
            return None
    return acc


def _f64_lit_provably_false(flit: _F64Lit, iv: Tuple[Float64, Float64]) -> Bool:
    if flit.sym == SYM_LE:
        if not flit.negated:
            return iv[0] > 0.0
        else:
            return iv[1] <= 0.0
    else:
        if not flit.negated:
            return iv[0] > 0.0 or iv[1] < 0.0
        else:
            return iv[0] == 0.0 and iv[1] == 0.0


def _f64_to_exact_rat(x: Float64) raises -> Optional[Rational]:
    """Convert any finite IEEE-754 binary64 `Float64` to its exact `Rational` value (zero rounding)."""
    if isnan(x) or isinf(x):
        return None
    if x == 0.0:
        return Rational(0)
    var neg = x < 0.0
    var v = -x if neg else x
    var exp2 = 0
    var two52 = Float64(Int64(1) << 52)
    var two53 = Float64(Int64(1) << 53)
    while v >= two53:
        v *= 0.5
        exp2 += 1
    while v < two52:
        v *= 2.0
        exp2 -= 1
    var mant = Integer(Int64(v))
    if neg:
        mant = -mant
    if exp2 >= 0:
        var p = Integer(1)
        var b = Integer(2)
        var e = exp2
        while e > 0:
            if (e & 1) != 0:
                p = p * b
            e >>= 1
            if e > 0:
                b = b * b
        return Rational(mant * p, Integer(1))
    var p = Integer(1)
    var b = Integer(2)
    var e = -exp2
    while e > 0:
        if (e & 1) != 0:
            p = p * b
        e >>= 1
        if e > 0:
            b = b * b
    return Rational(mant, p)


def _compact_rat_in_iv(lo: Float64, hi: Float64) raises -> Optional[Rational]:
    """Pick a simple dyadic rational (or exact midpoint rational) guaranteed inside `[lo, hi]`."""
    if isnan(lo) or isnan(hi) or isinf(lo) or isinf(hi) or lo > hi:
        return None
    var mf = lo + 0.5 * (hi - lo)
    if isnan(mf) or isinf(mf):
        return None
    var lo_r_opt = _f64_to_exact_rat(lo)
    var hi_r_opt = _f64_to_exact_rat(hi)
    if not lo_r_opt or not hi_r_opt:
        return None
    var lo_r = lo_r_opt.take()
    var hi_r = hi_r_opt.take()
    var dens: List[Int64] = [1, 4, 16, 64, 256, 4096, 1048576, 16777216, 268435456]
    var abs_mf = -mf if mf < 0.0 else mf
    for di in range(len(dens)):
        var d = dens[di]
        var df = Float64(d)
        if abs_mf * df >= 1.0e15:
            break
        var s = Int64(mf * df + (0.5 if mf >= 0.0 else -0.5))
        var cand = Rational(Integer(s), Integer(d))
        if cand >= lo_r and cand <= hi_r:
            return cand
    return _f64_to_exact_rat(mf)


def _try_exact_mid_sat(
    m_clauses: List[List[_MultiLit]],
    sym_list: List[SymId],
    sym_tids: List[TermId],
    blo: List[Float64],
    bhi: List[Float64],
) raises -> Optional[Dict[SymId, Rational]]:
    var d = len(sym_list)
    var mid_tid = Dict[TermId, Rational]()
    var mid_sym = Dict[SymId, Rational]()
    for i in range(d):
        var rv_opt = _compact_rat_in_iv(blo[i], bhi[i])
        if not rv_opt:
            return None
        var mv = rv_opt.take()
        mid_tid[sym_tids[i]] = mv
        mid_sym[sym_list[i]] = mv
    for ci in range(len(m_clauses)):
        ref mcl = m_clauses[ci]
        var cl_ok = False
        for li in range(len(mcl)):
            var ev_opt = _eval_spoly_exact_rat(mcl[li].poly, mid_tid)
            if case .Some(ev) = ev_opt:
                if _eval_lit_sign(ev.sign(), mcl[li].sym, mcl[li].negated):
                    cl_ok = True
                    break
        if not cl_ok:
            return None
    return mid_sym^


def bap_multivar_icp(
    mut arena: TermArena,
    clauses: List[List[Literal]],
    sym_list: List[SymId],
    sym_tids: List[TermId],
    init_lo: List[Rational],
    init_hi: List[Rational],
    all_bounded: Bool,
    max_depth: Int = 24,
    max_boxes: Int = 4096,
) raises -> Tuple[UInt8, Optional[Dict[SymId, Rational]]]:
    """Nonlinear Branch-and-Prune ICP (`IntvlsFP.sml`, `bap_on_fml`), supporting 1..6 variables.

    Uses precompiled outward-rounded Float64 polynomial enclosures for fast sound UNSAT pruning
    and exact `Rational` verification for SAT witnesses. Exits immediately on the first unpruned
    max-depth leaf so SAT/hard queries take <0.05ms while refutable bounded queries explore cleanly.
    """
    var d = len(sym_list)
    if d < 1 or d > 6:
        return (CAD_UNKNOWN, None)

    var tid_to_idx = Dict[TermId, Int]()
    for i in range(d):
        tid_to_idx[sym_tids[i]] = i

    var m_clauses = List[List[_MultiLit]](capacity=len(clauses))
    var f_clauses = List[List[_F64Lit]](capacity=len(clauses))
    var has_eq = False
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        if len(cl) == 0:
            return (CAD_UNSAT, None)
        var mcl = List[_MultiLit](capacity=len(cl))
        var fcl = List[_F64Lit](capacity=len(cl))
        for li in range(len(cl)):
            ref lit = cl[li]
            if not arena.is_app(lit.atom):
                return (CAD_UNKNOWN, None)
            var sym = arena.nodes[Int(lit.atom)].sym
            if sym != SYM_LE and sym != SYM_EQ:
                return (CAD_UNKNOWN, None)
            if sym == SYM_EQ and not lit.negated:
                has_eq = True
            var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
            var rf_opt = lower_rfrac(arena, diff, max_terms=128)
            if not rf_opt:
                return (CAD_UNKNOWN, None)
            var rf = rf_opt.take()
            if len(rf.guards) > 0 or not rf.den.is_const() or rf.den.const_val().sign() == 0:
                return (CAD_UNKNOWN, None)
            var dv = rf.den.const_val()
            var poly = rf.num.copy()
            if dv != Rational(1):
                var inv_d = Rational(1) / dv
                var scaled_terms = poly.terms.copy()
                for ti in range(len(scaled_terms)):
                    scaled_terms[ti].coeff = scaled_terms[ti].coeff * inv_d
                poly = SPoly(scaled_terms^)
            var ml = _MultiLit(poly^, sym, lit.negated)
            var fl_opt = _compile_f64_lit(ml, tid_to_idx)
            if not fl_opt:
                return (CAD_UNKNOWN, None)
            mcl.append(ml^)
            fcl.append(fl_opt.take())
        m_clauses.append(mcl^)
        f_clauses.append(fcl^)

    # Enclose exact rational `init_lo`/`init_hi` in outward-rounded Float64 root box.
    var root_lo = List[Float64](capacity=d)
    var root_hi = List[Float64](capacity=d)
    for i in range(d):
        var fl_opt = rational_to_f64(init_lo[i])
        var fh_opt = rational_to_f64(init_hi[i])
        if not fl_opt or not fh_opt:
            return (CAD_UNKNOWN, None)
        var fl = fl_opt.value()
        var fh = fh_opt.value()
        var el = abs(fl) * 1.0e-12 + 1.0e-300
        var eh = abs(fh) * 1.0e-12 + 1.0e-300
        var rlo = fl - el
        var rhi = fh + eh
        if isnan(rlo) or isinf(rlo) or isnan(rhi) or isinf(rhi) or rlo > rhi:
            return (CAD_UNKNOWN, None)
        root_lo.append(rlo)
        root_hi.append(rhi)

    # Probe exact rational root midpoint first (fast SAT exit when non-equality query is SAT!).
    if not has_eq:
        var mid_opt = _try_exact_mid_sat(m_clauses, sym_list, sym_tids, root_lo, root_hi)
        if mid_opt:
            return (CAD_SAT, mid_opt.take())

    # Unbounded boxes can only prove SAT (never UNSAT), so cap their work tightly!
    var eff_max_boxes = max_boxes if all_bounded else (64 if max_boxes > 64 else max_boxes)
    var eff_max_depth = max_depth if all_bounded else (6 if max_depth > 6 else max_depth)

    var stack = List[Tuple[List[Float64], List[Float64], Int]]()
    stack.append((root_lo^, root_hi^, 0))
    var visited = 0

    while len(stack) > 0:
        var box = stack.pop()
        var blo = box[0].copy()
        var bhi = box[1].copy()
        var depth = box[2]
        visited += 1

        var pruned = False
        var all_provably_true = True
        for ci in range(len(f_clauses)):
            ref fcl = f_clauses[ci]
            var all_false = True
            var any_true = False
            for li in range(len(fcl)):
                var iv_opt = _eval_f64_lit_iv(fcl[li], blo, bhi)
                if not iv_opt:
                    all_false = False
                    continue
                var iv = iv_opt.value()
                if not _f64_lit_provably_false(fcl[li], iv):
                    all_false = False
                if fcl[li].sym == SYM_LE:
                    if (not fcl[li].negated and iv[1] <= 0.0) or (fcl[li].negated and iv[0] > 0.0):
                        any_true = True
                elif fcl[li].negated and (iv[0] > 0.0 or iv[1] < 0.0):
                    any_true = True
            if all_false:
                pruned = True
                break
            if not any_true:
                all_provably_true = False
        if pruned:
            continue

        # If every clause is provably satisfied on the entire interior box (or early shallow candidate),
        # verify exact compact rational midpoint for sound `CAD_SAT` witness!
        if not has_eq and (all_provably_true or (depth <= 3 and visited <= 12)):
            var sat_m = _try_exact_mid_sat(m_clauses, sym_list, sym_tids, blo, bhi)
            if sat_m:
                return (CAD_SAT, sat_m.take())

        if depth >= eff_max_depth or visited >= eff_max_boxes:
            if not has_eq:
                var sat_leaf = _try_exact_mid_sat(m_clauses, sym_list, sym_tids, blo, bhi)
                if sat_leaf:
                    return (CAD_SAT, sat_leaf.take())
            # Once a single leaf fails to prune, `CAD_UNSAT` is impossible — exit immediately!
            return (CAD_UNKNOWN, None)

        var split_dim = -1
        var best_span: Float64 = 0.0
        for i in range(d):
            if sym_list[i] == SYM_PI:
                continue
            var sp = bhi[i] - blo[i]
            if sp > best_span:
                best_span = sp
                split_dim = i
        if split_dim < 0 or best_span <= 1.0e-12:
            return (CAD_UNKNOWN, None)

        var mid = 0.5 * (blo[split_dim] + bhi[split_dim])
        if isnan(mid) or isinf(mid) or mid <= blo[split_dim] or mid >= bhi[split_dim]:
            return (CAD_UNKNOWN, None)
        var left_hi = bhi.copy()
        left_hi[split_dim] = mid
        var right_lo = blo.copy()
        right_lo[split_dim] = mid
        stack.append((right_lo^, bhi^, depth + 1))
        stack.append((blo^, left_hi^, depth + 1))

    if all_bounded:
        return (CAD_UNSAT, None)
    return (CAD_UNKNOWN, None)
