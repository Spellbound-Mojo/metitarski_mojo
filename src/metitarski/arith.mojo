"""Literal and clause arithmetic simplification, special-function isolation,
arithmetic tautology deletion, and MetiTarski clause-splitting rules.

Pure sparse polynomial (`SPoly`) and guarded rational-function (`RFrac`) algebra
lives in `poly.mojo` and is re-exported here for backward compatibility.
"""

from std.collections import Dict
from fp.data import Result, Ok, Err
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    KIND_RAT, KIND_APP,
    SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_COSH, SYM_SINH, SYM_TANH,
    SYM_ARCSIN, SYM_ARCTAN, SYM_SQRT, SYM_CBRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    SYM_FIRST_USER,
    is_special_sym,
)
from .clause import Literal, Clause, sort_and_dedup_lits, simplify_clause_eq_rules
from .kbo import kbo_compare_checked, KBO_GREATER, select_maximal_literals_checked, kbo_error_message, KBOFailure
from .poly import (
    MonoFactor, Monomial, SPolyTerm, SPoly, RFrac,
    spoly_add, spoly_neg, spoly_sub, spoly_scale, spoly_mul, spoly_pow,
    spoly_to_term, lower_rfrac,
    mono_lt, spoly_is_strictly_pos, spoly_is_nonneg,
    strip_strictly_pos_factors, merge_guards, rfrac_to_term,
    kbo_or_term_gt_checked,
)


def _max_special_atom(arena: TermArena, p: SPoly) -> Result[Optional[TermId], KBOFailure]:
    """Find the KBO-maximal special-function atom occurring in `p` (`Poly.sml:55-58`)."""
    var best: Optional[TermId] = None
    for i in range(len(p.terms)):
        ref factors = p.terms[i].mono.factors
        for j in range(len(factors)):
            var atom = factors[j].atom
            if not arena.is_app(atom):
                continue
            if not is_special_sym(arena.nodes[Int(atom)].sym, Int(arena.nodes[Int(atom)].arity)):
                continue
            if case .Some(cur_best) = best:
                var greater = kbo_or_term_gt_checked(arena, atom, cur_best)
                if greater.is_err():
                    return Err(greater.get[1]().value.copy())
                if greater.get[0]().value:
                    best = atom
            else:
                best = atom
    return Ok(best)


def _extract_linear_in_atom(p: SPoly, atom: TermId) raises -> Optional[Tuple[SPoly, SPoly]]:
    """If `p = coeff_poly * atom + rest` (degree 1 in `atom`, no higher powers), return `(coeff_poly, rest)`."""
    var c_terms = List[SPolyTerm]()
    var r_terms = List[SPolyTerm]()
    var found = False
    for i in range(len(p.terms)):
        var d = p.terms[i].mono.degree_of(atom)
        if d > 1:
            return None
        elif d == 1:
            found = True
            c_terms.append(SPolyTerm(p.terms[i].mono.remove_atom(atom), p.terms[i].coeff))
        else:
            r_terms.append(p.terms[i].copy())
    if not found:
        return None
    # Sort `c_terms` canonically.
    for i in range(1, len(c_terms)):
        var key = c_terms[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(key.mono, c_terms[j].mono):
            c_terms[j + 1] = c_terms[j].copy()
            j -= 1
        c_terms[j + 1] = key^
    return (SPoly(c_terms^), SPoly(r_terms^))


def _extract_horner_in_atom(p: SPoly, atom: TermId) raises -> Optional[Tuple[SPoly, SPoly]]:
    """Horner extraction `p = atom * Q + R` for arbitrary degree >= 1 in `atom`."""
    var q_terms = List[SPolyTerm]()
    var r_terms = List[SPolyTerm]()
    var found = False
    for i in range(len(p.terms)):
        var d = p.terms[i].mono.degree_of(atom)
        if d >= 1:
            found = True
            # Decrement exponent of `atom` by 1.
            var new_fs = List[MonoFactor](capacity=len(p.terms[i].mono.factors))
            for j in range(len(p.terms[i].mono.factors)):
                ref f = p.terms[i].mono.factors[j]
                if f.atom == atom:
                    if f.exp > 1:
                        new_fs.append(MonoFactor(f.atom, f.exp - 1))
                else:
                    new_fs.append(f.copy())
            q_terms.append(SPolyTerm(Monomial(new_fs^), p.terms[i].coeff))
        else:
            r_terms.append(p.terms[i].copy())
    if not found:
        return None
    for i in range(1, len(q_terms)):
        var key = q_terms[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(key.mono, q_terms[j].mono):
            q_terms[j + 1] = q_terms[j].copy()
            j -= 1
        q_terms[j + 1] = key^
    return (SPoly(q_terms^), SPoly(r_terms^))


def _poly_contains_atom(p: SPoly, atom: TermId) -> Bool:
    for i in range(len(p.terms)):
        if p.terms[i].mono.degree_of(atom) > 0:
            return True
    return False


def _max_div_atom(arena: TermArena, p: SPoly) -> Result[Optional[TermId], KBOFailure]:
    """Find the KBO-maximal quotient atom `A / B` occurring in `p` (`Poly.sml:60-69`)."""
    var best: Optional[TermId] = None
    for i in range(len(p.terms)):
        ref factors = p.terms[i].mono.factors
        for j in range(len(factors)):
            var atom = factors[j].atom
            if not arena.is_app(atom):
                continue
            if arena.nodes[Int(atom)].sym != SYM_DIV or Int(arena.nodes[Int(atom)].arity) != 2:
                continue
            if case .Some(cur_best) = best:
                var greater = kbo_or_term_gt_checked(arena, atom, cur_best)
                if greater.is_err():
                    return Err(greater.get[1]().value.copy())
                if greater.get[0]().value:
                    best = atom
            else:
                best = atom
    return Ok(best)


def _try_isolate_quotient(
    mut arena: TermArena,
    sym: SymId,
    negated: Bool,
    diff_term: TermId,
) raises -> Result[Optional[Tuple[Literal, List[TermId]]], KBOFailure]:
    """Isolate the KBO-maximal quotient without cross-multiplying, preserving checked failures."""
    var rf_opt = lower_rfrac(arena, diff_term, keep_nonconst_div_atomic=True)
    if not rf_opt:
        return Ok(Optional[Tuple[Literal, List[TermId]]]())
    var rf = rf_opt.take()
    if not rf.den.is_const() or rf.den.const_val().sign() == 0:
        return Ok(Optional[Tuple[Literal, List[TermId]]]())
    var poly = spoly_scale(rf.num, Rational(1) / rf.den.const_val())
    var max_q_result = _max_div_atom(arena, poly)
    if max_q_result.is_err():
        return Err(max_q_result.get[1]().value.copy())
    if case .Some(q_atom) = max_q_result.get[0]().value:
        var lin = _extract_linear_in_atom(poly, q_atom)
        if not lin:
            return Ok(Optional[Tuple[Literal, List[TermId]]]())
        var pair = lin.take()
        var c_poly = pair[0].copy()
        var rest = pair[1].copy()
        if not c_poly.is_const() or c_poly.const_val().sign() == 0 or rest.is_zero():
            return Ok(Optional[Tuple[Literal, List[TermId]]]())
        var q_den = arena.arg(q_atom, 1)
        var max_special = _max_special_atom(arena, rest)
        if max_special.is_err():
            return Err(max_special.get[1]().value.copy())
        var beneficial = arena.has_special(q_den) or Bool(max_special.get[0]().value)
        if not beneficial:
            return Ok(Optional[Tuple[Literal, List[TermId]]]())
        var cv = c_poly.const_val()
        var rhs_poly = spoly_scale(spoly_neg(rest), Rational(1) / cv)
        var rhs_t = spoly_to_term(arena, rhs_poly)
        var out_lit: Literal
        if sym == SYM_EQ or cv.sign() > 0:
            out_lit = Literal(negated, arena.mk_binary(sym, q_atom, rhs_t))
        else:
            out_lit = Literal(negated, arena.mk_binary(SYM_LE, rhs_t, q_atom))
        return Ok(Optional[Tuple[Literal, List[TermId]]]((out_lit, rf.guards.copy())))
    return Ok(Optional[Tuple[Literal, List[TermId]]]())



def _collect_special_atoms_sorted(arena: TermArena, a: SPoly, b: SPoly, c: SPoly, d: SPoly) -> Result[List[TermId], KBOFailure]:
    """Collect distinct special-function atoms across 4 polynomials, sorted KBO-descending."""
    var seen = Dict[TermId, Bool]()
    var out = List[TermId]()
    var polys: List[SPoly] = [a.copy(), b.copy(), c.copy(), d.copy()]
    for pi in range(len(polys)):
        ref p = polys[pi]
        for ti in range(len(p.terms)):
            ref fs = p.terms[ti].mono.factors
            for fi in range(len(fs)):
                var atom = fs[fi].atom
                if atom in seen:
                    continue
                if arena.is_app(atom) and is_special_sym(arena.nodes[Int(atom)].sym, Int(arena.nodes[Int(atom)].arity)):
                    seen[atom] = True
                    out.append(atom)
    # Insertion sort descending by `Poly.sml:55-58` `priority_aux` (KBO with `Term.compare` tie-break).
    for i in range(1, len(out)):
        var key = out[i]
        var j = i - 1
        while j >= 0:
            var greater = kbo_or_term_gt_checked(arena, key, out[j])
            if greater.is_err():
                return Err(greater.get[1]().value.copy())
            if not greater.get[0]().value:
                break
            out[j + 1] = out[j]
            j -= 1
        out[j + 1] = key
    return Ok(out^)


def _try_isolate_one_special(
    mut arena: TermArena,
    sym: SymId,
    negated: Bool,
    rf_l: RFrac,
    rf_r: RFrac,
    sf: TermId,
    allow_indet_product: Bool = True,
    max_terms: Int = 512,
) raises -> Optional[Literal]:
    # Allow `sf <= A / (... * sf)` and `A / (... * sf) <= sf` (created by `product_split` on `sf^2`!):
    # only reject if `sf` appears in a denominator on a side that ALSO has `sf` in its numerator,
    # or if `sf` appears in BOTH denominators!
    var in_l_num = _poly_contains_atom(rf_l.num, sf)
    var in_l_den = _poly_contains_atom(rf_l.den, sf)
    var in_r_num = _poly_contains_atom(rf_r.num, sf)
    var in_r_den = _poly_contains_atom(rf_r.den, sf)
    if (in_l_num and in_l_den) or (in_r_num and in_r_den) or (in_l_den and in_r_den):
        return None
    if not in_l_num and not in_r_num:
        return None

    var one_poly = SPoly.from_rat(Rational(1))
    var cl: SPoly
    var rest_l_num: SPoly
    var rest_l_den: SPoly
    if in_l_num:
        if not rf_l.den.is_const() or rf_l.den.const_val().sign() == 0:
            return None
        var pl = spoly_scale(rf_l.num, Rational(1) / rf_l.den.const_val())
        var lin_l = _extract_linear_in_atom(pl, sf)
        if not lin_l:
            return None
        var pair_l = lin_l.take()
        cl = pair_l[0].copy()
        rest_l_num = pair_l[1].copy()
        rest_l_den = one_poly.copy()
    else:
        cl = SPoly.zero()
        rest_l_num = rf_l.num.copy()
        rest_l_den = rf_l.den.copy()

    var cr: SPoly
    var rest_r_num: SPoly
    var rest_r_den: SPoly
    if in_r_num:
        if not rf_r.den.is_const() or rf_r.den.const_val().sign() == 0:
            return None
        var pr = spoly_scale(rf_r.num, Rational(1) / rf_r.den.const_val())
        var lin_r = _extract_linear_in_atom(pr, sf)
        if not lin_r:
            return None
        var pair_r = lin_r.take()
        cr = pair_r[0].copy()
        rest_r_num = pair_r[1].copy()
        rest_r_den = one_poly.copy()
    else:
        cr = SPoly.zero()
        rest_r_num = rf_r.num.copy()
        rest_r_den = rf_r.den.copy()

    var c = spoly_sub(cl, cr)
    if c.is_zero():
        return None

    # Compute `rest = rest_r - rest_l` so literal is `c * sf <= rest_num / rest_den`.
    var rest_num: SPoly
    var rest_den: SPoly
    if rest_r_den.is_const() and rest_l_den.is_const():
        var sr = spoly_scale(rest_r_num, Rational(1) / rest_r_den.const_val())
        var sl = spoly_scale(rest_l_num, Rational(1) / rest_l_den.const_val())
        rest_num = spoly_sub(sr, sl)
        rest_den = one_poly.copy()
    else:
        var p1 = spoly_mul(rest_r_num, rest_l_den, max_terms)
        var p2 = spoly_mul(rest_l_num, rest_r_den, max_terms)
        var dn = spoly_mul(rest_r_den, rest_l_den, max_terms)
        if not p1 or not p2 or not dn:
            return None
        rest_num = spoly_sub(p1.value(), p2.value())
        rest_den = dn.value().copy()

    if c.is_const():
        var cv = c.const_val()
        if cv.sign() == 0:
            return None
        var bound_t = rfrac_to_term(arena, spoly_scale(rest_num, Rational(1) / cv), rest_den)
        if sym == SYM_EQ or cv.sign() > 0:
            return Literal(negated, arena.mk_binary(sym, sf, bound_t))
        return Literal(negated, arena.mk_binary(SYM_LE, bound_t, sf))

    if spoly_is_strictly_pos(arena, c):
        var new_den = spoly_mul(rest_den, c, max_terms)
        if new_den:
            var bound_t = rfrac_to_term(arena, rest_num, new_den.value())
            return Literal(negated, arena.mk_binary(sym, sf, bound_t))

    var neg_c = spoly_neg(c)
    if spoly_is_strictly_pos(arena, neg_c):
        var new_den = spoly_mul(rest_den, neg_c, max_terms)
        if new_den:
            var bound_t = rfrac_to_term(arena, spoly_neg(rest_num), new_den.value())
            if sym == SYM_EQ:
                return Literal(negated, arena.mk_binary(SYM_EQ, sf, bound_t))
            return Literal(negated, arena.mk_binary(SYM_LE, bound_t, sf))

    # Indeterminate-sign factor `c`: emit `sf * c <= rhs` for product_split ONLY for the
    # Horner-dominant special function (`allow_indet_product=True`) when `rest_den` is constant.
    if allow_indet_product and sym == SYM_LE and rest_den.is_const():
        var fac_t = spoly_to_term(arena, c)
        var rhs_t = rfrac_to_term(arena, rest_num, rest_den)
        var prod_t = arena.mk_binary(SYM_MUL, sf, fac_t)
        return Literal(negated, arena.mk_binary(SYM_LE, prod_t, rhs_t))

    return None


def _try_isolate_special(
    mut arena: TermArena,
    sym: SymId,
    negated: Bool,
    rf_l: RFrac,
    rf_r: RFrac,
    max_terms: Int = 512,
) raises -> Result[Optional[Literal], KBOFailure]:
    """Isolate the KBO-largest linearly-isolatable special function with checked ordering."""
    var candidates = _collect_special_atoms_sorted(arena, rf_l.num, rf_l.den, rf_r.num, rf_r.den)
    if candidates.is_err():
        return Err(candidates.get[1]().value.copy())
    ref cands = candidates.get[0]().value
    var both_const_den = rf_l.den.is_const() and rf_r.den.is_const()
    for ci in range(len(cands)):
        var res = _try_isolate_one_special(
            arena, sym, negated, rf_l, rf_r, cands[ci],
            allow_indet_product=(ci == 0),
            max_terms=max_terms,
        )
        if res:
            return Ok(Optional[Literal](res.take()))
        if both_const_den:
            break
    return Ok(Optional[Literal]())


def _normalize_coeff_scale(p: SPoly) raises -> SPoly:
    """Scale `p` by a positive rational so the leading/last term has unit or clean integer scale."""
    if len(p.terms) == 0:
        return p.copy()
    var lc = p.terms[len(p.terms) - 1].coeff
    var abs_lc = -lc if lc.sign() < 0 else lc
    if abs_lc == Rational(1) or abs_lc.sign() == 0:
        return p.copy()
    return spoly_scale(p, Rational(1) / abs_lc)


# Literal simplification outcome tags:
comptime LIT_KEEP: UInt8 = 0
comptime LIT_TRUE: UInt8 = 1   # Clause is a tautology!
comptime LIT_FALSE: UInt8 = 2  # Literal is false and deleted from clause!


def _try_split_mul_rat(arena: TermArena, tid: TermId) -> Optional[Tuple[TermId, Rational]]:
    """If `tid` is `t * r` or `r * t` with exact rational `r`, return `(t, r)` (`Poly.sml:463,487,512`)."""
    if not arena.is_app(tid) or arena.nodes[Int(tid)].sym != SYM_MUL or Int(arena.nodes[Int(tid)].arity) != 2:
        return None
    var a0 = arena.arg(tid, 0)
    var a1 = arena.arg(tid, 1)
    if arena.is_rat(a1):
        return (a0, arena.rat_value(a1))
    if arena.is_rat(a0):
        return (a1, arena.rat_value(a0))
    return None


def _simp_rel_zero(
    mut arena: TermArena,
    lit: Literal,
    mut extra: List[Literal],
) raises -> Optional[Tuple[UInt8, Literal]]:
    """MetiTarski `Poly.sml` `simp_rel_zero`: simplify `f(t) <= 0`, `0 <= f(t)`, `f(t) = 0`,
    and `t * r <= 0`, `0 <= t * r`, `t * r = 0` for rational `r`.
    """
    var atom = lit.atom
    if not arena.is_app(atom):
        return None
    var rel = arena.nodes[Int(atom)].sym
    if rel != SYM_LE and rel != SYM_EQ:
        return None
    var lhs = arena.arg(atom, 0)
    var rhs = arena.arg(atom, 1)
    var lhs_zero = arena.is_rat(lhs) and arena.rat_value(lhs).sign() == 0
    var rhs_zero = arena.is_rat(rhs) and arena.rat_value(rhs).sign() == 0
    if not lhs_zero and not rhs_zero:
        return None
    var zero = arena.mk_int(0)
    var one = arena.mk_int(1)
    var neg_one = arena.mk_int(-1)

    if rel == SYM_EQ:
        var target = rhs if lhs_zero else lhs
        var mr = _try_split_mul_rat(arena, target)
        if case .Some(pair) = mr:
            var t = pair[0]
            var r = pair[1]
            if r.sign() == 0:
                if arena.has_div(t):
                    return None
                return (LIT_FALSE if lit.negated else LIT_TRUE, lit.copy())
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, t, zero)))
        if not arena.is_app(target) or Int(arena.nodes[Int(target)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(target)].sym
        var arg0 = arena.arg(target, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            if arena.has_div(arg0):
                return None
            return (LIT_TRUE if lit.negated else LIT_FALSE, lit.copy())
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, one)))
        if fsym == SYM_SQRT:
            # Domain guard: `sqrt(t)` is only real when `0 <= t`; emit `~(0 <= t)` so
            # negative arguments cannot be falsely simplified over R.
            extra.append(Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, zero)))
        if fsym == SYM_ARCSIN:
            # Domain guard: `arcsin(t)` is only real when `-1 <= t <= 1`.
            extra.append(Literal(True, arena.mk_binary(SYM_LE, neg_one, arg0)))
            extra.append(Literal(True, arena.mk_binary(SYM_LE, arg0, one)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, zero)))
        if (fsym == SYM_ABS or fsym == SYM_ARCTAN
                or fsym == SYM_SINH or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, zero)))
        return None

    # rel == SYM_LE
    if rhs_zero:
        # f(t) <= 0 or (t * r) <= 0
        var mr = _try_split_mul_rat(arena, lhs)
        if case .Some(pair) = mr:
            var t = pair[0]
            var r = pair[1]
            if r.sign() == 0:
                if arena.has_div(t):
                    return None
                return (LIT_FALSE if lit.negated else LIT_TRUE, lit.copy())
            if r.sign() > 0:
                return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, t, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, zero, t)))
        if not arena.is_app(lhs) or Int(arena.nodes[Int(lhs)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(lhs)].sym
        var arg0 = arena.arg(lhs, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            if arena.has_div(arg0):
                return None
            return (LIT_TRUE if lit.negated else LIT_FALSE, lit.copy())
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, one)))
        if fsym == SYM_SQRT:
            extra.append(Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, zero)))
        if fsym == SYM_ARCSIN:
            extra.append(Literal(True, arena.mk_binary(SYM_LE, neg_one, arg0)))
            extra.append(Literal(True, arena.mk_binary(SYM_LE, arg0, one)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, zero)))
        if (fsym == SYM_ARCTAN or fsym == SYM_SINH
                or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, zero)))
        return None
    else:
        # 0 <= f(t) or 0 <= (t * r)
        var mr = _try_split_mul_rat(arena, rhs)
        if case .Some(pair) = mr:
            var t = pair[0]
            var r = pair[1]
            if r.sign() == 0:
                if arena.has_div(t):
                    return None
                return (LIT_FALSE if lit.negated else LIT_TRUE, lit.copy())
            if r.sign() > 0:
                return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, zero, t)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, t, zero)))
        if not arena.is_app(rhs) or Int(arena.nodes[Int(rhs)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(rhs)].sym
        var arg0 = arena.arg(rhs, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            if arena.has_div(arg0):
                return None
            return (LIT_FALSE if lit.negated else LIT_TRUE, lit.copy())
        if fsym == SYM_SQRT:
            if not lit.negated:
                # Positive `0 <= sqrt(t)` is only provably true over R when `0 <= t` holds.
                var rf_arg = lower_rfrac(arena, arg0)
                if case .Some(rfa) = rf_arg:
                    if (len(rfa.guards) == 0 and rfa.den.is_const()
                            and rfa.den.const_val().sign() > 0 and spoly_is_nonneg(arena, rfa.num)):
                        return (LIT_TRUE, lit.copy())
                return None
            # Negated `~(0 <= sqrt(t))` is only contradictory when `0 <= t`; rewrite to `~(0 <= t)`.
            return (LIT_KEEP, Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, one, arg0)))
        if fsym == SYM_ARCSIN:
            extra.append(Literal(True, arena.mk_binary(SYM_LE, neg_one, arg0)))
            extra.append(Literal(True, arena.mk_binary(SYM_LE, arg0, one)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, zero, arg0)))
        if (fsym == SYM_ARCTAN or fsym == SYM_SINH
                or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, zero, arg0)))
        return None


def _emit_guards_excluding_den(
    mut arena: TermArena,
    guards: List[TermId],
    surviving_den: Optional[TermId],
    mut extra: List[Literal],
) raises:
    """Emit `g = 0` for every guard `g` not preserved verbatim as `surviving_den`."""
    var zero = arena.mk_int(0)
    for i in range(len(guards)):
        if case .Some(sd) = surviving_den:
            if guards[i] == sd:
                continue
        extra.append(Literal(False, arena.mk_binary(SYM_EQ, guards[i], zero)))


def _is_flat_div(arena: TermArena, t: TermId) -> Bool:
    return (
        arena.is_app(t)
        and arena.nodes[Int(t)].sym == SYM_DIV
        and Int(arena.nodes[Int(t)].arity) == 2
        and not arena.has_div(arena.arg(t, 0))
        and not arena.has_div(arena.arg(t, 1))
    )


def _surviving_lit_den(arena: TermArena, lit: Literal) -> Optional[TermId]:
    """If `lit` is a comparison whose LHS or RHS is a single `SYM_DIV`, return its denominator."""
    if not arena.is_app(lit.atom) or Int(arena.nodes[Int(lit.atom)].arity) != 2:
        return None
    var lhs = arena.arg(lit.atom, 0)
    var rhs = arena.arg(lit.atom, 1)
    if arena.is_app(lhs) and arena.nodes[Int(lhs)].sym == SYM_DIV and Int(arena.nodes[Int(lhs)].arity) == 2:
        return arena.arg(lhs, 1)
    if arena.is_app(rhs) and arena.nodes[Int(rhs)].sym == SYM_DIV and Int(arena.nodes[Int(rhs)].arity) == 2:
        return arena.arg(rhs, 1)
    return None


def _simp_term_independent(
    mut arena: TermArena,
    t: TermId,
    mut extra: List[Literal],
) raises -> TermId:
    """Simplify one side of a non-ground comparison independently (`Poly.sml:555-557`)."""
    var rf_opt = lower_rfrac(arena, t)
    if not rf_opt:
        return t
    var rf = rf_opt.take()
    var zero = arena.mk_int(0)
    if rf.den.is_const():
        var dv = rf.den.const_val()
        if dv.sign() == 0:
            return t
        for i in range(len(rf.guards)):
            extra.append(Literal(False, arena.mk_binary(SYM_EQ, rf.guards[i], zero)))
        return spoly_to_term(arena, spoly_scale(rf.num, Rational(1) / dv))
    var already_single_quo = (
        arena.is_app(t) and arena.nodes[Int(t)].sym == SYM_DIV
        and Int(arena.nodes[Int(t)].arity) == 2
        and not arena.has_div(arena.arg(t, 0))
        and not arena.has_div(arena.arg(t, 1))
    )
    var num_t = spoly_to_term(arena, rf.num)
    var den_t = spoly_to_term(arena, rf.den)
    var skip_den: Optional[TermId] = Optional[TermId](den_t) if already_single_quo else None
    _emit_guards_excluding_den(arena, rf.guards, skip_den, extra)
    return arena.mk_binary(SYM_DIV, num_t, den_t)


def _simplify_literal_arith_once(
    mut arena: TermArena,
    lit: Literal,
    mut extra: List[Literal],
    ground_only: Bool,
) raises -> Result[Tuple[UInt8, Literal], KBOFailure]:
    """Single non-recursive pass of literal arithmetic simplification (`Poly.sml:539-572`)."""
    var atom = lit.atom
    if not arena.is_app(atom):
        return Ok((LIT_KEEP, lit.copy()))
    var sym = arena.nodes[Int(atom)].sym
    var ar = Int(arena.nodes[Int(atom)].arity)

    # TPTP type predicates `$real(t)`, `$rat(r)`, `$int(r)` (`Poly.sml:542-544`).
    if sym >= SYM_FIRST_USER and ar == 1:
        var sname = arena.sym_names[Int(sym)]
        if sname == "$real":
            if arena.has_div(arena.arg(atom, 0)):
                return Ok((LIT_KEEP, lit.copy()))
            return Ok((LIT_FALSE if lit.negated else LIT_TRUE, lit.copy()))
        if sname == "$rat":
            var orig_a0 = arena.arg(atom, 0)
            var a0 = _simp_term_independent(arena, orig_a0, extra)
            if arena.is_rat(a0):
                return Ok((LIT_FALSE if lit.negated else LIT_TRUE, lit.copy()))
            if a0 != orig_a0:
                return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_unary(sym, a0))))
            return Ok((LIT_KEEP, lit.copy()))
        if sname == "$int":
            var orig_a0 = arena.arg(atom, 0)
            var a0 = _simp_term_independent(arena, orig_a0, extra)
            if arena.is_rat(a0):
                var holds = (arena.rat_value(a0).denominator() == Integer(1))
                if lit.negated:
                    holds = not holds
                return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))
            if a0 != orig_a0:
                return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_unary(sym, a0))))
            return Ok((LIT_KEEP, lit.copy()))

    # Concrete lgen elimination: lgen(0, X, Y) <=> X <= Y; lgen(1, X, Y) <=> ~(Y <= X).
    if sym == SYM_LGEN and ar == 3:
        var r_term = arena.arg(atom, 0)
        if arena.is_rat(r_term):
            var rv = arena.rat_value(r_term)
            var x = arena.arg(atom, 1)
            var y = arena.arg(atom, 2)
            if rv == Rational(0):
                return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, x, y))))
            elif rv == Rational(1):
                return Ok((LIT_KEEP, Literal(not lit.negated, arena.mk_binary(SYM_LE, y, x))))
        return Ok((LIT_KEEP, lit.copy()))

    if sym != SYM_LE and sym != SYM_EQ:
        # MetiTarski `Poly.sml:533-534, 557`: simplify polynomial arguments of other predicates
        # (e.g., `interval(...)`, unexpanded `lgen(...)`, or user predicates `p(2*x - x)`).
        if ar > 0:
            var new_args = List[TermId](capacity=ar)
            var changed = False
            for ai in range(ar):
                var old_a = arena.arg(atom, ai)
                var new_a = _simp_term_independent(arena, old_a, extra)
                if new_a != old_a:
                    changed = True
                new_args.append(new_a)
            if changed:
                return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_app(sym, new_args))))
        return Ok((LIT_KEEP, lit.copy()))

    # Fast MetiTarski `simp_rel_zero` pass (`exp(t) <= 0`, `ln(t) = 0`, `sqrt(t) >= 0`, `t*r <= 0`, ...).
    var z_simp = _simp_rel_zero(arena, lit, extra)
    if case .Some(zr) = z_simp:
        return Ok((zr[0], zr[1]))

    var lhs = arena.arg(atom, 0)
    var rhs = arena.arg(atom, 1)

    # MetiTarski `Poly.sml:555-557`: in faithful ground-only mode, non-ground comparisons
    # simplify `lhs` and `rhs` independently without rearranging `lhs - rhs <= 0`.
    if ground_only and not arena.is_ground(atom):
        var nl = _simp_term_independent(arena, lhs, extra)
        var nr = _simp_term_independent(arena, rhs, extra)
        if arena.is_rat(nl) and arena.is_rat(nr):
            var rl = arena.rat_value(nl)
            var rr = arena.rat_value(nr)
            var holds = (rl <= rr) if sym == SYM_LE else (rl == rr)
            if lit.negated:
                holds = not holds
            return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))
        # MetiTarski `Poly.sml:367`: flip `(-s) <= (-t)` -> `t <= s` and `(-s) = (-t)` -> `t = s`.
        if (arena.is_app(nl) and arena.nodes[Int(nl)].sym == SYM_NEG and Int(arena.nodes[Int(nl)].arity) == 1
                and arena.is_app(nr) and arena.nodes[Int(nr)].sym == SYM_NEG and Int(arena.nodes[Int(nr)].arity) == 1):
            var s_inner = arena.arg(nl, 0)
            var t_inner = arena.arg(nr, 0)
            nl = t_inner
            nr = s_inner
        var cand = Literal(lit.negated, arena.mk_binary(sym, nl, nr))
        var z_ng = _simp_rel_zero(arena, cand, extra)
        if case .Some(zng) = z_ng:
            return Ok((zng[0], zng[1]))
        return Ok((LIT_KEEP, cand))

    var zero = arena.mk_int(0)

    # If the literal is ALREADY in canonical single-quotient form `NUM / DEN <= 0` (no nested divisions),
    # do NOT re-emit `DEN = 0` as a guard (prevents SplitStack right-branch re-emission loops!).
    var already_single_quo = (
        arena.is_rat(rhs) and arena.rat_value(rhs).sign() == 0
        and arena.is_app(lhs) and arena.nodes[Int(lhs)].sym == SYM_DIV
        and Int(arena.nodes[Int(lhs)].arity) == 2
        and not arena.has_div(arena.arg(lhs, 0))
        and not arena.has_div(arena.arg(lhs, 1))
    )
    # Bare-SF comparisons with an atomic quotient denominator need the same loop guard.
    if not arena.has_div(lhs) and _is_bare_special(arena, lhs) and _is_flat_div(arena, rhs):
        var rhs_den = arena.arg(rhs, 1)
        already_single_quo = (
            arena.is_var(rhs_den)
            or (arena.is_app(rhs_den) and Int(arena.nodes[Int(rhs_den)].arity) == 0)
        )

    var diff_term = arena.mk_binary(SYM_SUB, lhs, rhs)
    # MetiTarski `Poly.sml:60-69`: quotients outrank unary special functions in Horner isolation,
    # unless one side is ALREADY an isolated bare special function (`sf <= P/Q` or `P/Q <= sf`).
    var lhs_bare_sf = _is_bare_special(arena, lhs)
    var rhs_bare_sf = _is_bare_special(arena, rhs)
    if (arena.has_div(lhs) or arena.has_div(rhs)) and not lhs_bare_sf and not rhs_bare_sf:
        var q_iso_first = _try_isolate_quotient(arena, sym, lit.negated, diff_term)
        if q_iso_first.is_err():
            return Err(q_iso_first.get[1]().value.copy())
        if case .Some(qres) = q_iso_first.get[0]().value:
            var skip_den: Optional[TermId] = (
                _surviving_lit_den(arena, qres[0]) if already_single_quo else None
            )
            _emit_guards_excluding_den(arena, qres[1], skip_den, extra)
            return Ok((LIT_KEEP, qres[0]))

    # Next try rational-preserving special-function isolation on `lhs` and `rhs` separately
    # so `sf <= P/Q` and `P/Q <= sf` keep `sf` isolated without multiplying by `Q`!
    var rf_l_opt = lower_rfrac(arena, lhs)
    var rf_r_opt = lower_rfrac(arena, rhs)
    if Bool(rf_l_opt) and Bool(rf_r_opt):
        var rf_l = rf_l_opt.take()
        var rf_r = rf_r_opt.take()
        var iso = _try_isolate_special(arena, sym, lit.negated, rf_l, rf_r)
        if iso.is_err():
            return Err(iso.get[1]().value.copy())
        if case .Some(iso_lit) = iso.get[0]().value:
            var merged_g = merge_guards(rf_l.guards, rf_r.guards)
            var skip_den: Optional[TermId] = (
                _surviving_lit_den(arena, iso_lit) if already_single_quo else None
            )
            _emit_guards_excluding_den(arena, merged_g, skip_den, extra)
            var z2 = _simp_rel_zero(arena, iso_lit, extra)
            if case .Some(zr2) = z2:
                return Ok((zr2[0], zr2[1]))
            return Ok((LIT_KEEP, iso_lit))

    # Fallback quotient-preserving isolation when `lhs` or `rhs` was a bare special function.
    if (arena.has_div(lhs) or arena.has_div(rhs)) and (lhs_bare_sf or rhs_bare_sf):
        var q_iso = _try_isolate_quotient(arena, sym, lit.negated, diff_term)
        if q_iso.is_err():
            return Err(q_iso.get[1]().value.copy())
        if case .Some(qres) = q_iso.get[0]().value:
            var skip_den: Optional[TermId] = (
                _surviving_lit_den(arena, qres[0]) if already_single_quo else None
            )
            _emit_guards_excluding_den(arena, qres[1], skip_den, extra)
            return Ok((LIT_KEEP, qres[0]))

    var rf_opt = lower_rfrac(arena, diff_term)
    if not rf_opt:
        return Ok((LIT_KEEP, lit.copy()))
    var rf = rf_opt.take()

    # Clear constant, strictly definite, or (under Scalar guard `den = 0`) semidefinite / SYM_EQ denominator!
    var cleared_poly: Optional[SPoly] = None
    if rf.den.is_const():
        var dv = rf.den.const_val()
        if dv.sign() == 0:
            return Ok((LIT_KEEP, lit.copy()))
        # Exact identity for any nonzero rational dv: num / dv == num * (1 / dv).
        cleared_poly = spoly_scale(rf.num, Rational(1) / dv)
    elif spoly_is_strictly_pos(arena, rf.den):
        cleared_poly = rf.num.copy()
    else:
        # Check negative-definite denominator: num / den <= 0  <=>  -num <= 0.
        var neg_den = spoly_neg(rf.den)
        if spoly_is_strictly_pos(arena, neg_den):
            cleared_poly = spoly_neg(rf.num)
        elif spoly_is_nonneg(arena, rf.den):
            cleared_poly = rf.num.copy()
        elif spoly_is_nonneg(arena, neg_den):
            cleared_poly = spoly_neg(rf.num)
        elif sym == SYM_EQ:
            # Scalar-safe equality denominator clearing: for ANY non-constant `den`,
            # `(num / den = 0) => (num = 0 | den = 0)` (and negated `~(num/den = 0) => ~(num = 0) | den = 0`),
            # turning rational-function guards `P(X)/Q(X) = 0` directly into pure-polynomial literals.
            cleared_poly = rf.num.copy()

    if case .Some(poly_raw) = cleared_poly:
        # Whenever a denominator was cleared/reduced (including `0 / d -> 0`, common-factor
        # cancellation, semidefinite clearing, or `SYM_EQ` clearing), ALWAYS emit all Scalar guards!
        for i in range(len(rf.guards)):
            extra.append(Literal(False, arena.mk_binary(SYM_EQ, rf.guards[i], zero)))
        var poly = strip_strictly_pos_factors(arena, poly_raw)
        if poly.is_const():
            var cv = poly.const_val()
            var holds: Bool
            if sym == SYM_LE:
                holds = (cv.sign() <= 0)
            else:
                holds = (cv.sign() == 0)
            if lit.negated:
                holds = not holds
            return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))

        # Exact sign-definite / semidefinite polynomial evaluation (`exp(1)^4 > 0`, `-X^4*exp(1) <= 0`, ...).
        if spoly_is_strictly_pos(arena, poly):
            # poly > 0 everywhere => `poly <= 0` and `poly = 0` are both FALSE.
            var holds = lit.negated
            return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))
        var neg_poly = spoly_neg(poly)
        if spoly_is_strictly_pos(arena, neg_poly):
            # poly < 0 everywhere => `poly <= 0` is TRUE, `poly = 0` is FALSE.
            var holds = (sym == SYM_LE)
            if lit.negated:
                holds = not holds
            return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))
        if sym == SYM_LE and spoly_is_nonneg(arena, neg_poly):
            # poly <= 0 everywhere => `poly <= 0` is TRUE!
            var holds = not lit.negated
            return Ok((LIT_TRUE if holds else LIT_FALSE, lit.copy()))

        if sym == SYM_EQ:
            var max_sf_eq = _max_special_atom(arena, poly)
            if max_sf_eq.is_err():
                return Err(max_sf_eq.get[1]().value.copy())
            if case .Some(sf) = max_sf_eq.get[0]().value:
                var lin = _extract_linear_in_atom(poly, sf)
                if case .Some(pair) = lin:
                    var c_poly = pair[0].copy()
                    var rest = pair[1].copy()
                    if c_poly.is_const():
                        var cv = c_poly.const_val()
                        if cv.sign() != 0:
                            var bound_poly = spoly_scale(spoly_neg(rest), Rational(1) / cv)
                            var bound_t = spoly_to_term(arena, bound_poly)
                            var cand = Literal(lit.negated, arena.mk_binary(SYM_EQ, sf, bound_t))
                            if rest.is_zero():
                                var zr = _simp_rel_zero(arena, cand, extra)
                                if case .Some(zres) = zr:
                                    return Ok((zres[0], zres[1]))
                            return Ok((LIT_KEEP, cand))
            # Isolate single-Skolem rational equalities `c * s + b = 0` as `s = -b/c`
            # so paramodulation immediately substitutes `a -> 2` in `(1 - t/a)^a` and `X -> 15839/128` in Nichols!
            if len(poly.terms) == 1 or len(poly.terms) == 2:
                var sk_atom: Optional[TermId] = None
                var sk_coeff = Rational(0)
                var const_c = Rational(0)
                var ok_lin_sk = True
                for ti in range(len(poly.terms)):
                    ref tm = poly.terms[ti]
                    if tm.mono.is_one():
                        const_c = const_c + tm.coeff
                    elif (len(tm.mono.factors) == 1 and tm.mono.factors[0].exp == 1
                            and arena.is_app(tm.mono.factors[0].atom)
                            and Int(arena.nodes[Int(tm.mono.factors[0].atom)].arity) == 0
                            and arena.nodes[Int(tm.mono.factors[0].atom)].sym != SYM_PI):
                        if not sk_atom:
                            sk_atom = tm.mono.factors[0].atom
                            sk_coeff = tm.coeff
                        else:
                            ok_lin_sk = False
                            break
                    else:
                        ok_lin_sk = False
                        break
                if ok_lin_sk and Bool(sk_atom) and sk_coeff.sign() != 0:
                    var rhs_r = arena.mk_rat((-const_c) / sk_coeff)
                    return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, sk_atom.value(), rhs_r))))
            var normed = _normalize_coeff_scale(poly)
            var nt = spoly_to_term(arena, normed)
            return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, nt, zero))))

        # SYM_LE: attempt special-function isolation for KBO-maximal special function!
        var max_sf = _max_special_atom(arena, poly)
        if max_sf.is_err():
            return Err(max_sf.get[1]().value.copy())
        if case .Some(sf) = max_sf.get[0]().value:
            var lin = _extract_linear_in_atom(poly, sf)
            if case .Some(pair) = lin:
                var c_poly = pair[0].copy()
                var rest = pair[1].copy()
                if c_poly.is_const():
                    var cv = c_poly.const_val()
                    if cv.sign() != 0:
                        var bound_poly = spoly_scale(spoly_neg(rest), Rational(1) / cv)
                        var bound_t = spoly_to_term(arena, bound_poly)
                        var cand = Literal(lit.negated, arena.mk_binary(SYM_LE, sf, bound_t)) if cv.sign() > 0 else Literal(lit.negated, arena.mk_binary(SYM_LE, bound_t, sf))
                        if rest.is_zero():
                            var zr = _simp_rel_zero(arena, cand, extra)
                            if case .Some(zres) = zr:
                                return Ok((zres[0], zres[1]))
                        return Ok((LIT_KEEP, cand))
                else:
                    # Non-constant factor: keep `sf * factor <= -rest` for product_split!
                    var fac_t = spoly_to_term(arena, c_poly)
                    var rhs_t = spoly_to_term(arena, spoly_neg(rest))
                    var prod_t = arena.mk_binary(SYM_MUL, sf, fac_t)
                    return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, prod_t, rhs_t))))
            else:
                # Degree >= 2 in `sf`: Horner extraction `sf * Q <= -R` for product_split!
                var horner = _extract_horner_in_atom(poly, sf)
                if case .Some(hpair) = horner:
                    var fac_t = spoly_to_term(arena, hpair[0])
                    var rhs_t = spoly_to_term(arena, spoly_neg(hpair[1]))
                    var prod_t = arena.mk_binary(SYM_MUL, sf, fac_t)
                    return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, prod_t, rhs_t))))

        # Pure algebraic or nonlinear special-function inequality: canonicalize `normed <= 0`.
        var normed = _normalize_coeff_scale(poly)
        var nt = spoly_to_term(arena, normed)
        return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, nt, zero))))

    # Non-constant denominator remains: flatten into single quotient `num / den <= 0` (or `= 0`).
    var num_t = spoly_to_term(arena, rf.num)
    var den_t = spoly_to_term(arena, rf.den)
    var skip_den: Optional[TermId] = Optional[TermId](den_t) if already_single_quo else None
    _emit_guards_excluding_den(arena, rf.guards, skip_den, extra)
    var quo_t = arena.mk_binary(SYM_DIV, num_t, den_t)
    return Ok((LIT_KEEP, Literal(lit.negated, arena.mk_binary(sym, quo_t, zero))))


def simplify_literal_arith_checked(
    mut arena: TermArena,
    lit: Literal,
    ground_only: Bool = False,
) raises -> Result[Tuple[UInt8, Literal, List[Literal]], KBOFailure]:
    """Iteratively simplify one literal to fixed point (`Poly.sml:562-572` `metis_poly_lit_repeat`)
    with polynomial canonicalization, guarded fraction flattening, `$real`/`$rat`/`$int` evaluation,
    and special-function isolation.

    Returns `(status, simplified_lit, extra_guard_lits)`.
    """
    var extra = List[Literal]()
    var cur = lit.copy()
    for _ in range(4):
        var step_result = _simplify_literal_arith_once(arena, cur, extra, ground_only)
        if step_result.is_err():
            return Err(step_result.get[1]().value.copy())
        ref step = step_result.get[0]().value
        if step[0] != LIT_KEEP:
            return Ok((step[0], step[1], extra^))
        if step[1] == cur:
            break
        cur = step[1]
    return Ok((LIT_KEEP, cur, extra^))


def simplify_literal_arith(
    mut arena: TermArena,
    lit: Literal,
    ground_only: Bool = False,
) raises -> Tuple[UInt8, Literal, List[Literal]]:
    """Temporary raising adapter; use `simplify_literal_arith_checked`."""
    var result = simplify_literal_arith_checked(arena, lit, ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


def is_arith_tautology(arena: TermArena, lits: List[Literal]) -> Bool:
    """Fast sign-based arithmetic tautology deletion (`Thm.sml:139-165` `isLinearTaut` + `isOrderTaut`).

    Detects:
      - `isLinearTaut`: `x <= y | y <= x` (and `x <= x`) for arbitrary terms `x, y`
      - `isOrderTaut`: `pos` (`0 <= t` or `~(t <= 0)`) and symmetric `neg` (`t <= 0` or `~(0 <= t)`)
        derived iteratively over `*`, `/` (MT-G5 safe since denominator sign is strictly nonzero), `-`, `^`,
        `exp`, `cosh`, `abs`, and even powers.
    """
    # 1. `Thm.isLinearTaut` (`Thm.sml:158-165`): `x <= y | y <= x` (or `x <= x`)!
    var pos_le_pairs = Dict[String, Bool]()
    for i in range(len(lits)):
        ref lit = lits[i]
        if not lit.negated and arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_LE:
            var a = arena.arg(lit.atom, 0)
            var b = arena.arg(lit.atom, 1)
            if a == b:
                return True
            var rev_key = String(Int(b), ":", Int(a))
            if rev_key in pos_le_pairs:
                return True
            pos_le_pairs[String(Int(a), ":", Int(b))] = True

    var zero_id: Optional[TermId] = None
    for i in range(len(arena.nodes)):
        if arena.nodes[i].kind == KIND_RAT and arena.rationals[Int(arena.nodes[i].data)].sign() == 0:
            zero_id = TermId(i)
            break
    if not zero_id:
        return False
    var zero = zero_id.value()

    # 2. `Thm.isOrderTaut` (`Thm.sml:139-156`): collect sign assumptions from `~L` of each literal.
    var pos_terms = Dict[TermId, Bool]()
    var neg_terms = Dict[TermId, Bool]()
    for i in range(len(lits)):
        ref lit = lits[i]
        if not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        var a = arena.arg(lit.atom, 0)
        var b = arena.arg(lit.atom, 1)
        if not lit.negated:
            if b == zero:
                # L is `a <= 0`, so ~L assumes `a > 0`.
                pos_terms[a] = True
            elif a == zero:
                # L is `0 <= b`, so ~L assumes `b < 0`.
                neg_terms[b] = True

    for i in range(len(lits)):
        ref lit = lits[i]
        if not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        var a = arena.arg(lit.atom, 0)
        var b = arena.arg(lit.atom, 1)
        # Positive `0 <= b` (`ge_ts`): tautology if `b >= 0` (excluding self-assumption `b < 0`).
        if not lit.negated and a == zero:
            if _is_known_nonneg(arena, b, pos_terms, neg_terms, skip_neg=b):
                return True
        # Negated `~(a <= 0)` (`gt_ts`, i.e. `a > 0`): tautology if `sign(a) > 0`.
        if lit.negated and b == zero:
            if _eval_known_sign(arena, a, pos_terms, neg_terms) > 0:
                return True
        # Positive `a <= 0` (`le_ts`): tautology if `sign(a) < 0` (excluding self-assumption `a > 0`).
        if not lit.negated and b == zero:
            if _eval_known_sign(arena, a, pos_terms, neg_terms, skip_pos=a) < 0:
                return True
        # Negated `~(0 <= b)` (`lt_ts`, i.e. `b < 0`): tautology if `sign(b) < 0`.
        if lit.negated and a == zero:
            if _eval_known_sign(arena, b, pos_terms, neg_terms) < 0:
                return True
    return False


def _eval_known_sign(
    arena: TermArena,
    root: TermId,
    pos_terms: Dict[TermId, Bool],
    neg_terms: Dict[TermId, Bool],
    skip_pos: TermId = TermId(0xFFFFFFFF),
    skip_neg: TermId = TermId(0xFFFFFFFF),
) -> Int:
    """Strictly iterative postorder sign inference (`Thm.sml:145-155`):
    returns `+1` (strictly positive), `-1` (strictly negative), or `0` (unknown).
    """
    var memo = Dict[TermId, Int]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var tid = item[0]
        var visited = item[1]
        if tid in memo:
            continue
        if tid != skip_pos and tid in pos_terms:
            memo[tid] = 1
            continue
        if tid != skip_neg and tid in neg_terms:
            memo[tid] = -1
            continue
        if arena.is_rat(tid):
            var s = arena.rat_value(tid).sign()
            memo[tid] = 1 if s > 0 else (-1 if s < 0 else 0)
            continue
        if not arena.is_app(tid):
            memo[tid] = 0
            continue
        ref nd = arena.nodes[Int(tid)]
        var sym = nd.sym
        var ar = Int(nd.arity)
        if sym == SYM_EXP or sym == SYM_COSH:
            memo[tid] = 0 if arena.has_div(tid) else 1
            continue
        if ar == 2 and sym >= SYM_FIRST_USER and arena.sym_names[Int(sym)] == "pow":
            var b0 = arena.arg(tid, 0)
            if arena.has_div(tid) or (arena.is_rat(b0) and arena.rat_value(b0).sign() <= 0):
                memo[tid] = 0
            else:
                memo[tid] = 1
            continue
        if sym == SYM_NEG and ar == 1:
            var a = arena.arg(tid, 0)
            if not visited:
                work.append((tid, True))
                work.append((a, False))
            else:
                memo[tid] = -memo.get(a).or_else(0)
            continue
        if (sym == SYM_MUL or sym == SYM_DIV) and ar == 2:
            var a = arena.arg(tid, 0)
            var b = arena.arg(tid, 1)
            if not visited:
                work.append((tid, True))
                work.append((b, False))
                work.append((a, False))
            else:
                var sa = memo.get(a).or_else(0)
                var sb = memo.get(b).or_else(0)
                # Note: for `SYM_DIV`, `sb != 0` guarantees `b > 0` or `b < 0` (so `b != 0`, MT-G5 safe!).
                memo[tid] = (sa * sb) if (sa != 0 and sb != 0) else 0
            continue
        if sym == SYM_POW and ar == 2:
            var a = arena.arg(tid, 0)
            var e = arena.arg(tid, 1)
            if arena.is_rat(e):
                var er = arena.rat_value(e)
                if er.denominator() == Integer(1):
                    var ei: Int
                    try:
                        ei = Int(er.numerator())
                    except:
                        ei = 0
                    if ei > 0:
                        if not visited:
                            work.append((tid, True))
                            work.append((a, False))
                        else:
                            var sa = memo.get(a).or_else(0)
                            if sa > 0:
                                memo[tid] = 1
                            elif sa < 0:
                                memo[tid] = 1 if (ei % 2 == 0) else -1
                            else:
                                memo[tid] = 0
                        continue
            memo[tid] = 0
            continue
        memo[tid] = 0
    return memo.get(root).or_else(0)


def _is_known_positive(
    arena: TermArena,
    root: TermId,
    pos_terms: Dict[TermId, Bool],
    neg_terms: Dict[TermId, Bool],
) -> Bool:
    return _eval_known_sign(arena, root, pos_terms, neg_terms) > 0


def _is_known_nonneg(
    arena: TermArena,
    tid: TermId,
    pos_terms: Dict[TermId, Bool],
    neg_terms: Dict[TermId, Bool],
    skip_neg: TermId = TermId(0xFFFFFFFF),
) -> Bool:
    if _eval_known_sign(arena, tid, pos_terms, neg_terms, skip_neg=skip_neg) > 0:
        return True
    if arena.is_rat(tid):
        return arena.rat_value(tid).sign() >= 0
    if not arena.is_app(tid) or arena.has_div(tid):
        return False
    var sym = arena.nodes[Int(tid)].sym
    if sym == SYM_ABS:
        return True
    if sym == SYM_POW and arena.nodes[Int(tid)].arity == 2:
        var e = arena.arg(tid, 1)
        if arena.is_rat(e):
            var er = arena.rat_value(e)
            if er.denominator() == Integer(1):
                try:
                    var ei = Int(er.numerator())
                    if ei > 0 and ei % 2 == 0:
                        return True
                except:
                    pass
    return False


def _spoly_canon_scale_key(mut arena: TermArena, p: SPoly) raises -> TermId:
    """Canonical scale-and-sign-invariant `TermId` key for nonzero `SPoly` (`p` and `c*p` map identically)."""
    if len(p.terms) == 0:
        return arena.mk_int(0)
    var lc = p.terms[len(p.terms) - 1].coeff
    if lc.sign() == 0:
        return arena.mk_int(0)
    return spoly_to_term(arena, spoly_scale(p, Rational(1) / lc))


def _drop_subsumed_zero_eqs(mut arena: TermArena, lits: List[Literal]) raises -> List[Literal]:
    """Sound clause simplification: `(P = 0 | Q <= 0 | C) <=> (Q <= 0 | C)` whenever `Q = c * P`
    for some nonzero rational `c` (`P = 0` implies `Q = 0`, which implies `Q <= 0`!).
    Eliminates redundant MT-G5 denominator guards `u = 0` in `product_split` branches that
    already carry `u <= 0` or `0 <= u`.
    """
    if len(lits) < 2:
        return lits.copy()
    var has_pos_eq = False
    var has_pos_le = False
    for i in range(len(lits)):
        ref lit = lits[i]
        if not lit.negated and arena.is_app(lit.atom):
            var s = arena.nodes[Int(lit.atom)].sym
            if s == SYM_EQ:
                has_pos_eq = True
            elif s == SYM_LE:
                has_pos_le = True
    if not has_pos_eq or not has_pos_le:
        return lits.copy()

    var le_keys = Dict[TermId, Bool]()
    var direct_le_pairs = Dict[Tuple[TermId, TermId], Bool]()
    for i in range(len(lits)):
        ref lit = lits[i]
        if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        direct_le_pairs[(arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))] = True
        if Int(arena.nodes[Int(lit.atom)].size) > 120:
            continue
        var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
        var rf_opt = lower_rfrac(arena, diff, max_terms=64)
        if not rf_opt:
            continue
        var rf = rf_opt.take()
        if len(rf.guards) == 0 and rf.den.is_const() and rf.den.const_val().sign() != 0 and not rf.num.is_zero():
            le_keys[_spoly_canon_scale_key(arena, rf.num)] = True
    if len(le_keys) == 0 and len(direct_le_pairs) == 0:
        return lits.copy()

    var out = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        ref lit = lits[i]
        var drop = False
        if not lit.negated and arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_EQ:
            var eq_lhs = arena.arg(lit.atom, 0)
            var eq_rhs = arena.arg(lit.atom, 1)
            # `a = b` is redundant with either `a <= b` or `b <= a`, even if `a` contains division.
            drop = (eq_lhs, eq_rhs) in direct_le_pairs or (eq_rhs, eq_lhs) in direct_le_pairs
            if not drop and Int(arena.nodes[Int(lit.atom)].size) <= 120:
                var diff = arena.mk_binary(SYM_SUB, eq_lhs, eq_rhs)
                var rf_opt = lower_rfrac(arena, diff, max_terms=64)
                if rf_opt:
                    var rf = rf_opt.take()
                    if len(rf.guards) == 0 and rf.den.is_const() and rf.den.const_val().sign() != 0 and not rf.num.is_zero():
                        var ek = _spoly_canon_scale_key(arena, rf.num)
                        if ek in le_keys:
                            drop = True
        if not drop:
            out.append(lit)
    return out^


def simplify_clause_arith_checked(
    mut arena: TermArena,
    lits: List[Literal],
    ground_only: Bool = False,
) raises -> Result[Optional[List[Literal]], KBOFailure]:
    """Apply `simplify_literal_arith` to every literal in `lits`.

    Returns `None` if the clause is simplified to a tautology; otherwise returns the cleaned,
    sorted, deduplicated literal list (empty list = contradiction `$false`!).
    """
    var out = List[Literal](capacity=len(lits))
    var pending_guards = List[Literal]()
    for i in range(len(lits)):
        var res_result = simplify_literal_arith_checked(arena, lits[i], ground_only)
        if res_result.is_err():
            return Err(res_result.get[1]().value.copy())
        ref res = res_result.get[0]().value
        var status = res[0]
        if status == LIT_TRUE:
            return Ok(Optional[List[Literal]]())
        elif status == LIT_KEEP:
            out.append(res[1])
        for j in range(len(res[2])):
            pending_guards.append(res[2][j])
    # Iteratively simplify all emitted Scalar/domain guards AND any secondary guards they emit,
    # keeping work strictly bounded (never dropping secondary guards if cap is reached).
    var seen_guards = List[Literal]()
    var g_head = 0
    var g_steps = 0
    while g_head < len(pending_guards):
        var glit = pending_guards[g_head]
        g_head += 1
        var already_seen = False
        for si in range(len(seen_guards)):
            if seen_guards[si] == glit:
                already_seen = True
                break
        if already_seen:
            continue
        seen_guards.append(glit)
        if g_steps >= 64:
            out.append(glit)
            continue
        g_steps += 1
        var gres_result = simplify_literal_arith_checked(arena, glit, ground_only)
        if gres_result.is_err():
            return Err(gres_result.get[1]().value.copy())
        ref gres = gres_result.get[0]().value
        if gres[0] == LIT_TRUE:
            return Ok(Optional[List[Literal]]())
        elif gres[0] == LIT_KEEP:
            out.append(gres[1])
        for k in range(len(gres[2])):
            pending_guards.append(gres[2][k])
    var cleaned = simplify_clause_eq_rules(arena, out^)
    if cleaned[1]:
        return Ok(Optional[List[Literal]]())
    if is_arith_tautology(arena, cleaned[0]):
        return Ok(Optional[List[Literal]]())
    var pruned = _drop_subsumed_zero_eqs(arena, cleaned[0])
    return Ok(Optional[List[Literal]](pruned^))


def simplify_clause_arith(
    mut arena: TermArena,
    lits: List[Literal],
    ground_only: Bool = False,
) raises -> Optional[List[Literal]]:
    """Temporary raising adapter; use `simplify_clause_arith_checked`."""
    var result = simplify_clause_arith_checked(arena, lits, ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


def _is_elem_prod(arena: TermArena, tid: TermId) -> Bool:
    """MetiTarski `Active.sml:20-27` `is_elem_prod`: `f(t) * u` where `f(t)` is a special function
    (excluding `abs`, per `Poly.is_special_function`) and `u` is non-constant."""
    if not arena.is_app(tid) or arena.nodes[Int(tid)].sym != SYM_MUL or arena.nodes[Int(tid)].arity != 2:
        return False
    var f = arena.arg(tid, 0)
    var u = arena.arg(tid, 1)
    return (
        arena.is_app(f)
        and arena.nodes[Int(f)].sym != SYM_ABS
        and is_special_sym(arena.nodes[Int(f)].sym, Int(arena.nodes[Int(f)].arity))
        and not arena.is_rat(u)
    )


def _lit_index_in(idx: Int, allowed: List[Int]) -> Bool:
    for i in range(len(allowed)):
        if allowed[i] == idx:
            return True
    return False


def product_split_clause_checked(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    ground_only: Bool = True,
) raises -> Result[List[List[Literal]], KBOFailure]:
    """MetiTarski product-splitting rule (`Active.sml:51-108` `quotient_split_clause`):
    inspects `largestLiterals` (when `only_maximal=True`); if a literal has `(f(t) * u) <= v`
    or `v <= (f(t) * u)`, returns 3 sign-case clauses:
      1. `f(t) <= v / u | u <= 0 | C`
      2. `v / u <= f(t) | 0 <= u | C`
      3. `0 <= v | ~(u <= 0) | ~(0 <= u) | C`   (i.e. `u = 0 => 0 <= v`)
    """
    var out = List[List[Literal]]()
    var max_idxs = List[Int]()
    if only_maximal:
        var selection = select_maximal_literals_checked(arena, lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        max_idxs = selection.get[0]().value.copy()
    var target_idx = -1
    var best_atom: TermId = 0
    var best_f_guards = List[TermId]()
    for i in range(len(lits)):
        if only_maximal and not _lit_index_in(i, max_idxs):
            continue
        var atom = lits[i].atom
        if not arena.is_app(atom) or arena.nodes[Int(atom)].sym != SYM_LE:
            continue
        var lhs = arena.arg(atom, 0)
        var rhs = arena.arg(atom, 1)
        var has_prod = False
        var prod_f: TermId = 0
        if _is_elem_prod(arena, lhs):
            has_prod = True
            prod_f = arena.arg(lhs, 0)
        elif _is_elem_prod(arena, rhs):
            has_prod = True
            prod_f = arena.arg(rhs, 0)
        if has_prod:
            # Scalar soundness (MT-G5): Branch 3 (`u = 0`) drops `f` for BOTH polarities.
            # If `has_div(f)`, extract exact Scalar denominator guards via `lower_rfrac`; skip if unlowerable (`1/0`, `0^0`).
            var f_guards = List[TermId]()
            if arena.has_div(prod_f):
                var rf_f = lower_rfrac(arena, prod_f)
                if not rf_f:
                    continue
                f_guards = rf_f.value().guards.copy()
            var should_replace = target_idx < 0
            if not should_replace:
                var comparison = kbo_compare_checked(arena, atom, best_atom)
                if comparison.is_err():
                    return Err(comparison.get[1]().value.copy())
                should_replace = comparison.get[0]().value == KBO_GREATER
            if should_replace:
                target_idx = i
                best_atom = atom
                best_f_guards = f_guards^
    if target_idx < 0:
        return Ok(out^)

    var pol = lits[target_idx].negated
    var atom = lits[target_idx].atom
    var raw_lhs = arena.arg(atom, 0)
    var raw_rhs = arena.arg(atom, 1)
    var f: TermId
    var u: TermId
    var v: TermId
    if _is_elem_prod(arena, raw_lhs):
        f = arena.arg(raw_lhs, 0)
        u = arena.arg(raw_lhs, 1)
        v = raw_rhs
    else:
        # `v <= f(t) * u` <=> `f(t) * (-u) <= -v` (`Active.sml:54-55` `orient_split`)
        f = arena.arg(raw_rhs, 0)
        u = arena.mk_unary(SYM_NEG, arena.arg(raw_rhs, 1))
        v = arena.mk_unary(SYM_NEG, raw_lhs)
    var zero = arena.mk_int(0)
    var quo = arena.mk_binary(SYM_DIV, v, u)

    var rest = List[Literal](capacity=len(lits) - 1)
    for i in range(len(lits)):
        if i != target_idx:
            rest.append(lits[i].copy())

    # Branch 1: u > 0  ->  f <= v/u (with same polarity `pol`) | u <= 0 | rest
    var b1 = rest.copy()
    b1.append(Literal(pol, arena.mk_binary(SYM_LE, f, quo)))
    b1.append(Literal(False, arena.mk_binary(SYM_LE, u, zero)))
    out.append(b1^)

    # Branch 2: u < 0  ->  v/u <= f (with same polarity `pol`) | 0 <= u | rest
    var b2 = rest.copy()
    b2.append(Literal(pol, arena.mk_binary(SYM_LE, quo, f)))
    b2.append(Literal(False, arena.mk_binary(SYM_LE, zero, u)))
    out.append(b2^)

    # Branch 3: u = 0  ->  0 <= v (with polarity `pol`) | ~(u <= 0) | ~(0 <= u) | f_guards=0 | rest
    var b3 = rest.copy()
    b3.append(Literal(pol, arena.mk_binary(SYM_LE, zero, v)))
    b3.append(Literal(True, arena.mk_binary(SYM_LE, u, zero)))
    b3.append(Literal(True, arena.mk_binary(SYM_LE, zero, u)))
    for gi in range(len(best_f_guards)):
        b3.append(Literal(False, arena.mk_binary(SYM_EQ, best_f_guards[gi], zero)))
    out.append(b3^)

    return Ok(out^)


def product_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    ground_only: Bool = True,
) raises -> List[List[Literal]]:
    """Temporary raising adapter; use `product_split_clause_checked`."""
    var result = product_split_clause_checked(arena, lits, only_maximal, ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


def _is_bare_special(arena: TermArena, tid: TermId) -> Bool:
    return (
        arena.is_app(tid)
        and is_special_sym(arena.nodes[Int(tid)].sym, Int(arena.nodes[Int(tid)].arity))
    )


def quotient_zero_split_clause_checked(mut arena: TermArena, lits: List[Literal]) raises -> Result[List[List[Literal]], KBOFailure]:
    """Sound sign-splitting of a ground quotient inequality `A / B <= C` or `A <= B / C`
    (with polarity `pol`), equivalent to resolving with `general.ax`
    `leq_{left,right}_{mul_divide,divide_mul}_{pos,neg}`:
      - `A / B <= C | Rest` -> `(A <= C*B) | (B <= 0) | Rest`, `(C*B <= A) | (0 <= B) | Rest`
      - `A <= B / C | Rest` -> `(A*C <= B) | (C <= 0) | Rest`, `(B <= A*C) | (0 <= C) | Rest`
    Guards against ping-pong with `product_split` by skipping `sf <= B/C` and `A/B <= sf`
    where the opposite side is already an isolated bare special function `f(t)`.
    Scalar-safe (`MT-G5`): when `den = 0`, both `den <= 0` and `0 <= den` hold tautologically!
    """
    var out = List[List[Literal]]()
    var target_idx = -1
    var split_left_side = True  # True: `lhs = A/B`, False: `rhs = B/C`
    var best_atom: TermId = 0
    for i in range(len(lits)):
        var atom = lits[i].atom
        if not arena.is_app(atom) or arena.nodes[Int(atom)].sym != SYM_LE:
            continue
        if not arena.is_ground(atom):
            continue
        var lhs = arena.arg(atom, 0)
        var rhs = arena.arg(atom, 1)
        # Always split pure-polynomial quotients `num/den <= 0`, but cap huge special-function
        # quotients (e.g. degree-10 `ellipse-check-1` `arctan(f3/f4)`) to avoid clause blowup!
        if arena.has_special(atom) and Int(arena.nodes[Int(atom)].size) > 120:
            continue
        var lhs_div = (
            arena.is_app(lhs)
            and arena.nodes[Int(lhs)].sym == SYM_DIV
            and Int(arena.nodes[Int(lhs)].arity) == 2
            and not _is_bare_special(arena, rhs)
        )
        var rhs_div = (
            arena.is_app(rhs)
            and arena.nodes[Int(rhs)].sym == SYM_DIV
            and Int(arena.nodes[Int(rhs)].arity) == 2
            and not _is_bare_special(arena, lhs)
        )
        if not lhs_div and not rhs_div:
            continue
        var choose_left = lhs_div
        if lhs_div and rhs_div:
            # Prefer clearing a pure-polynomial denominator first (e.g. `ln(X)/(X-1) <= .../(X+cbrt(X))`).
            var lden_alg = not arena.has_special(arena.arg(lhs, 1))
            var rden_alg = not arena.has_special(arena.arg(rhs, 1))
            if rden_alg and not lden_alg:
                choose_left = False
        var should_replace = target_idx < 0
        if not should_replace:
            var comparison = kbo_compare_checked(arena, atom, best_atom)
            if comparison.is_err():
                return Err(comparison.get[1]().value.copy())
            should_replace = comparison.get[0]().value == KBO_GREATER
        if should_replace:
            target_idx = i
            split_left_side = choose_left
            best_atom = atom
    if target_idx < 0:
        return Ok(out^)

    var pol = lits[target_idx].negated
    var lhs = arena.arg(lits[target_idx].atom, 0)
    var rhs = arena.arg(lits[target_idx].atom, 1)
    var zero = arena.mk_int(0)
    var rest = List[Literal](capacity=len(lits) - 1)
    for i in range(len(lits)):
        if i != target_idx:
            rest.append(lits[i])

    if split_left_side:
        var num = arena.arg(lhs, 0)
        var den = arena.arg(lhs, 1)
        var rhs_mul = zero if (arena.is_rat(rhs) and arena.rat_value(rhs).sign() == 0) else arena.mk_binary(SYM_MUL, rhs, den)
        # Branch 1 (den > 0): (pol ? ~(num <= rhs*den) : num <= rhs*den) | den <= 0 | rest
        var b1 = rest.copy()
        b1.append(Literal(pol, arena.mk_binary(SYM_LE, num, rhs_mul)))
        b1.append(Literal(False, arena.mk_binary(SYM_LE, den, zero)))
        out.append(b1^)
        # Branch 2 (den < 0): (pol ? ~(rhs*den <= num) : rhs*den <= num) | 0 <= den | rest
        var b2 = rest.copy()
        b2.append(Literal(pol, arena.mk_binary(SYM_LE, rhs_mul, num)))
        b2.append(Literal(False, arena.mk_binary(SYM_LE, zero, den)))
        out.append(b2^)
    else:
        var num = arena.arg(rhs, 0)
        var den = arena.arg(rhs, 1)
        var lhs_mul = zero if (arena.is_rat(lhs) and arena.rat_value(lhs).sign() == 0) else arena.mk_binary(SYM_MUL, lhs, den)
        # Branch 1 (den > 0): (pol ? ~(lhs*den <= num) : lhs*den <= num) | den <= 0 | rest
        var b1 = rest.copy()
        b1.append(Literal(pol, arena.mk_binary(SYM_LE, lhs_mul, num)))
        b1.append(Literal(False, arena.mk_binary(SYM_LE, den, zero)))
        out.append(b1^)
        # Branch 2 (den < 0): (pol ? ~(num <= lhs*den) : num <= lhs*den) | 0 <= den | rest
        var b2 = rest.copy()
        b2.append(Literal(pol, arena.mk_binary(SYM_LE, num, lhs_mul)))
        b2.append(Literal(False, arena.mk_binary(SYM_LE, zero, den)))
        out.append(b2^)

    return Ok(out^)


def quotient_zero_split_clause(mut arena: TermArena, lits: List[Literal]) raises -> List[List[Literal]]:
    """Temporary raising adapter; use `quotient_zero_split_clause_checked`."""
    var result = quotient_zero_split_clause_checked(arena, lits)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


def _has_piecewise_sym(arena: TermArena, tid: TermId) -> Bool:
    var seen = Dict[TermId, Bool]()
    var stack: List[TermId] = [tid]
    while len(stack) > 0:
        var cur = stack.pop()
        if cur in seen:
            continue
        seen[cur] = True
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            if node.sym == SYM_ABS or node.sym == SYM_MIN or node.sym == SYM_MAX:
                return True
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                var ch = arena.arg_pool[start + i]
                if ch not in seen:
                    stack.append(ch)
    return False


def equals_split_clause_checked(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    require_skolem: Bool = True,
    skip_piecewise: Bool = True,
    ground_only: Bool = True,
) raises -> Result[List[List[Literal]], KBOFailure]:
    """MetiTarski `Active.sml:117-143` `equals_split_clause`: split a maximal ground positive
    non-algebraic equality `t = u | C` (containing a Skolem constant when `require_skolem=True`)
    into `t <= u | C` and `u <= t | C`.
    """
    var out = List[List[Literal]]()
    var max_idxs = List[Int]()
    if only_maximal:
        var selection = select_maximal_literals_checked(arena, lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        max_idxs = selection.get[0]().value.copy()
    var target_idx = -1
    var best_atom: TermId = 0
    for i in range(len(lits)):
        if only_maximal and not _lit_index_in(i, max_idxs):
            continue
        ref lit = lits[i]
        if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
            continue
        if not arena.is_ground(lit.atom):
            continue
        if require_skolem and not arena.has_skolem_const(lit.atom):
            continue
        if not arena.has_special(lit.atom) and not arena.has_div(lit.atom):
            continue
        # Don't split definitional `abs(...) = ...` or `min/max(...) = ...` before paramodulation
        # unless `skip_piecewise=False` (faithful Original `Active.sml` mode).
        if skip_piecewise and _has_piecewise_sym(arena, lit.atom):
            continue
        var should_replace = target_idx < 0
        if not should_replace:
            var comparison = kbo_compare_checked(arena, lit.atom, best_atom)
            if comparison.is_err():
                return Err(comparison.get[1]().value.copy())
            should_replace = comparison.get[0]().value == KBO_GREATER
        if should_replace:
            target_idx = i
            best_atom = lit.atom
    if target_idx < 0:
        return Ok(out^)

    var atom = lits[target_idx].atom
    var t = arena.arg(atom, 0)
    var u = arena.arg(atom, 1)
    var rest = List[Literal](capacity=len(lits) - 1)
    for i in range(len(lits)):
        if i != target_idx:
            rest.append(lits[i])

    var b1 = rest.copy()
    b1.append(Literal(False, arena.mk_binary(SYM_LE, t, u)))
    out.append(b1^)

    var b2 = rest.copy()
    b2.append(Literal(False, arena.mk_binary(SYM_LE, u, t)))
    out.append(b2^)
    return Ok(out^)


def equals_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    require_skolem: Bool = True,
    skip_piecewise: Bool = True,
    ground_only: Bool = True,
) raises -> List[List[Literal]]:
    """Temporary raising adapter; use `equals_split_clause_checked`."""
    var result = equals_split_clause_checked(
        arena, lits, only_maximal, require_skolem, skip_piecewise, ground_only
    )
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


def _collect_mul_factors(mut arena: TermArena, root: TermId) raises -> List[TermId]:
    """Iteratively flatten `a * b`, `-a`, and `a^k` (small integer `k >= 2`) into multiplicative factors."""
    comptime MAX_MUL_FACTORS: Int = 64
    var out = List[TermId]()
    var stack: List[TermId] = [root]
    while len(stack) > 0:
        if len(out) + len(stack) > MAX_MUL_FACTORS:
            return List[TermId]()
        var cur = stack.pop()
        if arena.is_app(cur):
            var sym = arena.nodes[Int(cur)].sym
            var ar = Int(arena.nodes[Int(cur)].arity)
            if sym == SYM_MUL and ar == 2:
                stack.append(arena.arg(cur, 1))
                stack.append(arena.arg(cur, 0))
                continue
            if sym == SYM_NEG and ar == 1:
                out.append(arena.mk_int(-1))
                stack.append(arena.arg(cur, 0))
                continue
            if sym == SYM_POW and ar == 2:
                var base = arena.arg(cur, 0)
                var exp_t = arena.arg(cur, 1)
                if arena.is_rat(exp_t):
                    var er = arena.rat_value(exp_t)
                    if er.denominator() == Integer(1):
                        try:
                            var ei = Int(er.numerator())
                            if ei >= 2 and ei <= 8:
                                if len(out) + len(stack) + ei > MAX_MUL_FACTORS:
                                    return List[TermId]()
                                for _ in range(ei):
                                    stack.append(base)
                                continue
                        except:
                            pass
        out.append(cur)
    return out^


def _list_prod(mut arena: TermArena, factors: List[TermId]) raises -> TermId:
    if len(factors) == 0:
        return arena.mk_int(1)
    var acc = factors[0]
    for i in range(1, len(factors)):
        acc = arena.mk_binary(SYM_MUL, acc, factors[i])
    return acc


def _find_non_alg_square(mut arena: TermArena, t: TermId) raises -> Optional[Tuple[TermId, TermId]]:
    """If `t = x^2 * y` where `x` is non-algebraic, return `(x, y)`."""
    var facs = _collect_mul_factors(arena, t)
    for i in range(len(facs)):
        var x = facs[i]
        if not arena.has_special(x) and not arena.has_div(x):
            continue
        for j in range(i + 1, len(facs)):
            if facs[j] == x:
                var rem = List[TermId](capacity=len(facs) - 2)
                for k in range(len(facs)):
                    if k != i and k != j:
                        rem.append(facs[k])
                return (x, _list_prod(arena, rem))
    return None


def square_split_clause_checked(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    ground_only: Bool = True,
) raises -> Result[List[List[Literal]], KBOFailure]:
    """MetiTarski `Active.sml:145-241` `square_split_clause`:
      - inspects `largestLiterals` (when `only_maximal=True`)
      - `t^2 * u <= 0 | C` -> `t = 0 | u <= 0 | C`  (and symmetric `0 <= t^2 * u`, and negated splits)
      - `t * u = 0 | C`    -> `t = 0 | u = 0 | C`   (and `t^2 = 0 | C` -> `t = 0 | C`)
      - `~(t * u = 0) | C` -> `~(t = 0) | C` and `~(u = 0) | C`
    """
    var out = List[List[Literal]]()
    var max_idxs = List[Int]()
    if only_maximal:
        var selection = select_maximal_literals_checked(arena, lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        max_idxs = selection.get[0]().value.copy()
    var zero = arena.mk_int(0)
    # MetiTarski `Active.sml:238`: pick the KBO-maximal splittable literal (`find_max`), not the first match.
    var target_idx = -1
    var best_atom: TermId = 0
    var best_kind: UInt8 = 0  # 1 = EQ square, 2 = EQ mul, 3 = LE square
    var best_x: TermId = 0
    var best_y: TermId = 0
    var best_t_zero = False

    for idx in range(len(lits)):
        if only_maximal and not _lit_index_in(idx, max_idxs):
            continue
        ref lit = lits[idx]
        if not arena.is_app(lit.atom):
            continue
        var rel = arena.nodes[Int(lit.atom)].sym
        if rel != SYM_LE and rel != SYM_EQ:
            continue
        var t = arena.arg(lit.atom, 0)
        var u = arena.arg(lit.atom, 1)
        var t_zero = arena.is_rat(t) and arena.rat_value(t).sign() == 0
        var u_zero = arena.is_rat(u) and arena.rat_value(u).sign() == 0
        if not t_zero and not u_zero:
            continue
        if t_zero and u_zero:
            continue
        var expr = u if t_zero else t
        if not arena.has_special(expr) and not arena.has_div(expr):
            continue
        # Scalar safety: never split apart a negated literal containing unlowered divisions (`1/0`, `0^0`).
        if lit.negated and arena.has_div(expr):
            continue

        var cand_kind: UInt8 = 0
        var cand_x: TermId = 0
        var cand_y: TermId = 0
        if rel == SYM_EQ:
            var sq = _find_non_alg_square(arena, expr)
            if case .Some(pair) = sq:
                cand_kind = 1
                cand_x = pair[0]
                cand_y = pair[1]
            elif arena.is_app(expr) and arena.nodes[Int(expr)].sym == SYM_MUL and Int(arena.nodes[Int(expr)].arity) == 2:
                cand_kind = 2
                cand_x = arena.arg(expr, 0)
                cand_y = arena.arg(expr, 1)
        else:
            var sq = _find_non_alg_square(arena, expr)
            if case .Some(pair) = sq:
                cand_kind = 3
                cand_x = pair[0]
                cand_y = pair[1]

        if cand_kind != 0:
            var should_replace = target_idx < 0
            if not should_replace:
                var comparison = kbo_compare_checked(arena, lit.atom, best_atom)
                if comparison.is_err():
                    return Err(comparison.get[1]().value.copy())
                should_replace = comparison.get[0]().value == KBO_GREATER
            if should_replace:
                target_idx = idx
                best_atom = lit.atom
                best_kind = cand_kind
                best_x = cand_x
                best_y = cand_y
                best_t_zero = t_zero

    if target_idx < 0:
        return Ok(out^)

    var target_neg = lits[target_idx].negated
    var rest = List[Literal](capacity=len(lits) - 1)
    for k in range(len(lits)):
        if k != target_idx:
            rest.append(lits[k])

    if best_kind == 1:
        var y_one = arena.is_rat(best_y) and arena.rat_value(best_y) == Rational(1)
        if not target_neg:
            var b = rest.copy()
            b.append(Literal(False, arena.mk_binary(SYM_EQ, best_x, zero)))
            if not y_one:
                b.append(Literal(False, arena.mk_binary(SYM_EQ, best_y, zero)))
            out.append(b^)
        else:
            var b1 = rest.copy()
            b1.append(Literal(True, arena.mk_binary(SYM_EQ, best_x, zero)))
            out.append(b1^)
            if not y_one:
                var b2 = rest.copy()
                b2.append(Literal(True, arena.mk_binary(SYM_EQ, best_y, zero)))
                out.append(b2^)
    elif best_kind == 2:
        if not target_neg:
            var b = rest.copy()
            b.append(Literal(False, arena.mk_binary(SYM_EQ, best_x, zero)))
            if best_y != best_x:
                b.append(Literal(False, arena.mk_binary(SYM_EQ, best_y, zero)))
            out.append(b^)
        else:
            var b1 = rest.copy()
            b1.append(Literal(True, arena.mk_binary(SYM_EQ, best_x, zero)))
            out.append(b1^)
            if best_y != best_x:
                var b2 = rest.copy()
                b2.append(Literal(True, arena.mk_binary(SYM_EQ, best_y, zero)))
                out.append(b2^)
    else:
        var y_le = arena.mk_binary(SYM_LE, zero, best_y) if best_t_zero else arena.mk_binary(SYM_LE, best_y, zero)
        if not target_neg:
            var b = rest.copy()
            b.append(Literal(False, arena.mk_binary(SYM_EQ, best_x, zero)))
            b.append(Literal(False, y_le))
            out.append(b^)
        else:
            var b1 = rest.copy()
            b1.append(Literal(True, arena.mk_binary(SYM_EQ, best_x, zero)))
            out.append(b1^)
            var b2 = rest.copy()
            b2.append(Literal(True, y_le))
            out.append(b2^)
    return Ok(out^)


def square_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    ground_only: Bool = True,
) raises -> List[List[Literal]]:
    """Temporary raising adapter; use `square_split_clause_checked`."""
    var result = square_split_clause_checked(arena, lits, only_maximal, ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()
