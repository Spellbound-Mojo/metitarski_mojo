"""Canonical sparse multivariate polynomial (`SPoly`) and guarded rational-function (`RFrac`) algebra.

Implements exact `apn_mojo.Rational` sparse polynomials, MetiTarski 2.4 Horner reification
(`spoly_to_term`), Scalar-safe guarded fraction lowering (`lower_rfrac`), sign-definiteness
checks, special-function constant folding, root-power reduction, and exact GCD cancellation.
All operations are strictly iterative (zero recursion).
"""

from std.collections import Dict
from fp.data import Result, Ok, Err
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    is_special_sym,
)
from .kbo import kbo_compare_checked, kbo_error_message, KBO_GREATER, KBO_LESS, KBOFailure


@fieldwise_init
struct MonoFactor(Copyable, Movable, Equatable):
    """One `(atom, positive_exponent)` factor in a canonical monomial."""

    var atom: TermId
    var exp: Int

    def __eq__(self, other: Self) -> Bool:
        return self.atom == other.atom and self.exp == other.exp


struct Monomial(Copyable, Movable, Equatable):
    """Canonical monomial: factors sorted strictly increasing by `TermId`."""

    var factors: List[MonoFactor]

    def __init__(out self):
        self.factors = List[MonoFactor]()

    def __init__(out self, var factors: List[MonoFactor]):
        self.factors = factors^

    def __init__(out self, *, copy: Self):
        self.factors = copy.factors.copy()

    def is_one(self) -> Bool:
        return len(self.factors) == 0

    def __eq__(self, other: Self) -> Bool:
        if len(self.factors) != len(other.factors):
            return False
        for i in range(len(self.factors)):
            if self.factors[i] != other.factors[i]:
                return False
        return True

    def key(self) -> String:
        if len(self.factors) == 0:
            return ""
        var out = String("")
        for i in range(len(self.factors)):
            if i > 0:
                out += "*"
            out += String(self.factors[i].atom, "^", self.factors[i].exp)
        return out^

    def mul(self, other: Self) -> Optional[Self]:
        comptime MAX_MONO_EXP: Int = 65536
        var out = List[MonoFactor](capacity=len(self.factors) + len(other.factors))
        var i = 0
        var j = 0
        while i < len(self.factors) and j < len(other.factors):
            if self.factors[i].atom < other.factors[j].atom:
                if self.factors[i].exp <= 0 or self.factors[i].exp > MAX_MONO_EXP:
                    return None
                out.append(self.factors[i].copy())
                i += 1
            elif other.factors[j].atom < self.factors[i].atom:
                if other.factors[j].exp <= 0 or other.factors[j].exp > MAX_MONO_EXP:
                    return None
                out.append(other.factors[j].copy())
                j += 1
            else:
                var e1 = self.factors[i].exp
                var e2 = other.factors[j].exp
                if e1 <= 0 or e2 <= 0 or e1 > MAX_MONO_EXP - e2:
                    return None
                out.append(MonoFactor(self.factors[i].atom, e1 + e2))
                i += 1
                j += 1
        while i < len(self.factors):
            if self.factors[i].exp <= 0 or self.factors[i].exp > MAX_MONO_EXP:
                return None
            out.append(self.factors[i].copy())
            i += 1
        while j < len(other.factors):
            if other.factors[j].exp <= 0 or other.factors[j].exp > MAX_MONO_EXP:
                return None
            out.append(other.factors[j].copy())
            j += 1
        return Monomial(out^)

    def degree_of(self, atom: TermId) -> Int:
        for i in range(len(self.factors)):
            if self.factors[i].atom == atom:
                return self.factors[i].exp
        return 0

    def remove_atom(self, atom: TermId) -> Self:
        var out = List[MonoFactor](capacity=len(self.factors))
        for i in range(len(self.factors)):
            if self.factors[i].atom != atom:
                out.append(self.factors[i].copy())
        return Monomial(out^)


@fieldwise_init
struct SPolyTerm(Copyable, Movable):
    var mono: Monomial
    var coeff: Rational


struct SPoly(Copyable, Movable):
    """Exact sparse multivariate polynomial over `apn_mojo.Rational`."""

    var terms: List[SPolyTerm]
    """Canonical terms sorted by `mono.key()`, all coefficients nonzero."""

    def __init__(out self):
        self.terms = List[SPolyTerm]()

    def __init__(out self, var terms: List[SPolyTerm]):
        self.terms = terms^

    def __init__(out self, *, copy: Self):
        self.terms = copy.terms.copy()

    @staticmethod
    def zero() -> Self:
        return SPoly()

    @staticmethod
    def from_rat(r: Rational) -> Self:
        if r.sign() == 0:
            return SPoly()
        var ts: List[SPolyTerm] = [SPolyTerm(Monomial(), r)]
        return SPoly(ts^)

    @staticmethod
    def from_atom(atom: TermId) raises -> Self:
        var fs: List[MonoFactor] = [MonoFactor(atom, 1)]
        var ts: List[SPolyTerm] = [SPolyTerm(Monomial(fs^), Rational(1))]
        return SPoly(ts^)

    def is_zero(self) -> Bool:
        return len(self.terms) == 0

    def is_const(self) -> Bool:
        if len(self.terms) == 0:
            return True
        return len(self.terms) == 1 and self.terms[0].mono.is_one()

    def const_val(self) raises -> Rational:
        if len(self.terms) == 0:
            return Rational(0)
        return self.terms[0].coeff

    def is_strictly_positive_definite(self) -> Bool:
        """Fast syntactic check: constant > 0 + sum of positive-coeff even-power monomials."""
        if len(self.terms) == 0:
            return False
        var has_pos_const = False
        for i in range(len(self.terms)):
            ref t = self.terms[i]
            if t.coeff.sign() < 0:
                return False
            if t.mono.is_one():
                if t.coeff.sign() > 0:
                    has_pos_const = True
            else:
                for j in range(len(t.mono.factors)):
                    if t.mono.factors[j].exp % 2 != 0:
                        return False
        return has_pos_const

    def is_positive_semidefinite(self) -> Bool:
        """Fast syntactic check: non-zero sum of positive-coeff even-power monomials (e.g. `X^2`, `X^2 + Y^2`)."""
        if len(self.terms) == 0:
            return False
        for i in range(len(self.terms)):
            ref t = self.terms[i]
            if t.coeff.sign() <= 0:
                return False
            for j in range(len(t.mono.factors)):
                if t.mono.factors[j].exp % 2 != 0:
                    return False
        return True


def _is_pow_fn(arena: TermArena, tid: TermId, sym: SymId, ar: Int) -> Bool:
    """True iff `tid` is MetiTarski's 2-ary `pow(X, Y) = exp(Y * ln(X))` (`Thm.sml:149`)
    without a constant non-positive base (`pow(0, y)` or `pow(-2, y)`).
    """
    if ar != 2 or arena.sym_names[Int(sym)] != "pow":
        return False
    var base = arena.arg(tid, 0)
    if arena.is_rat(base) and arena.rat_value(base).sign() <= 0:
        return False
    return True


def _is_atom_strictly_pos(arena: TermArena, tid: TermId) raises -> Bool:
    """True iff atom `tid` is provably `> 0` for all real assignments."""
    if not arena.is_app(tid) or arena.has_div(tid):
        return False
    ref nd = arena.nodes[Int(tid)]
    var s = nd.sym
    var ar = Int(nd.arity)
    if ar == 0:
        return s == SYM_PI
    if s == SYM_EXP or s == SYM_COSH or _is_pow_fn(arena, tid, s, ar):
        return True
    if ar == 1:
        var arg = arena.arg(tid, 0)
        if arena.is_rat(arg):
            var q = arena.rat_value(arg)
            if s == SYM_SQRT or s == SYM_ARCTAN or s == SYM_SINH or s == SYM_TANH or s == SYM_CBRT:
                return q.sign() > 0
            if s == SYM_LN or s == SYM_LOG:
                return q > Rational(1)
    return False


def _is_atom_nonneg(arena: TermArena, tid: TermId, exp: Int) raises -> Bool:
    """True iff `tid^exp >= 0` for all real assignments."""
    if arena.has_div(tid):
        return False
    if exp % 2 == 0 or _is_atom_strictly_pos(arena, tid):
        return True
    if not arena.is_app(tid):
        return False
    ref nd = arena.nodes[Int(tid)]
    if nd.sym == SYM_ABS:
        return True
    if nd.sym == SYM_SQRT and Int(nd.arity) == 1:
        var arg = arena.arg(tid, 0)
        if arena.is_rat(arg) and arena.rat_value(arg).sign() >= 0:
            return True
    return False


def spoly_is_strictly_pos(arena: TermArena, p: SPoly) raises -> Bool:
    """True iff `p > 0` for all real assignments (all terms >= 0, at least one term strictly > 0)."""
    if len(p.terms) == 0:
        return False
    var has_strict = False
    for i in range(len(p.terms)):
        ref t = p.terms[i]
        if t.coeff.sign() <= 0:
            return False
        var term_strict = True
        for j in range(len(t.mono.factors)):
            var f = t.mono.factors[j].copy()
            if not _is_atom_nonneg(arena, f.atom, f.exp):
                return False
            if not _is_atom_strictly_pos(arena, f.atom):
                term_strict = False
        if term_strict:
            has_strict = True
    return has_strict


def spoly_is_nonneg(arena: TermArena, p: SPoly) raises -> Bool:
    """True iff `p >= 0` for all real assignments (non-zero sum of non-negative terms)."""
    if len(p.terms) == 0:
        return False
    for i in range(len(p.terms)):
        ref t = p.terms[i]
        if t.coeff.sign() <= 0:
            return False
        for j in range(len(t.mono.factors)):
            var f = t.mono.factors[j].copy()
            if not _is_atom_nonneg(arena, f.atom, f.exp):
                return False
    return True


def _strip_strictly_pos_content(arena: TermArena, p: SPoly) raises -> SPoly:
    """Exact sign-preserving reduction: if `p = Q(alg) * R(sf)` where `Q(alg)` is a strictly
    positive algebraic polynomial (`spoly_is_strictly_pos(Q)`), divide out `Q(alg)`!
    For example, `(201600 + 92160*X^2 + 4320*X^4 + 32*X^6) * (1 - tanh(X)^2) -> (1 - tanh(X)^2)`.
    """
    if len(p.terms) < 4 or len(p.terms) > 64:
        return p.copy()
    var groups_sf = List[Monomial]()
    var groups_key = List[String]()
    var groups_alg = List[List[SPolyTerm]]()
    var key_to_idx = Dict[String, Int]()
    var has_any_sf = False
    for ti in range(len(p.terms)):
        ref t = p.terms[ti]
        var sf_fs = List[MonoFactor]()
        var alg_fs = List[MonoFactor]()
        for fi in range(len(t.mono.factors)):
            ref mf = t.mono.factors[fi]
            if arena.is_app(mf.atom) and is_special_sym(arena.nodes[Int(mf.atom)].sym, Int(arena.nodes[Int(mf.atom)].arity)):
                sf_fs.append(mf.copy())
                has_any_sf = True
            else:
                alg_fs.append(mf.copy())
        var sf_m = Monomial(sf_fs^)
        var sk = sf_m.key()
        var alg_t = SPolyTerm(Monomial(alg_fs^), t.coeff)
        if sk in key_to_idx:
            groups_alg[key_to_idx[sk]].append(alg_t^)
        else:
            var idx = len(groups_sf)
            key_to_idx[sk] = idx
            groups_sf.append(sf_m^)
            groups_key.append(sk^)
            var lst = List[SPolyTerm]()
            lst.append(alg_t^)
            groups_alg.append(lst^)
    if not has_any_sf or len(groups_sf) < 2:
        return p.copy()
    # Sort each algebraic coefficient polynomial canonically.
    var c_polys = List[SPoly](capacity=len(groups_sf))
    for gi in range(len(groups_sf)):
        var ts = groups_alg[gi].copy()
        for i in range(1, len(ts)):
            var k_item = ts[i].copy()
            var j = i - 1
            while j >= 0 and mono_lt(k_item.mono, ts[j].mono):
                ts[j + 1] = ts[j].copy()
                j -= 1
            ts[j + 1] = k_item^
        c_polys.append(SPoly(ts^))
    if len(c_polys[0].terms) < 2:
        return p.copy()
    var base = c_polys[0].copy()
    var base_sign = 1
    if not spoly_is_strictly_pos(arena, base):
        var neg_base = spoly_neg(base)
        if not spoly_is_strictly_pos(arena, neg_base):
            return p.copy()
        base = neg_base^
        base_sign = -1
    var out_terms = List[SPolyTerm](capacity=len(groups_sf))
    out_terms.append(SPolyTerm(groups_sf[0].copy(), Rational(base_sign)))
    for gi in range(1, len(groups_sf)):
        if len(c_polys[gi].terms) != len(base.terms):
            return p.copy()
        var ratio = Rational(0)
        var has_ratio = False
        for ti in range(len(base.terms)):
            if not (c_polys[gi].terms[ti].mono == base.terms[ti].mono):
                return p.copy()
            var r = c_polys[gi].terms[ti].coeff / base.terms[ti].coeff
            if not has_ratio:
                ratio = r
                has_ratio = True
            elif r != ratio:
                return p.copy()
        if not has_ratio or ratio.sign() == 0:
            return p.copy()
        out_terms.append(SPolyTerm(groups_sf[gi].copy(), ratio))
    for i in range(1, len(out_terms)):
        var k_item = out_terms[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(k_item.mono, out_terms[j].mono):
            out_terms[j + 1] = out_terms[j].copy()
            j -= 1
        out_terms[j + 1] = k_item^
    return SPoly(out_terms^)


def _intersect_mono_factors(a: List[MonoFactor], b: List[MonoFactor]) -> List[MonoFactor]:
    """Return sorted common `MonoFactor` intersection with minimum exponents."""
    var out = List[MonoFactor](capacity=len(a))
    var i = 0
    var j = 0
    while i < len(a) and j < len(b):
        if a[i].atom < b[j].atom:
            i += 1
        elif b[j].atom < a[i].atom:
            j += 1
        else:
            var me = a[i].exp if a[i].exp < b[j].exp else b[j].exp
            out.append(MonoFactor(a[i].atom, me))
            i += 1
            j += 1
    return out^


def _divide_spoly_by_factors(p: SPoly, common: List[MonoFactor]) -> SPoly:
    """Divide every monomial in `p` by a common factor list `common`."""
    var out = List[SPolyTerm](capacity=len(p.terms))
    for ti in range(len(p.terms)):
        ref mfs = p.terms[ti].mono.factors
        var new_fs = List[MonoFactor](capacity=len(mfs))
        var ci = 0
        for mi in range(len(mfs)):
            while ci < len(common) and common[ci].atom < mfs[mi].atom:
                ci += 1
            if ci < len(common) and common[ci].atom == mfs[mi].atom:
                var rem = mfs[mi].exp - common[ci].exp
                if rem > 0:
                    new_fs.append(MonoFactor(mfs[mi].atom, rem))
            else:
                new_fs.append(mfs[mi].copy())
        out.append(SPolyTerm(Monomial(new_fs^), p.terms[ti].coeff))
    # Re-sort by canonical `mono_lt`: dividing `a*b + a^2` by `a` yields `[b, a]`, which can invert `mono_lt`!
    for i in range(1, len(out)):
        var key = out[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(key.mono, out[j].mono):
            out[j + 1] = out[j].copy()
            j -= 1
        out[j + 1] = key^
    return SPoly(out^)


def strip_strictly_pos_factors(arena: TermArena, p: SPoly) raises -> SPoly:
    """Exact sign-preserving reduction: divide `p` by any common strictly-positive monomial factor
    (`exp(t)^k`, `cosh(t)^k`, `pi`) or strictly-positive algebraic content polynomial `Q(X)`.
    """
    var p0 = _strip_strictly_pos_content(arena, p)
    if len(p0.terms) == 0:
        return p0^
    # Collect candidate strictly-positive factors from term 0.
    var common = List[MonoFactor]()
    ref f0 = p0.terms[0].mono.factors
    for j in range(len(f0)):
        if _is_atom_strictly_pos(arena, f0[j].atom):
            common.append(f0[j].copy())
    if len(common) == 0:
        return p0^
    for ti in range(1, len(p0.terms)):
        common = _intersect_mono_factors(common, p0.terms[ti].mono.factors)
        if len(common) == 0:
            return p0^
    return _divide_spoly_by_factors(p0, common)


def _reduce_root_powers(arena: TermArena, p: SPoly) raises -> SPoly:
    """Exact reduction of `sqrt(q)^(2k) -> q^k` (for rational `q >= 0`) and `cbrt(q)^(3k) -> q^k`."""
    var changed = False
    for i in range(len(p.terms)):
        ref fs = p.terms[i].mono.factors
        for j in range(len(fs)):
            var at = fs[j].atom
            var ex = fs[j].exp
            if arena.is_app(at) and Int(arena.nodes[Int(at)].arity) == 1:
                var s = arena.nodes[Int(at)].sym
                var arg = arena.arg(at, 0)
                if s == SYM_SQRT and ex >= 2 and arena.is_rat(arg) and arena.rat_value(arg).sign() >= 0:
                    changed = True
                    break
                if s == SYM_CBRT and ex >= 3 and arena.is_rat(arg):
                    changed = True
                    break
        if changed:
            break
    if not changed:
        return p.copy()
    var acc = Dict[String, SPolyTerm]()
    for i in range(len(p.terms)):
        ref t = p.terms[i]
        var coeff = t.coeff
        var new_fs = List[MonoFactor](capacity=len(t.mono.factors))
        for j in range(len(t.mono.factors)):
            var f = t.mono.factors[j].copy()
            if arena.is_app(f.atom) and Int(arena.nodes[Int(f.atom)].arity) == 1:
                var s = arena.nodes[Int(f.atom)].sym
                var arg = arena.arg(f.atom, 0)
                if s == SYM_SQRT and f.exp >= 2 and arena.is_rat(arg) and arena.rat_value(arg).sign() >= 0:
                    var q = arena.rat_value(arg)
                    var pairs = f.exp // 2
                    for _ in range(pairs):
                        coeff = coeff * q
                    if f.exp % 2 == 1:
                        new_fs.append(MonoFactor(f.atom, 1))
                    continue
                if s == SYM_CBRT and f.exp >= 3 and arena.is_rat(arg):
                    var q = arena.rat_value(arg)
                    var triples = f.exp // 3
                    for _ in range(triples):
                        coeff = coeff * q
                    var rem = f.exp % 3
                    if rem > 0:
                        new_fs.append(MonoFactor(f.atom, rem))
                    continue
            new_fs.append(f^)
        if coeff.sign() == 0:
            continue
        var m = Monomial(new_fs^)
        var key = String()
        for k in range(len(m.factors)):
            key += String(m.factors[k].atom, "^", m.factors[k].exp, ";")
        if key in acc:
            var ns = acc[key].coeff + coeff
            if ns.sign() == 0:
                _ = acc.pop(key)
            else:
                acc[key] = SPolyTerm(m^, ns)
        else:
            acc[key] = SPolyTerm(m^, coeff)
    var out = List[SPolyTerm](capacity=len(acc))
    for entry in acc.items():
        out.append(entry.value.copy())
    for i in range(1, len(out)):
        var key = out[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(key.mono, out[j].mono):
            out[j + 1] = out[j].copy()
            j -= 1
        out[j + 1] = key^
    return SPoly(out^)


def mono_lt(a: Monomial, b: Monomial) -> Bool:
    var na = len(a.factors)
    var nb = len(b.factors)
    var m = na if na < nb else nb
    for i in range(m):
        if a.factors[i].atom != b.factors[i].atom:
            return a.factors[i].atom < b.factors[i].atom
        if a.factors[i].exp != b.factors[i].exp:
            return a.factors[i].exp < b.factors[i].exp
    return na < nb


def spoly_add(a: SPoly, b: SPoly) raises -> SPoly:
    var out = List[SPolyTerm](capacity=len(a.terms) + len(b.terms))
    var i = 0
    var j = 0
    while i < len(a.terms) and j < len(b.terms):
        if a.terms[i].mono == b.terms[j].mono:
            var s = a.terms[i].coeff + b.terms[j].coeff
            if s.sign() != 0:
                out.append(SPolyTerm(a.terms[i].mono.copy(), s))
            i += 1
            j += 1
        elif mono_lt(a.terms[i].mono, b.terms[j].mono):
            out.append(a.terms[i].copy())
            i += 1
        else:
            out.append(b.terms[j].copy())
            j += 1
    while i < len(a.terms):
        out.append(a.terms[i].copy())
        i += 1
    while j < len(b.terms):
        out.append(b.terms[j].copy())
        j += 1
    return SPoly(out^)


def spoly_neg(a: SPoly) raises -> SPoly:
    var out = List[SPolyTerm](capacity=len(a.terms))
    for i in range(len(a.terms)):
        out.append(SPolyTerm(a.terms[i].mono.copy(), -a.terms[i].coeff))
    return SPoly(out^)


def spoly_sub(a: SPoly, b: SPoly) raises -> SPoly:
    return spoly_add(a, spoly_neg(b))


def spoly_scale(a: SPoly, c: Rational) raises -> SPoly:
    if c.sign() == 0:
        return SPoly.zero()
    var out = List[SPolyTerm](capacity=len(a.terms))
    for i in range(len(a.terms)):
        out.append(SPolyTerm(a.terms[i].mono.copy(), a.terms[i].coeff * c))
    return SPoly(out^)


def spoly_mul(a: SPoly, b: SPoly, max_terms: Int = 512) raises -> Optional[SPoly]:
    if a.is_zero() or b.is_zero():
        return SPoly.zero()
    if len(a.terms) * len(b.terms) > max_terms * 4:
        return None
    var acc = Dict[String, SPolyTerm]()
    for i in range(len(a.terms)):
        for j in range(len(b.terms)):
            var m_opt = a.terms[i].mono.mul(b.terms[j].mono)
            if not m_opt:
                return None
            var m = m_opt.take()
            var c = a.terms[i].coeff * b.terms[j].coeff
            var k = m.key()
            if k in acc:
                var prev = acc[k].coeff
                var nxt = prev + c
                if nxt.sign() == 0:
                    _ = acc.pop(k)
                else:
                    acc[k] = SPolyTerm(m^, nxt)
            else:
                if len(acc) >= max_terms:
                    return None
                acc[k] = SPolyTerm(m^, c)
    var out = List[SPolyTerm](capacity=len(acc))
    for entry in acc.items():
        out.append(entry.value.copy())
    # Sort canonically by `_mono_lt`.
    for i in range(1, len(out)):
        var key = out[i].copy()
        var j = i - 1
        while j >= 0 and mono_lt(key.mono, out[j].mono):
            out[j + 1] = out[j].copy()
            j -= 1
        out[j + 1] = key^
    return SPoly(out^)


def spoly_pow(base: SPoly, exp: Int, max_terms: Int = 1024) raises -> Optional[SPoly]:
    if exp < 0 or exp > 4096:
        return None
    if exp == 0:
        return SPoly.from_rat(Rational(1))
    var result = SPoly.from_rat(Rational(1))
    var cur = base.copy()
    var e = exp
    while e > 0:
        if (e & 1) != 0:
            var prod = spoly_mul(result, cur, max_terms)
            if prod:
                result = prod.take()
            else:
                return None
        e >>= 1
        if e > 0:
            var sq = spoly_mul(cur, cur, max_terms)
            if sq:
                cur = sq.take()
            else:
                return None
    return result^


def term_compare(arena: TermArena, a: TermId, b: TermId) -> Int:
    """Iterative total structural term comparison (`Term.sml:196-210`):
    `Var < Rat < Fn`, comparing var id / rational value / `(sym_name, arity, args lex)`.
    Returns `-1` (`a < b`), `0` (`a == b`), or `1` (`a > b`).
    """
    var stack: List[Tuple[TermId, TermId]] = [(a, b)]
    while len(stack) > 0:
        var pair = stack.pop()
        var x = pair[0]
        var y = pair[1]
        if x == y:
            continue
        ref nx = arena.nodes[Int(x)]
        ref ny = arena.nodes[Int(y)]
        if nx.kind != ny.kind:
            # KIND_VAR (0) < KIND_RAT (1) < KIND_APP (2)
            return -1 if nx.kind < ny.kind else 1
        if nx.kind == KIND_VAR:
            if nx.data != ny.data:
                return -1 if nx.data < ny.data else 1
            continue
        if nx.kind == KIND_RAT:
            var rx = arena.rat_value(x)
            var ry = arena.rat_value(y)
            if rx != ry:
                try:
                    return -1 if rx < ry else 1
                except:
                    return -1 if x < y else 1
            continue
        var ax = Int(nx.arity)
        var ay = Int(ny.arity)
        if nx.sym != ny.sym:
            var sx = arena.sym_names[Int(nx.sym)]
            var sy = arena.sym_names[Int(ny.sym)]
            if sx != sy:
                return -1 if sx < sy else 1
        if ax != ay:
            return -1 if ax < ay else 1
        var stx = Int(nx.data)
        var sty = Int(ny.data)
        for i in range(ax - 1, -1, -1):
            stack.append((arena.arg_pool[stx + i], arena.arg_pool[sty + i]))
    return 0


def kbo_or_term_gt_checked(arena: TermArena, a: TermId, b: TermId) -> Result[Bool, KBOFailure]:
    """KBO with `Term.compare` tie-breaking and checked arithmetic evaluation."""
    if a == b:
        return Ok(False)
    var comparison = kbo_compare_checked(arena, a, b)
    if comparison.is_err():
        return Err(comparison.get[1]().value.copy())
    var cmp = comparison.get[0]().value
    if cmp == KBO_GREATER:
        return Ok(True)
    if cmp == KBO_LESS:
        return Ok(False)
    return Ok(term_compare(arena, a, b) > 0)


def kbo_or_term_gt(arena: TermArena, a: TermId, b: TermId) raises -> Bool:
    """Temporary raising adapter; remove after arithmetic callers migrate."""
    try:
        return kbo_or_term_gt_checked(arena, a, b).raise_on_err()
    except error:
        raise Error(kbo_error_message(error))


def _horner_priority_gt_checked(arena: TermArena, a: TermId, b: TermId) -> Result[Bool, KBOFailure]:
    """Checked Horner priority with quotient dominance and KBO tie-breaking."""
    if a == b:
        return Ok(False)
    var a_div = arena.is_app(a) and arena.nodes[Int(a)].sym == SYM_DIV and Int(arena.nodes[Int(a)].arity) == 2
    var b_div = arena.is_app(b) and arena.nodes[Int(b)].sym == SYM_DIV and Int(arena.nodes[Int(b)].arity) == 2
    if a_div != b_div:
        return Ok(a_div)
    return kbo_or_term_gt_checked(arena, a, b)


def _horner_priority_gt(arena: TermArena, a: TermId, b: TermId) raises -> Bool:
    """Temporary raising adapter for Horner priority tests and legacy callers."""
    try:
        return _horner_priority_gt_checked(arena, a, b).raise_on_err()
    except error:
        raise Error(kbo_error_message(error))


def _spoly_split_by_atom(p: SPoly, atom: TermId) -> Tuple[SPoly, SPoly]:
    """Split `p` into `(c, q)` such that `p = c + atom * q`, where `c` is free of `atom`."""
    var c_terms = List[SPolyTerm]()
    var q_terms = List[SPolyTerm]()
    for i in range(len(p.terms)):
        ref t = p.terms[i]
        var found_idx = -1
        for j in range(len(t.mono.factors)):
            if t.mono.factors[j].atom == atom:
                found_idx = j
                break
        if found_idx < 0:
            c_terms.append(t.copy())
        else:
            var new_facs = List[MonoFactor](capacity=len(t.mono.factors))
            for j in range(len(t.mono.factors)):
                ref fac = t.mono.factors[j]
                if j == found_idx:
                    if fac.exp > 1:
                        new_facs.append(MonoFactor(fac.atom, fac.exp - 1))
                else:
                    new_facs.append(fac.copy())
            q_terms.append(SPolyTerm(Monomial(new_facs^), t.coeff))
    return (SPoly(c_terms^), SPoly(q_terms^))


def _spoly_to_term_flat(mut arena: TermArena, p: SPoly) raises -> TermId:
    """Fallback flat monomial reifier for very high degree (>12) or wide (>16 atoms) polynomials."""
    if len(p.terms) == 0:
        return arena.mk_int(0)
    var zero = arena.mk_int(0)
    var acc: Optional[TermId] = None
    for i in range(len(p.terms)):
        ref t = p.terms[i]
        var mono_term: Optional[TermId] = None
        for j in range(len(t.mono.factors)):
            var f = t.mono.factors[j].copy()
            var ft = f.atom
            if f.exp > 1:
                if (f.exp <= 8 and arena.is_app(f.atom)
                        and arena.nodes[Int(f.atom)].sym == SYM_SQRT):
                    var sq = arena.mk_binary(SYM_MUL, f.atom, f.atom)
                    var rem = f.exp - 2
                    ft = sq
                    while rem >= 2:
                        ft = arena.mk_binary(SYM_MUL, ft, sq)
                        rem -= 2
                    if rem == 1:
                        ft = arena.mk_binary(SYM_MUL, ft, f.atom)
                else:
                    var e_term = arena.mk_int(f.exp)
                    ft = arena.mk_binary(SYM_POW, f.atom, e_term)
            if case .Some(prev) = mono_term:
                mono_term = arena.mk_binary(SYM_MUL, prev, ft)
            else:
                mono_term = ft
        var term_i: TermId
        if case .Some(mt) = mono_term:
            if t.coeff == Rational(1):
                term_i = mt
            elif t.coeff == Rational(-1):
                term_i = arena.mk_unary(SYM_NEG, mt)
            else:
                var ct = arena.mk_rat(t.coeff)
                term_i = arena.mk_binary(SYM_MUL, ct, mt)
        else:
            term_i = arena.mk_rat(t.coeff)
        if case .Some(prev_sum) = acc:
            acc = arena.mk_binary(SYM_ADD, prev_sum, term_i)
        else:
            acc = term_i
    return acc.or_else(zero)


def _spoly_to_horner_iter(
    mut arena: TermArena,
    root_p: SPoly,
    atoms: List[TermId],
) raises -> TermId:
    """Strictly iterative Horner reifier (`c + x * q`) matching MetiTarski 2.4 `Poly.sml:71-159`."""
    # Explicit postorder stack:
    # phase 0: expand (poly, atom_idx)
    # phase 1: combine `q_term` -> `prod = a * q_term` (and if `has_c`, push phase 2)
    # phase 2: combine `c_term` + `prod_term` -> `c_term + prod_term`
    var work_phase = List[UInt8]()
    var work_poly = List[SPoly]()
    var work_idx = List[Int]()
    var work_atom = List[TermId]()
    var results = List[TermId]()

    work_phase.append(0)
    work_poly.append(root_p.copy())
    work_idx.append(0)
    work_atom.append(0)

    while len(work_phase) > 0:
        var ph = work_phase.pop()
        var p = work_poly.pop()
        var idx = work_idx.pop()
        var atom = work_atom.pop()

        if ph == 0:
            if len(p.terms) == 0:
                results.append(arena.mk_int(0))
                continue
            if p.is_const():
                results.append(arena.mk_rat(p.const_val()))
                continue
            var found = False
            while idx < len(atoms):
                var a = atoms[idx]
                var has_a = False
                for i in range(len(p.terms)):
                    ref facs = p.terms[i].mono.factors
                    for j in range(len(facs)):
                        if facs[j].atom == a:
                            has_a = True
                            break
                    if has_a:
                        break
                if has_a:
                    found = True
                    var split = _spoly_split_by_atom(p, a)
                    var c = split[0].copy()
                    var q = split[1].copy()
                    var c_non_zero = not c.is_zero()
                    if q.is_const():
                        var qv = q.const_val()
                        var prod: TermId
                        if qv == Rational(1):
                            prod = a
                        elif qv == Rational(-1):
                            prod = arena.mk_unary(SYM_NEG, a)
                        else:
                            prod = arena.mk_binary(SYM_MUL, a, arena.mk_rat(qv))
                        if not c_non_zero:
                            results.append(prod)
                        else:
                            # Evaluate `c` then emit `c_term + prod`
                            results.append(prod)
                            work_phase.append(2)
                            work_poly.append(SPoly.zero())
                            work_idx.append(0)
                            work_atom.append(0)

                            work_phase.append(0)
                            work_poly.append(c^)
                            work_idx.append(idx + 1)
                            work_atom.append(0)
                    else:
                        if c_non_zero:
                            work_phase.append(2)
                            work_poly.append(SPoly.zero())
                            work_idx.append(0)
                            work_atom.append(0)

                            work_phase.append(0)
                            work_poly.append(c^)
                            work_idx.append(idx + 1)
                            work_atom.append(0)

                        work_phase.append(1)
                        work_poly.append(SPoly.zero())
                        work_idx.append(0)
                        work_atom.append(a)

                        work_phase.append(0)
                        work_poly.append(q^)
                        work_idx.append(idx)
                        work_atom.append(0)
                    break
                idx += 1
            if not found:
                results.append(_spoly_to_term_flat(arena, p))
        elif ph == 1:
            var qt = results.pop()
            results.append(arena.mk_binary(SYM_MUL, atom, qt))
        else:
            var ct = results.pop()
            var prod = results.pop()
            results.append(arena.mk_binary(SYM_ADD, ct, prod))
    return results.pop()


def spoly_to_term(mut arena: TermArena, p: SPoly) raises -> TermId:
    """Reify canonical `SPoly` in MetiTarski 2.4 Horner form (`Poly.sml:60-159`):
    dominant atoms (quotients > unary special functions > KBO-largest atoms) sit outermost as
    `c + x * q` without `SYM_POW` bloat (falling back to flat form if degree > 16 or > 16 atoms).
    """
    if len(p.terms) == 0:
        return arena.mk_int(0)
    if p.is_const():
        return arena.mk_rat(p.const_val())

    var atoms = List[TermId]()
    var seen = Dict[TermId, Bool]()
    var max_deg = 0
    for i in range(len(p.terms)):
        ref facs = p.terms[i].mono.factors
        for j in range(len(facs)):
            if facs[j].exp > max_deg:
                max_deg = facs[j].exp
            var a = facs[j].atom
            if a not in seen:
                seen[a] = True
                atoms.append(a)
    if max_deg > 16 or len(atoms) > 16:
        return _spoly_to_term_flat(arena, p)

    # Sort atoms descending by `Poly.sml` `priority` (dominant atom outermost).
    for i in range(1, len(atoms)):
        var key = atoms[i]
        var j = i - 1
        while j >= 0 and _horner_priority_gt(arena, key, atoms[j]):
            atoms[j + 1] = atoms[j]
            j -= 1
        atoms[j + 1] = key
    return _spoly_to_horner_iter(arena, p, atoms)


struct RFrac(Copyable, Movable):
    """Guarded rational function `num / den` with explicit nonzero-denominator terms."""

    var num: SPoly
    var den: SPoly
    var guards: List[TermId]

    def __init__(out self, var num: SPoly, var den: SPoly, var guards: List[TermId]):
        self.num = num^
        self.den = den^
        self.guards = guards^

    def __init__(out self, *, copy: Self):
        self.num = copy.num.copy()
        self.den = copy.den.copy()
        self.guards = copy.guards.copy()


def merge_guards(a: List[TermId], b: List[TermId]) -> List[TermId]:
    var out = a.copy()
    for i in range(len(b)):
        var dup = False
        for j in range(len(out)):
            if out[j] == b[i]:
                dup = True
                break
        if not dup:
            out.append(b[i])
    return out^


def _try_fold_special_poly(arena: TermArena, sym: SymId, p: SPoly) raises -> Optional[Rational]:
    """Exact constant folding for unary special functions over canonical `SPoly` (`Poly.sml:190-268`),
    including exact rational fixed points AND integer / half-integer multiples of `pi`.
    """
    if p.is_const():
        var r = p.const_val()
        if sym == SYM_ABS:
            return -r if r.sign() < 0 else r
        if r.sign() == 0:
            if sym == SYM_EXP or sym == SYM_COS or sym == SYM_COSH:
                return Rational(1)
            if (sym == SYM_SIN or sym == SYM_TAN or sym == SYM_ARCSIN or sym == SYM_ARCTAN
                    or sym == SYM_SINH or sym == SYM_TANH or sym == SYM_SQRT or sym == SYM_CBRT):
                return Rational(0)
        elif r == Rational(1):
            if sym == SYM_LN or sym == SYM_LOG or sym == SYM_ARCCOS:
                return Rational(0)
            if sym == SYM_SQRT or sym == SYM_CBRT:
                return Rational(1)
        elif r == Rational(-1):
            if sym == SYM_CBRT:
                return Rational(-1)
        return None

    # Integer and half-integer multiples of `pi`: `sin(k*pi) = 0`, `cos(2k*pi) = 1`, `cos((2k+1)*pi) = -1`,
    # `tan(k*pi) = 0`, `cos((2k+1)*pi/2) = 0`, `sin((4k+1)*pi/2) = 1`, `sin((4k+3)*pi/2) = -1`.
    if (sym == SYM_SIN or sym == SYM_COS or sym == SYM_TAN) and len(p.terms) == 1:
        ref t0 = p.terms[0]
        if len(t0.mono.factors) == 1 and t0.mono.factors[0].exp == 1:
            var at = t0.mono.factors[0].atom
            if arena.is_app(at) and arena.nodes[Int(at)].sym == SYM_PI and Int(arena.nodes[Int(at)].arity) == 0:
                var k = t0.coeff
                if k.denominator() == Integer(1):
                    if sym == SYM_SIN or sym == SYM_TAN:
                        return Rational(0)
                    # sym == SYM_COS: +1 for even k, -1 for odd k.
                    var rem2 = k.numerator() % Integer(2)
                    return Rational(1) if rem2 == Integer(0) else Rational(-1)
                elif k.denominator() == Integer(2):
                    if sym == SYM_COS:
                        return Rational(0)
                    if sym == SYM_SIN:
                        # k = n / 2 with odd n; compute n mod 4 in {1, 3}.
                        var rem4 = k.numerator() % Integer(4)
                        if rem4 < Integer(0):
                            rem4 = rem4 + Integer(4)
                        if rem4 == Integer(1):
                            return Rational(1)
                        elif rem4 == Integer(3):
                            return Rational(-1)
    return None


def _is_provably_nonzero_atom(arena: TermArena, tid: TermId) -> Bool:
    if arena.has_div(tid):
        return False
    if arena.is_rat(tid):
        return arena.rat_value(tid).sign() != 0
    if arena.is_app(tid):
        var s = arena.nodes[Int(tid)].sym
        var ar = Int(arena.nodes[Int(tid)].arity)
        if s == SYM_EXP or s == SYM_COSH or s == SYM_PI or _is_pow_fn(arena, tid, s, ar):
            return True
    return False


def _cancel_common_rfrac(
    mut arena: TermArena,
    num: SPoly,
    den: SPoly,
    mut guards: List[TermId],
) raises -> Tuple[SPoly, SPoly]:
    """MetiTarski `Poly.sml:342-348` `cancel_common`: cancel common monomial factors or exact
    scalar multiples between `num` and `den`, ALWAYS recording non-definite cancelled factors
    in `guards` to preserve `MT-G5` Scalar domain soundness!
    """
    if num.is_zero() or den.is_const():
        return (num.copy(), den.copy())

    var one_poly = SPoly.from_rat(Rational(1))
    # 1. Exact scalar multiple check: `num == c * den` (covers `x / x = 1`, `(-x) / x = -1`, `(2p) / p = 2`).
    if len(num.terms) == len(den.terms):
        var ratio = num.terms[0].coeff / den.terms[0].coeff
        var all_match = True
        for i in range(len(num.terms)):
            if not (num.terms[i].mono == den.terms[i].mono) or (num.terms[i].coeff / den.terms[i].coeff) != ratio:
                all_match = False
                break
        if all_match:
            if not den.is_strictly_positive_definite() and not spoly_neg(den).is_strictly_positive_definite():
                var dg: List[TermId] = [spoly_to_term(arena, den)]
                guards = merge_guards(guards, dg)
            return (SPoly.from_rat(ratio), one_poly^)

    # 2. Common monomial GCD across ALL terms of `num` and `den`.
    var gcd_fs = num.terms[0].mono.factors.copy()
    if len(gcd_fs) == 0:
        return (num.copy(), den.copy())
    for ti in range(1, len(num.terms)):
        gcd_fs = _intersect_mono_factors(gcd_fs, num.terms[ti].mono.factors)
        if len(gcd_fs) == 0:
            return (num.copy(), den.copy())
    for ti in range(len(den.terms)):
        gcd_fs = _intersect_mono_factors(gcd_fs, den.terms[ti].mono.factors)
        if len(gcd_fs) == 0:
            return (num.copy(), den.copy())

    # Record each non-definite cancelled atom factor in `guards`!
    for i in range(len(gcd_fs)):
        var at = gcd_fs[i].atom
        if not _is_provably_nonzero_atom(arena, at):
            var dg: List[TermId] = [at]
            guards = merge_guards(guards, dg)

    # Divide every term in `num` and `den` by `gcd_fs`.
    return (_divide_spoly_by_factors(num, gcd_fs), _divide_spoly_by_factors(den, gcd_fs))


def _spoly_univar_coeffs(p: SPoly) raises -> Optional[Tuple[TermId, List[Rational]]]:
    """If `p` is a non-constant univariate polynomial in a single atom `x` with `deg <= 64`,
    return `(x, [c_0, c_1, ..., c_d])` with `c_d != 0`.
    """
    if len(p.terms) == 0 or p.is_const():
        return None
    var found_atom = False
    var atom: TermId = 0
    var max_deg = 0
    for i in range(len(p.terms)):
        ref fs = p.terms[i].mono.factors
        if len(fs) == 0:
            continue
        if len(fs) > 1 or fs[0].exp > 64:
            return None
        if not found_atom:
            found_atom = True
            atom = fs[0].atom
        elif fs[0].atom != atom:
            return None
        if fs[0].exp > max_deg:
            max_deg = fs[0].exp
    if not found_atom or max_deg < 1:
        return None
    var coeffs = List[Rational](capacity=max_deg + 1)
    for _ in range(max_deg + 1):
        coeffs.append(Rational(0))
    for i in range(len(p.terms)):
        ref fs = p.terms[i].mono.factors
        var deg = 0 if len(fs) == 0 else fs[0].exp
        coeffs[deg] = coeffs[deg] + p.terms[i].coeff
    return (atom, coeffs^)


def _univar_poly_div_exact(num: List[Rational], den: List[Rational]) raises -> Optional[List[Rational]]:
    """Exact univariate polynomial division over QQ: returns `Some(q)` iff `num == q * den`."""
    var dn = len(num) - 1
    var dd = len(den) - 1
    if dd < 1 or dn < dd or den[dd].sign() == 0:
        return None
    var rem = num.copy()
    var lc_d = den[dd]
    var q = List[Rational](capacity=dn - dd + 1)
    for _ in range(dn - dd + 1):
        q.append(Rational(0))
    for i in range(dn, dd - 1, -1):
        if rem[i].sign() == 0:
            continue
        var qi = rem[i] / lc_d
        q[i - dd] = qi
        for j in range(dd + 1):
            if den[j].sign() != 0:
                rem[i - dd + j] = rem[i - dd + j] - qi * den[j]
    for i in range(dd):
        if rem[i].sign() != 0:
            return None
    return q^


def _univar_coeffs_to_spoly(atom: TermId, coeffs: List[Rational]) raises -> SPoly:
    var acc = SPoly.zero()
    for d in range(len(coeffs)):
        if coeffs[d].sign() == 0:
            continue
        var mono: Monomial
        if d == 0:
            mono = Monomial()
        else:
            var fs: List[MonoFactor] = [MonoFactor(atom, d)]
            mono = Monomial(fs^)
        var term_l: List[SPolyTerm] = [SPolyTerm(mono^, coeffs[d])]
        acc = spoly_add(acc, SPoly(term_l^))
    return acc^


def _spoly_common_factor(a: SPoly, b: SPoly) raises -> Optional[Tuple[SPoly, SPoly, SPoly]]:
    """Find a non-constant exact common factor `g` of `a` and `b`, returning `(g, a/g, b/g)`.

    Checks O(n) exact scalar multiples first, then exact univariate divisibility (`a | b` or `b | a`).
    Eliminates degree blowup on rational-function composition (e.g. `f3/f4` in `nfm-*` / `ellipse-*`).
    """
    if a.is_zero() or a.is_const() or b.is_zero() or b.is_const():
        return None
    # 1. Exact scalar multiple: `a == ratio * b`.
    if len(a.terms) == len(b.terms):
        var ratio = a.terms[0].coeff / b.terms[0].coeff
        var all_match = True
        for i in range(len(a.terms)):
            if not (a.terms[i].mono == b.terms[i].mono) or a.terms[i].coeff != ratio * b.terms[i].coeff:
                all_match = False
                break
        if all_match:
            return (b.copy(), SPoly.from_rat(ratio), SPoly.from_rat(Rational(1)))

    # 2. Univariate exact divisibility (`a | b` or `b | a`).
    var ua = _spoly_univar_coeffs(a)
    if not ua:
        return None
    var ub = _spoly_univar_coeffs(b)
    if not ub:
        return None
    var uav = ua.take()
    var ubv = ub.take()
    if uav[0] != ubv[0]:
        return None
    var atom = uav[0]
    if len(uav[1]) <= len(ubv[1]):
        var q = _univar_poly_div_exact(ubv[1], uav[1])
        if case .Some(qv) = q:
            return (a.copy(), SPoly.from_rat(Rational(1)), _univar_coeffs_to_spoly(atom, qv))
    else:
        var q = _univar_poly_div_exact(uav[1], ubv[1])
        if case .Some(qv) = q:
            return (b.copy(), _univar_coeffs_to_spoly(atom, qv), SPoly.from_rat(Rational(1)))
    return None


def _record_poly_guard(mut arena: TermArena, p: SPoly, mut guards: List[TermId]) raises:
    if (not p.is_const()
            and not spoly_is_strictly_pos(arena, p)
            and not spoly_is_strictly_pos(arena, spoly_neg(p))):
        var dg: List[TermId] = [spoly_to_term(arena, p)]
        guards = merge_guards(guards, dg)


def lower_rfrac(
    mut arena: TermArena,
    root: TermId,
    max_terms: Int = 1024,
    keep_nonconst_div_atomic: Bool = False,
) raises -> Optional[RFrac]:
    """Iterative postorder lowering of `root` into a guarded rational function `RFrac`.

    Also simplifies special-function arguments iteratively (folding `sin(k*pi)`, `cos(k*pi)`,
    `exp(0)`, `ln(1)`, etc.) and cancels common factors with Scalar-safe guards (`Poly.sml`).
    When `keep_nonconst_div_atomic=True`, non-constant quotients `A / B` stay atomic Horner
    variables (`Poly.sml:60-158`) so maximal quotients can be isolated before cross-multiplying.
    """
    var memo = Dict[TermId, Optional[RFrac]]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    var one_poly = SPoly.from_rat(Rational(1))

    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var visited = item[1]
        if cur in memo:
            continue
        var kind = arena.nodes[Int(cur)].kind
        if kind == KIND_RAT:
            memo[cur] = RFrac(SPoly.from_rat(arena.rat_value(cur)), one_poly.copy(), List[TermId]())
            continue
        if kind == KIND_VAR:
            memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
            continue

        var sym = arena.nodes[Int(cur)].sym
        var arity = Int(arena.nodes[Int(cur)].arity)
        var is_alg = (
            (sym == SYM_ADD and arity == 2)
            or (sym == SYM_SUB and arity == 2)
            or (sym == SYM_MUL and arity == 2)
            or (sym == SYM_DIV and arity == 2)
            or (sym == SYM_NEG and arity == 1)
            or (sym == SYM_POW and arity == 2)
        )
        if not is_alg and arity == 0:
            memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
            continue

        if not visited:
            work.append((cur, True))
            var start = Int(arena.nodes[Int(cur)].data)
            for i in range(arity - 1, -1, -1):
                work.append((arena.arg_pool[start + i], False))
            continue

        if not is_alg:
            # Non-algebraic function application `f(a0, ..., a_{k-1})`: simplify arguments & fold!
            var guards = List[TermId]()
            var new_args = List[TermId](capacity=arity)
            var changed = False
            if arity == 1:
                var c0 = arena.arg(cur, 0)
                if c0 in memo and Bool(memo[c0]):
                    ref fc0 = memo[c0].value()
                    if fc0.den.is_const() and fc0.den.const_val().sign() != 0:
                        var p0 = spoly_scale(fc0.num, Rational(1) / fc0.den.const_val())
                        var folded = _try_fold_special_poly(arena, sym, p0)
                        if case .Some(rv) = folded:
                            memo[cur] = RFrac(SPoly.from_rat(rv), one_poly.copy(), fc0.guards.copy())
                            continue
                        guards = merge_guards(guards, fc0.guards)
                        if len(p0.terms) <= 24:
                            var s0 = spoly_to_term(arena, p0)
                            if s0 != c0:
                                changed = True
                            new_args.append(s0)
                        else:
                            new_args.append(c0)
                    else:
                        guards = merge_guards(guards, fc0.guards)
                        if len(fc0.num.terms) <= 24 and len(fc0.den.terms) <= 12:
                            var s0 = rfrac_to_term(arena, fc0.num, fc0.den)
                            if s0 != c0:
                                changed = True
                            new_args.append(s0)
                        else:
                            new_args.append(c0)
                else:
                    if arena.has_div(c0):
                        memo[cur] = None
                        continue
                    new_args.append(c0)
            else:
                # Arity >= 2 (e.g. `min`, `max`, `pow`, `nthrt`, user fns).
                if arity == 2 and (sym == SYM_MIN or sym == SYM_MAX):
                    var c0 = arena.arg(cur, 0)
                    var c1 = arena.arg(cur, 1)
                    if c0 in memo and c1 in memo and Bool(memo[c0]) and Bool(memo[c1]):
                        ref fc0 = memo[c0].value()
                        ref fc1 = memo[c1].value()
                        if (fc0.num.is_const() and fc0.den.is_const() and fc0.den.const_val().sign() != 0
                                and fc1.num.is_const() and fc1.den.is_const() and fc1.den.const_val().sign() != 0):
                            var r0 = fc0.num.const_val() / fc0.den.const_val()
                            var r1 = fc1.num.const_val() / fc1.den.const_val()
                            var rv = (r0 if r0 <= r1 else r1) if sym == SYM_MIN else (r0 if r0 >= r1 else r1)
                            var mg = merge_guards(fc0.guards, fc1.guards)
                            memo[cur] = RFrac(SPoly.from_rat(rv), one_poly.copy(), mg^)
                            continue
                var child_failed_div = False
                for ai in range(arity):
                    var ca = arena.arg(cur, ai)
                    if ca in memo and Bool(memo[ca]):
                        ref fca = memo[ca].value()
                        guards = merge_guards(guards, fca.guards)
                        if len(fca.num.terms) <= 24 and len(fca.den.terms) <= 12:
                            var sa = rfrac_to_term(arena, fca.num, fca.den)
                            if sa != ca:
                                changed = True
                            new_args.append(sa)
                        else:
                            new_args.append(ca)
                    else:
                        if arena.has_div(ca):
                            child_failed_div = True
                            break
                        new_args.append(ca)
                if child_failed_div:
                    memo[cur] = None
                    continue
            var out_atom = arena.mk_app(sym, new_args) if changed else cur
            memo[cur] = RFrac(SPoly.from_atom(out_atom), one_poly.copy(), guards^)
            continue

        # Combine algebraic children.
        if sym == SYM_NEG:
            var c0 = arena.arg(cur, 0)
            if not Bool(memo[c0]):
                memo[cur] = None
                continue
            ref f0 = memo[c0].value()
            memo[cur] = RFrac(spoly_neg(f0.num), f0.den.copy(), f0.guards.copy())
        elif sym == SYM_ADD or sym == SYM_SUB:
            var c0 = arena.arg(cur, 0)
            var c1 = arena.arg(cur, 1)
            if not Bool(memo[c0]) or not Bool(memo[c1]):
                memo[cur] = None
                continue
            ref f0 = memo[c0].value()
            ref f1 = memo[c1].value()
            var g = merge_guards(f0.guards, f1.guards)
            if f0.den.is_const() and f1.den.is_const():
                var s0 = spoly_scale(f0.num, Rational(1) / f0.den.const_val())
                var s1 = spoly_scale(f1.num, Rational(1) / f1.den.const_val())
                var num = spoly_add(s0, s1) if sym == SYM_ADD else spoly_sub(s0, s1)
                memo[cur] = RFrac(num^, one_poly.copy(), g^)
            else:
                # `Poly.sml:277-288` `nontrivRat`: absorb any constant rational denominator
                # into its own numerator rather than cross-multiplying the other term by it.
                var n0 = f0.num.copy()
                var d0 = f0.den.copy()
                var n1 = f1.num.copy()
                var d1 = f1.den.copy()
                if d0.is_const() and d0.const_val().sign() != 0 and d0.const_val() != Rational(1):
                    n0 = spoly_scale(n0, Rational(1) / d0.const_val())
                    d0 = one_poly.copy()
                if d1.is_const() and d1.const_val().sign() != 0 and d1.const_val() != Rational(1):
                    n1 = spoly_scale(n1, Rational(1) / d1.const_val())
                    d1 = one_poly.copy()
                var cf_den = _spoly_common_factor(d0, d1)
                var d0_q = d0.copy()
                var d1_q = d1.copy()
                if cf_den:
                    var cfv = cf_den.take()
                    d0_q = cfv[1].copy()
                    d1_q = cfv[2].copy()
                var p1 = spoly_mul(n0, d1_q, max_terms)
                var p2 = spoly_mul(n1, d0_q, max_terms)
                var dn = spoly_mul(d0, d1_q, max_terms)
                if not p1 or not p2 or not dn:
                    memo[cur] = None
                    continue
                var num = spoly_add(p1.value(), p2.value()) if sym == SYM_ADD else spoly_sub(p1.value(), p2.value())
                memo[cur] = RFrac(num^, dn.value().copy(), g^)
        elif sym == SYM_MUL:
            var c0 = arena.arg(cur, 0)
            var c1 = arena.arg(cur, 1)
            if not Bool(memo[c0]) or not Bool(memo[c1]):
                memo[cur] = None
                continue
            ref f0 = memo[c0].value()
            ref f1 = memo[c1].value()
            var g = merge_guards(f0.guards, f1.guards)
            var n0 = f0.num.copy()
            var d0 = f0.den.copy()
            var n1 = f1.num.copy()
            var d1 = f1.den.copy()
            var cf_m1 = _spoly_common_factor(n0, d1)
            if cf_m1:
                var cfv = cf_m1.take()
                _record_poly_guard(arena, cfv[0], g)
                n0 = cfv[1].copy()
                d1 = cfv[2].copy()
            var cf_m2 = _spoly_common_factor(n1, d0)
            if cf_m2:
                var cfv = cf_m2.take()
                _record_poly_guard(arena, cfv[0], g)
                n1 = cfv[1].copy()
                d0 = cfv[2].copy()
            var pn = spoly_mul(n0, n1, max_terms)
            var pd = spoly_mul(d0, d1, max_terms)
            if not pn or not pd:
                memo[cur] = None
                continue
            var rpn = _reduce_root_powers(arena, pn.value())
            var rpd = _reduce_root_powers(arena, pd.value())
            if rpd.is_zero():
                memo[cur] = None
                continue
            var canc = _cancel_common_rfrac(arena, rpn, rpd, g)
            if canc[1].is_zero():
                memo[cur] = None
                continue
            if canc[1].is_const() and canc[1].const_val().sign() != 0:
                memo[cur] = RFrac(spoly_scale(canc[0], Rational(1) / canc[1].const_val()), one_poly.copy(), g^)
            else:
                memo[cur] = RFrac(canc[0].copy(), canc[1].copy(), g^)
        elif sym == SYM_DIV:
            var c0 = arena.arg(cur, 0)
            var c1 = arena.arg(cur, 1)
            if not Bool(memo[c0]) or not Bool(memo[c1]):
                memo[cur] = None
                continue
            ref f0 = memo[c0].value()
            ref f1 = memo[c1].value()
            var g = merge_guards(f0.guards, f1.guards)
            if f1.num.is_zero():
                memo[cur] = None
                continue
            # Scalar-safe guard: record non-constant denominator polynomial f1.num != 0 unless provably nonzero.
            _record_poly_guard(arena, f1.num, g)
            # Scalar-safe zero numerator reduction (`0 / d = 0` under guard `d != 0` already in `g`).
            if f0.num.is_zero():
                memo[cur] = RFrac(SPoly.zero(), one_poly.copy(), g^)
                continue
            var n0 = f0.num.copy()
            var d0 = f0.den.copy()
            var n1 = f1.num.copy()
            var d1 = f1.den.copy()
            var cf_dd = _spoly_common_factor(d0, d1)
            if cf_dd:
                var cfv = cf_dd.take()
                _record_poly_guard(arena, cfv[0], g)
                d0 = cfv[1].copy()
                d1 = cfv[2].copy()
            var cf_nn = _spoly_common_factor(n0, n1)
            if cf_nn:
                var cfv = cf_nn.take()
                _record_poly_guard(arena, cfv[0], g)
                n0 = cfv[1].copy()
                n1 = cfv[2].copy()
            var pn = spoly_mul(n0, d1, max_terms)
            var pd = spoly_mul(d0, n1, max_terms)
            if not pn or not pd:
                memo[cur] = None
                continue
            var rpn = _reduce_root_powers(arena, pn.value())
            var rpd = _reduce_root_powers(arena, pd.value())
            if rpd.is_zero():
                memo[cur] = None
                continue
            var canc = _cancel_common_rfrac(arena, rpn, rpd, g)
            if canc[1].is_zero():
                memo[cur] = None
                continue
            if canc[1].is_const():
                var inv_c = Rational(1) / canc[1].const_val()
                memo[cur] = RFrac(spoly_scale(canc[0], inv_c), one_poly.copy(), g^)
            elif keep_nonconst_div_atomic:
                # Quotient-preserving Horner atom (`Poly.sml:158`): keep `A / B` atomic!
                var q_term = rfrac_to_term(arena, canc[0], canc[1])
                memo[cur] = RFrac(SPoly.from_atom(q_term), one_poly.copy(), g^)
            else:
                memo[cur] = RFrac(canc[0].copy(), canc[1].copy(), g^)
        elif sym == SYM_POW:
            var c0 = arena.arg(cur, 0)
            var c1 = arena.arg(cur, 1)
            if not Bool(memo[c0]) or not Bool(memo[c1]):
                memo[cur] = None
                continue
            ref f0 = memo[c0].value()
            ref f1 = memo[c1].value()
            var g = merge_guards(f0.guards, f1.guards)
            # Evaluate integer exponent in [-4096, 4096]; keep only total positive integer powers `> 4096`
            # atomic so `ei < -4096`, fractional, and symbolic powers cannot bypass Scalar `has_div` guards!
            if not (f1.num.is_const() and f1.den.is_const()) or f1.den.const_val().sign() == 0:
                memo[cur] = None
                continue
            var er = f1.num.const_val() / f1.den.const_val()
            if er.denominator() != Integer(1):
                memo[cur] = None
                continue
            if er > Rational(4096):
                memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), g^)
                continue
            if er < Rational(-4096):
                memo[cur] = None
                continue
            var ei = Int(er.numerator())
            if ei == 0:
                if f0.num.is_zero():
                    memo[cur] = None
                    continue
                _record_poly_guard(arena, f0.num, g)
                memo[cur] = RFrac(one_poly.copy(), one_poly.copy(), g^)
            elif ei > 0:
                var pn = spoly_pow(f0.num, ei, max_terms)
                var pd = spoly_pow(f0.den, ei, max_terms)
                if not pn or not pd:
                    memo[cur] = None
                    continue
                var rpd = _reduce_root_powers(arena, pd.value())
                if rpd.is_zero():
                    memo[cur] = None
                    continue
                memo[cur] = RFrac(_reduce_root_powers(arena, pn.value()), rpd^, g^)
            else:
                if f0.num.is_zero():
                    memo[cur] = None
                    continue
                _record_poly_guard(arena, f0.num, g)
                var pn = spoly_pow(f0.den, -ei, max_terms)
                var pd = spoly_pow(f0.num, -ei, max_terms)
                if not pn or not pd:
                    memo[cur] = None
                    continue
                var rpn = _reduce_root_powers(arena, pn.value())
                var rpd = _reduce_root_powers(arena, pd.value())
                if rpd.is_zero():
                    memo[cur] = None
                    continue
                if keep_nonconst_div_atomic and not rpd.is_const():
                    var q_term = rfrac_to_term(arena, rpn, rpd)
                    memo[cur] = RFrac(SPoly.from_atom(q_term), one_poly.copy(), g^)
                else:
                    memo[cur] = RFrac(rpn^, rpd^, g^)

    if root in memo and Bool(memo[root]):
        return memo[root].value().copy()
    return None



def rfrac_to_term(mut arena: TermArena, num: SPoly, den: SPoly) raises -> TermId:
    """Reify rational function `num / den` into a clean `TermId`, normalizing denominator sign."""
    if num.is_zero():
        return arena.mk_int(0)
    if den.is_const():
        var dv = den.const_val()
        if dv.sign() != 0:
            return spoly_to_term(arena, spoly_scale(num, Rational(1) / dv))
    var n = num.copy()
    var d = den.copy()
    # Canonicalize negative leading coefficient of `den` (`(-n)/(-d) == n/d`).
    if len(d.terms) > 0 and d.terms[len(d.terms) - 1].coeff.sign() < 0:
        n = spoly_neg(n)
        d = spoly_neg(d)
    return arena.mk_binary(SYM_DIV, spoly_to_term(arena, n), spoly_to_term(arena, d))

