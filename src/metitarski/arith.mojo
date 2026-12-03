"""Canonical sparse polynomial arithmetic, Scalar-safe guarded fraction flattening,
special-function isolation, product sign-splitting, and arithmetic tautology deletion.

All operations use exact `apn_mojo.Rational` arithmetic and strictly iterative control flow.
Unlike original MetiTarski 2.4 (which assumed totalized `x/0 = 0`), fraction flattening
preserves explicit `denom = 0` guard literals for all four operations (+, -, *, /) so proofs
remain sound on `judgment`'s extended-complex `Scalar` carrier.
"""

from std.collections import Dict
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    is_special_sym,
)
from .clause import Literal, Clause, sort_and_dedup_lits
from .kbo import kbo_compare, KBO_GREATER, KBO_LESS, select_maximal_literals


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

    def mul(self, other: Self) -> Self:
        var out = List[MonoFactor](capacity=len(self.factors) + len(other.factors))
        var i = 0
        var j = 0
        while i < len(self.factors) and j < len(other.factors):
            if self.factors[i].atom < other.factors[j].atom:
                out.append(self.factors[i].copy())
                i += 1
            elif other.factors[j].atom < self.factors[i].atom:
                out.append(other.factors[j].copy())
                j += 1
            else:
                out.append(MonoFactor(self.factors[i].atom, self.factors[i].exp + other.factors[j].exp))
                i += 1
                j += 1
        while i < len(self.factors):
            out.append(self.factors[i].copy())
            i += 1
        while j < len(other.factors):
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


def _is_atom_strictly_pos(arena: TermArena, tid: TermId) raises -> Bool:
    """True iff atom `tid` is provably `> 0` for all real assignments."""
    if not arena.is_app(tid):
        return False
    ref nd = arena.nodes[Int(tid)]
    var s = nd.sym
    var ar = Int(nd.arity)
    if ar == 0:
        return s == SYM_PI
    if s == SYM_EXP or s == SYM_COSH:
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


def _spoly_is_strictly_pos(arena: TermArena, p: SPoly) raises -> Bool:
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


def _spoly_is_nonneg(arena: TermArena, p: SPoly) raises -> Bool:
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
    positive algebraic polynomial (`_spoly_is_strictly_pos(Q)`), divide out `Q(alg)`!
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
            while j >= 0 and _mono_lt(k_item.mono, ts[j].mono):
                ts[j + 1] = ts[j].copy()
                j -= 1
            ts[j + 1] = k_item^
        c_polys.append(SPoly(ts^))
    if len(c_polys[0].terms) < 2:
        return p.copy()
    var base = c_polys[0].copy()
    var base_sign = 1
    if not _spoly_is_strictly_pos(arena, base):
        var neg_base = spoly_neg(base)
        if not _spoly_is_strictly_pos(arena, neg_base):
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
        while j >= 0 and _mono_lt(k_item.mono, out_terms[j].mono):
            out_terms[j + 1] = out_terms[j].copy()
            j -= 1
        out_terms[j + 1] = k_item^
    return SPoly(out_terms^)


def _strip_strictly_pos_factors(arena: TermArena, p: SPoly) raises -> SPoly:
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
        ref mfs = p0.terms[ti].mono.factors
        var next_c = List[MonoFactor](capacity=len(common))
        var ci = 0
        var mi = 0
        while ci < len(common) and mi < len(mfs):
            if common[ci].atom < mfs[mi].atom:
                ci += 1
            elif mfs[mi].atom < common[ci].atom:
                mi += 1
            else:
                var me = common[ci].exp if common[ci].exp < mfs[mi].exp else mfs[mi].exp
                next_c.append(MonoFactor(common[ci].atom, me))
                ci += 1
                mi += 1
        common = next_c^
        if len(common) == 0:
            return p0^
    var out = List[SPolyTerm](capacity=len(p0.terms))
    for ti in range(len(p0.terms)):
        ref mfs = p0.terms[ti].mono.factors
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
        out.append(SPolyTerm(Monomial(new_fs^), p0.terms[ti].coeff))
    return SPoly(out^)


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
        while j >= 0 and _mono_lt(key.mono, out[j].mono):
            out[j + 1] = out[j].copy()
            j -= 1
        out[j + 1] = key^
    return SPoly(out^)


def _mono_lt(a: Monomial, b: Monomial) -> Bool:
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
        elif _mono_lt(a.terms[i].mono, b.terms[j].mono):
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
            var m = a.terms[i].mono.mul(b.terms[j].mono)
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
        while j >= 0 and _mono_lt(key.mono, out[j].mono):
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


def _horner_priority_gt(arena: TermArena, a: TermId, b: TermId) -> Bool:
    """MetiTarski 2.4 `Poly.sml:55-69` `priority`:
    quotients (`SYM_DIV`) strictly outweigh unary functions; otherwise KBO with `TermId` tie-break.
    """
    if a == b:
        return False
    var a_div = arena.is_app(a) and arena.nodes[Int(a)].sym == SYM_DIV and Int(arena.nodes[Int(a)].arity) == 2
    var b_div = arena.is_app(b) and arena.nodes[Int(b)].sym == SYM_DIV and Int(arena.nodes[Int(b)].arity) == 2
    var a_unary = arena.is_app(a) and Int(arena.nodes[Int(a)].arity) == 1
    var b_unary = arena.is_app(b) and Int(arena.nodes[Int(b)].arity) == 1
    if a_div and b_unary:
        return True
    if a_unary and b_div:
        return False
    var cmp = kbo_compare(arena, a, b)
    if cmp == KBO_GREATER:
        return True
    if cmp == KBO_LESS:
        return False
    return a > b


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
    `c + x * q` without `SYM_POW` bloat (falling back to flat form if degree > 12 or > 16 atoms).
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
    if max_deg > 12 or len(atoms) > 16:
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


def _merge_guards(a: List[TermId], b: List[TermId]) -> List[TermId]:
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
    if arena.is_rat(tid):
        return arena.rat_value(tid).sign() != 0
    if arena.is_app(tid):
        var s = arena.nodes[Int(tid)].sym
        if s == SYM_EXP or s == SYM_COSH or s == SYM_PI:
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
                guards = _merge_guards(guards, dg)
            return (SPoly.from_rat(ratio), one_poly^)

    # 2. Common monomial GCD across ALL terms of `num` and `den`.
    var gcd_fs = num.terms[0].mono.factors.copy()
    if len(gcd_fs) == 0:
        return (num.copy(), den.copy())
    for ti in range(1, len(num.terms)):
        ref mfs = num.terms[ti].mono.factors
        var next_fs = List[MonoFactor](capacity=len(gcd_fs))
        var gi = 0
        var mi = 0
        while gi < len(gcd_fs) and mi < len(mfs):
            if gcd_fs[gi].atom < mfs[mi].atom:
                gi += 1
            elif mfs[mi].atom < gcd_fs[gi].atom:
                mi += 1
            else:
                var me = gcd_fs[gi].exp if gcd_fs[gi].exp < mfs[mi].exp else mfs[mi].exp
                next_fs.append(MonoFactor(gcd_fs[gi].atom, me))
                gi += 1
                mi += 1
        gcd_fs = next_fs^
        if len(gcd_fs) == 0:
            return (num.copy(), den.copy())
    for ti in range(len(den.terms)):
        ref mfs = den.terms[ti].mono.factors
        var next_fs = List[MonoFactor](capacity=len(gcd_fs))
        var gi = 0
        var mi = 0
        while gi < len(gcd_fs) and mi < len(mfs):
            if gcd_fs[gi].atom < mfs[mi].atom:
                gi += 1
            elif mfs[mi].atom < gcd_fs[gi].atom:
                mi += 1
            else:
                var me = gcd_fs[gi].exp if gcd_fs[gi].exp < mfs[mi].exp else mfs[mi].exp
                next_fs.append(MonoFactor(gcd_fs[gi].atom, me))
                gi += 1
                mi += 1
        gcd_fs = next_fs^
        if len(gcd_fs) == 0:
            return (num.copy(), den.copy())

    # Record each non-definite cancelled atom factor in `guards`!
    for i in range(len(gcd_fs)):
        var at = gcd_fs[i].atom
        if not _is_provably_nonzero_atom(arena, at):
            var dg: List[TermId] = [at]
            guards = _merge_guards(guards, dg)

    # Divide every term in `num` and `den` by `gcd_fs`.
    var new_num = List[SPolyTerm](capacity=len(num.terms))
    for ti in range(len(num.terms)):
        ref mfs = num.terms[ti].mono.factors
        var out_fs = List[MonoFactor](capacity=len(mfs))
        var gi = 0
        for mi in range(len(mfs)):
            while gi < len(gcd_fs) and gcd_fs[gi].atom < mfs[mi].atom:
                gi += 1
            if gi < len(gcd_fs) and gcd_fs[gi].atom == mfs[mi].atom:
                var rem_e = mfs[mi].exp - gcd_fs[gi].exp
                if rem_e > 0:
                    out_fs.append(MonoFactor(mfs[mi].atom, rem_e))
            else:
                out_fs.append(mfs[mi].copy())
        new_num.append(SPolyTerm(Monomial(out_fs^), num.terms[ti].coeff))

    var new_den = List[SPolyTerm](capacity=len(den.terms))
    for ti in range(len(den.terms)):
        ref mfs = den.terms[ti].mono.factors
        var out_fs = List[MonoFactor](capacity=len(mfs))
        var gi = 0
        for mi in range(len(mfs)):
            while gi < len(gcd_fs) and gcd_fs[gi].atom < mfs[mi].atom:
                gi += 1
            if gi < len(gcd_fs) and gcd_fs[gi].atom == mfs[mi].atom:
                var rem_e = mfs[mi].exp - gcd_fs[gi].exp
                if rem_e > 0:
                    out_fs.append(MonoFactor(mfs[mi].atom, rem_e))
            else:
                out_fs.append(mfs[mi].copy())
        new_den.append(SPolyTerm(Monomial(out_fs^), den.terms[ti].coeff))

    return (SPoly(new_num^), SPoly(new_den^))


def _spoly_univar_coeffs(p: SPoly) -> Optional[Tuple[TermId, List[Rational]]]:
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
        coeffs[deg] = p.terms[i].coeff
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
            and not _spoly_is_strictly_pos(arena, p)
            and not _spoly_is_strictly_pos(arena, spoly_neg(p))):
        var dg: List[TermId] = [spoly_to_term(arena, p)]
        guards = _merge_guards(guards, dg)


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
                        if len(p0.terms) <= 24:
                            var s0 = spoly_to_term(arena, p0)
                            if s0 != c0:
                                changed = True
                            new_args.append(s0)
                            guards = _merge_guards(guards, fc0.guards)
                        else:
                            new_args.append(c0)
                    else:
                        if len(fc0.num.terms) <= 24 and len(fc0.den.terms) <= 12:
                            var s0 = _rfrac_to_term(arena, fc0.num, fc0.den)
                            if s0 != c0:
                                changed = True
                            new_args.append(s0)
                            guards = _merge_guards(guards, fc0.guards)
                        else:
                            new_args.append(c0)
                else:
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
                            var mg = _merge_guards(fc0.guards, fc1.guards)
                            memo[cur] = RFrac(SPoly.from_rat(rv), one_poly.copy(), mg^)
                            continue
                for ai in range(arity):
                    var ca = arena.arg(cur, ai)
                    if ca in memo and Bool(memo[ca]):
                        ref fca = memo[ca].value()
                        if len(fca.num.terms) <= 24 and len(fca.den.terms) <= 12:
                            var sa = _rfrac_to_term(arena, fca.num, fca.den)
                            if sa != ca:
                                changed = True
                            new_args.append(sa)
                            guards = _merge_guards(guards, fca.guards)
                        else:
                            new_args.append(ca)
                    else:
                        new_args.append(ca)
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
            var g = _merge_guards(f0.guards, f1.guards)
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
            var g = _merge_guards(f0.guards, f1.guards)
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
            var canc = _cancel_common_rfrac(arena, rpn, rpd, g)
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
            var g = _merge_guards(f0.guards, f1.guards)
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
            var canc = _cancel_common_rfrac(arena, rpn, rpd, g)
            if canc[1].is_const():
                var inv_c = Rational(1) / canc[1].const_val()
                memo[cur] = RFrac(spoly_scale(canc[0], inv_c), one_poly.copy(), g^)
            elif keep_nonconst_div_atomic:
                # Quotient-preserving Horner atom (`Poly.sml:158`): keep `A / B` atomic!
                var q_term = _rfrac_to_term(arena, canc[0], canc[1])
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
            # Evaluate exponent `f1` if constant integer in [-128, 128] (handles `exp-362-60*`, `100c`, `nthrt`!).
            if not (f1.num.is_const() and f1.den.is_const()) or f1.den.const_val().sign() == 0:
                memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
                continue
            var er = f1.num.const_val() / f1.den.const_val()
            if er.denominator() != Integer(1):
                memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
                continue
            var ei: Int
            try:
                ei = Int(er.numerator())
            except:
                memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
                continue
            if ei < -4096 or ei > 4096:
                memo[cur] = RFrac(SPoly.from_atom(cur), one_poly.copy(), List[TermId]())
                continue
            var g = _merge_guards(f0.guards, f1.guards)
            if ei == 0:
                if (not f0.num.is_const()
                        and not _spoly_is_strictly_pos(arena, f0.num)
                        and not _spoly_is_strictly_pos(arena, spoly_neg(f0.num))):
                    var dg: List[TermId] = [spoly_to_term(arena, f0.num)]
                    g = _merge_guards(g, dg)
                memo[cur] = RFrac(one_poly.copy(), one_poly.copy(), g^)
            elif ei > 0:
                var pn = spoly_pow(f0.num, ei, max_terms)
                var pd = spoly_pow(f0.den, ei, max_terms)
                if not pn or not pd:
                    memo[cur] = None
                    continue
                memo[cur] = RFrac(_reduce_root_powers(arena, pn.value()), _reduce_root_powers(arena, pd.value()), g^)
            else:
                if f0.num.is_zero():
                    memo[cur] = None
                    continue
                if (not f0.num.is_const()
                        and not _spoly_is_strictly_pos(arena, f0.num)
                        and not _spoly_is_strictly_pos(arena, spoly_neg(f0.num))):
                    var dg: List[TermId] = [spoly_to_term(arena, f0.num)]
                    g = _merge_guards(g, dg)
                var pn = spoly_pow(f0.den, -ei, max_terms)
                var pd = spoly_pow(f0.num, -ei, max_terms)
                if not pn or not pd:
                    memo[cur] = None
                    continue
                var rpn = _reduce_root_powers(arena, pn.value())
                var rpd = _reduce_root_powers(arena, pd.value())
                if keep_nonconst_div_atomic and not rpd.is_const():
                    var q_term = _rfrac_to_term(arena, rpn, rpd)
                    memo[cur] = RFrac(SPoly.from_atom(q_term), one_poly.copy(), g^)
                else:
                    memo[cur] = RFrac(rpn^, rpd^, g^)

    if root in memo and Bool(memo[root]):
        return memo[root].value().copy()
    return None


def _max_special_atom(arena: TermArena, p: SPoly) -> Optional[TermId]:
    """Find the KBO-maximal special-function atom occurring in `p`."""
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
                if kbo_compare(arena, atom, cur_best) == KBO_GREATER:
                    best = atom
            else:
                best = atom
    return best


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
        while j >= 0 and _mono_lt(key.mono, c_terms[j].mono):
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
        while j >= 0 and _mono_lt(key.mono, q_terms[j].mono):
            q_terms[j + 1] = q_terms[j].copy()
            j -= 1
        q_terms[j + 1] = key^
    return (SPoly(q_terms^), SPoly(r_terms^))


def _poly_contains_atom(p: SPoly, atom: TermId) -> Bool:
    for i in range(len(p.terms)):
        if p.terms[i].mono.degree_of(atom) > 0:
            return True
    return False


def _max_special_atom_pair(arena: TermArena, a: SPoly, b: SPoly, c: SPoly, d: SPoly) -> Optional[TermId]:
    """Find the KBO-maximal special-function atom across 4 polynomials."""
    var best = _max_special_atom(arena, a)
    var candidates: List[Optional[TermId]] = [
        _max_special_atom(arena, b),
        _max_special_atom(arena, c),
        _max_special_atom(arena, d),
    ]
    for i in range(len(candidates)):
        if case .Some(cand) = candidates[i]:
            if case .Some(cur_best) = best:
                if kbo_compare(arena, cand, cur_best) == KBO_GREATER:
                    best = cand
            else:
                best = cand
    return best


def _max_div_atom(arena: TermArena, p: SPoly) -> Optional[TermId]:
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
                if kbo_compare(arena, atom, cur_best) == KBO_GREATER:
                    best = atom
            else:
                best = atom
    return best


def _try_isolate_quotient(
    mut arena: TermArena,
    sym: SymId,
    negated: Bool,
    diff_term: TermId,
) raises -> Optional[Tuple[Literal, List[TermId]]]:
    """MetiTarski `Poly.sml:60-158` quotient-preserving Horner isolation:
    when a literal has distinct quotients or a special function inside a denominator,
    isolate the KBO-maximal quotient `A / B <= R` (or `R <= A / B`) without cross-multiplying.
    """
    var rf_opt = lower_rfrac(arena, diff_term, keep_nonconst_div_atomic=True)
    if not rf_opt:
        return None
    var rf = rf_opt.take()
    if not rf.den.is_const() or rf.den.const_val().sign() == 0:
        return None
    var poly = spoly_scale(rf.num, Rational(1) / rf.den.const_val())
    var max_q = _max_div_atom(arena, poly)
    if not max_q:
        return None
    var q_atom = max_q.value()
    var lin = _extract_linear_in_atom(poly, q_atom)
    if not lin:
        return None
    var pair = lin.take()
    var c_poly = pair[0].copy()
    var rest = pair[1].copy()
    if not c_poly.is_const() or c_poly.const_val().sign() == 0 or rest.is_zero():
        return None

    # Only preserve quotient isolation when a special function is involved (avoids multiplying
    # denominators containing special functions or mixing special functions into cross-products,
    # while allowing pure-algebraic `A/B <= C/D` quotients to combine and cancel via `lower_rfrac`).
    var q_den = arena.arg(q_atom, 1)
    var beneficial = (
        arena.has_special(q_den)
        or Bool(_max_special_atom(arena, rest))
    )
    if not beneficial:
        return None

    var cv = c_poly.const_val()
    var rhs_poly = spoly_scale(spoly_neg(rest), Rational(1) / cv)
    var rhs_t = spoly_to_term(arena, rhs_poly)
    var out_lit: Literal
    if sym == SYM_EQ or cv.sign() > 0:
        out_lit = Literal(negated, arena.mk_binary(sym, q_atom, rhs_t))
    else:
        out_lit = Literal(negated, arena.mk_binary(SYM_LE, rhs_t, q_atom))
    return (out_lit, rf.guards.copy())


def _rfrac_to_term(mut arena: TermArena, num: SPoly, den: SPoly) raises -> TermId:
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


def _collect_special_atoms_sorted(arena: TermArena, a: SPoly, b: SPoly, c: SPoly, d: SPoly) -> List[TermId]:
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
    # Insertion sort KBO-descending.
    for i in range(1, len(out)):
        var key = out[i]
        var j = i - 1
        while j >= 0 and kbo_compare(arena, key, out[j]) == KBO_GREATER:
            out[j + 1] = out[j]
            j -= 1
        out[j + 1] = key
    return out^


def _try_isolate_one_special(
    mut arena: TermArena,
    sym: SymId,
    negated: Bool,
    rf_l: RFrac,
    rf_r: RFrac,
    sf: TermId,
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
        var bound_t = _rfrac_to_term(arena, spoly_scale(rest_num, Rational(1) / cv), rest_den)
        if sym == SYM_EQ or cv.sign() > 0:
            return Literal(negated, arena.mk_binary(sym, sf, bound_t))
        return Literal(negated, arena.mk_binary(SYM_LE, bound_t, sf))

    if _spoly_is_strictly_pos(arena, c):
        var new_den = spoly_mul(rest_den, c, max_terms)
        if new_den:
            var bound_t = _rfrac_to_term(arena, rest_num, new_den.value())
            return Literal(negated, arena.mk_binary(sym, sf, bound_t))

    var neg_c = spoly_neg(c)
    if _spoly_is_strictly_pos(arena, neg_c):
        var new_den = spoly_mul(rest_den, neg_c, max_terms)
        if new_den:
            var bound_t = _rfrac_to_term(arena, spoly_neg(rest_num), new_den.value())
            if sym == SYM_EQ:
                return Literal(negated, arena.mk_binary(SYM_EQ, sf, bound_t))
            return Literal(negated, arena.mk_binary(SYM_LE, bound_t, sf))

    # Indeterminate-sign factor `c`: emit `sf * c <= rhs` for product_split when `rest_den` is constant.
    if sym == SYM_LE and rest_den.is_const():
        var fac_t = spoly_to_term(arena, c)
        var rhs_t = _rfrac_to_term(arena, rest_num, rest_den)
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
) raises -> Optional[Literal]:
    """Isolate the KBO-largest linearly-isolatable special function `sf` as `sf <= R` or `R <= sf`
    without destroying an existing rational-function RHS/LHS denominator!
    """
    var cands = _collect_special_atoms_sorted(arena, rf_l.num, rf_l.den, rf_r.num, rf_r.den)
    for ci in range(len(cands)):
        var res = _try_isolate_one_special(arena, sym, negated, rf_l, rf_r, cands[ci], max_terms)
        if res:
            return res.take()
    return None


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


def _simp_rel_zero(
    mut arena: TermArena,
    lit: Literal,
    mut extra: List[Literal],
) raises -> Optional[Tuple[UInt8, Literal]]:
    """MetiTarski `Poly.sml` `simp_rel_zero`: simplify `f(t) <= 0`, `0 <= f(t)`, `f(t) = 0`."""
    from .term import (
        SYM_EXP, SYM_LN, SYM_COSH, SYM_SINH, SYM_TANH,
        SYM_ARCSIN, SYM_ARCTAN, SYM_SQRT, SYM_CBRT, SYM_ABS,
    )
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

    if rel == SYM_EQ:
        var target = rhs if lhs_zero else lhs
        if not arena.is_app(target) or Int(arena.nodes[Int(target)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(target)].sym
        var arg0 = arena.arg(target, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            return (LIT_TRUE if lit.negated else LIT_FALSE, lit.copy())
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, one)))
        if fsym == SYM_SQRT:
            # Domain guard: `sqrt(t)` is only real when `0 <= t`; emit `~(0 <= t)` so
            # negative arguments cannot be falsely simplified over R.
            extra.append(Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, zero)))
        if (fsym == SYM_ABS or fsym == SYM_ARCSIN or fsym == SYM_ARCTAN
                or fsym == SYM_SINH or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, arg0, zero)))
        return None

    # rel == SYM_LE
    if rhs_zero:
        # f(t) <= 0
        if not arena.is_app(lhs) or Int(arena.nodes[Int(lhs)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(lhs)].sym
        var arg0 = arena.arg(lhs, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            return (LIT_TRUE if lit.negated else LIT_FALSE, lit.copy())
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, one)))
        if fsym == SYM_SQRT:
            extra.append(Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, zero)))
        if (fsym == SYM_ARCSIN or fsym == SYM_ARCTAN or fsym == SYM_SINH
                or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, arg0, zero)))
        return None
    else:
        # 0 <= f(t)
        if not arena.is_app(rhs) or Int(arena.nodes[Int(rhs)].arity) != 1:
            return None
        var fsym = arena.nodes[Int(rhs)].sym
        var arg0 = arena.arg(rhs, 0)
        if fsym == SYM_EXP or fsym == SYM_COSH:
            return (LIT_FALSE if lit.negated else LIT_TRUE, lit.copy())
        if fsym == SYM_SQRT:
            if not lit.negated:
                return (LIT_TRUE, lit.copy())
            # Negated `~(0 <= sqrt(t))` is only contradictory when `0 <= t`; rewrite to `~(0 <= t)`.
            return (LIT_KEEP, Literal(True, arena.mk_binary(SYM_LE, zero, arg0)))
        if fsym == SYM_LN:
            extra.append(Literal(False, arena.mk_binary(SYM_LE, arg0, zero)))
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, one, arg0)))
        if (fsym == SYM_ARCSIN or fsym == SYM_ARCTAN or fsym == SYM_SINH
                or fsym == SYM_TANH or fsym == SYM_CBRT):
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, zero, arg0)))
        return None


def simplify_literal_arith(
    mut arena: TermArena,
    lit: Literal,
) raises -> Tuple[UInt8, Literal, List[Literal]]:
    """Simplify one literal with polynomial canonicalization, guarded fraction flattening,
    and special-function isolation.

    Returns `(status, simplified_lit, extra_guard_lits)`.
    """
    var extra = List[Literal]()
    var atom = lit.atom
    if not arena.is_app(atom):
        return (LIT_KEEP, lit.copy(), extra^)
    var sym = arena.nodes[Int(atom)].sym

    # Concrete lgen elimination: lgen(0, X, Y) <=> X <= Y; lgen(1, X, Y) <=> ~(Y <= X).
    if sym == SYM_LGEN and arena.nodes[Int(atom)].arity == 3:
        var r_term = arena.arg(atom, 0)
        if arena.is_rat(r_term):
            var rv = arena.rat_value(r_term)
            var x = arena.arg(atom, 1)
            var y = arena.arg(atom, 2)
            if rv == Rational(0):
                var le_atom = arena.mk_binary(SYM_LE, x, y)
                return simplify_literal_arith(arena, Literal(lit.negated, le_atom))
            elif rv == Rational(1):
                var le_atom = arena.mk_binary(SYM_LE, y, x)
                return simplify_literal_arith(arena, Literal(not lit.negated, le_atom))
        return (LIT_KEEP, lit.copy(), extra^)

    if sym != SYM_LE and sym != SYM_EQ:
        return (LIT_KEEP, lit.copy(), extra^)

    # Fast MetiTarski `simp_rel_zero` pass (`exp(t) <= 0`, `ln(t) = 0`, `sqrt(t) >= 0`, ...).
    var z_simp = _simp_rel_zero(arena, lit, extra)
    if case .Some(zr) = z_simp:
        if zr[0] != LIT_KEEP:
            return (zr[0], zr[1], extra^)
        var sub = simplify_literal_arith(arena, zr[1])
        for j in range(len(sub[2])):
            extra.append(sub[2][j])
        return (sub[0], sub[1], extra^)

    var lhs = arena.arg(atom, 0)
    var rhs = arena.arg(atom, 1)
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

    var diff_term = arena.mk_binary(SYM_SUB, lhs, rhs)
    # MetiTarski `Poly.sml:60-69`: quotients outrank unary special functions in Horner isolation,
    # unless one side is ALREADY an isolated bare special function (`sf <= P/Q` or `P/Q <= sf`).
    var lhs_bare_sf = _is_bare_special(arena, lhs)
    var rhs_bare_sf = _is_bare_special(arena, rhs)
    if (arena.has_div(lhs) or arena.has_div(rhs)) and not lhs_bare_sf and not rhs_bare_sf:
        var q_iso_first = _try_isolate_quotient(arena, sym, lit.negated, diff_term)
        if case .Some(qres) = q_iso_first:
            if not already_single_quo:
                for i in range(len(qres[1])):
                    extra.append(Literal(False, arena.mk_binary(SYM_EQ, qres[1][i], zero)))
            return (LIT_KEEP, qres[0], extra^)

    # Next try rational-preserving special-function isolation on `lhs` and `rhs` separately
    # so `sf <= P/Q` and `P/Q <= sf` keep `sf` isolated without multiplying by `Q`!
    var rf_l_opt = lower_rfrac(arena, lhs)
    var rf_r_opt = lower_rfrac(arena, rhs)
    if Bool(rf_l_opt) and Bool(rf_r_opt):
        var rf_l = rf_l_opt.take()
        var rf_r = rf_r_opt.take()
        var iso = _try_isolate_special(arena, sym, lit.negated, rf_l, rf_r)
        if case .Some(iso_lit) = iso:
            if not already_single_quo:
                var merged_g = _merge_guards(rf_l.guards, rf_r.guards)
                for i in range(len(merged_g)):
                    extra.append(Literal(False, arena.mk_binary(SYM_EQ, merged_g[i], zero)))
            var z2 = _simp_rel_zero(arena, iso_lit, extra)
            if case .Some(zr2) = z2:
                if zr2[0] != LIT_KEEP:
                    return (zr2[0], zr2[1], extra^)
                var sub2 = simplify_literal_arith(arena, zr2[1])
                for j in range(len(sub2[2])):
                    extra.append(sub2[2][j])
                return (sub2[0], sub2[1], extra^)
            return (LIT_KEEP, iso_lit, extra^)

    # Fallback quotient-preserving isolation when `lhs` or `rhs` was a bare special function.
    if (arena.has_div(lhs) or arena.has_div(rhs)) and (lhs_bare_sf or rhs_bare_sf):
        var q_iso = _try_isolate_quotient(arena, sym, lit.negated, diff_term)
        if case .Some(qres) = q_iso:
            if not already_single_quo:
                for i in range(len(qres[1])):
                    extra.append(Literal(False, arena.mk_binary(SYM_EQ, qres[1][i], zero)))
            return (LIT_KEEP, qres[0], extra^)

    var rf_opt = lower_rfrac(arena, diff_term)
    if not rf_opt:
        return (LIT_KEEP, lit.copy(), extra^)
    var rf = rf_opt.take()

    # Clear constant, strictly definite, or (under Scalar guard `den = 0`) semidefinite / SYM_EQ denominator!
    var cleared_poly: Optional[SPoly] = None
    if rf.den.is_const():
        var dv = rf.den.const_val()
        if dv.sign() == 0:
            return (LIT_KEEP, lit.copy(), extra^)
        # Exact identity for any nonzero rational dv: num / dv == num * (1 / dv).
        cleared_poly = spoly_scale(rf.num, Rational(1) / dv)
    elif _spoly_is_strictly_pos(arena, rf.den):
        cleared_poly = rf.num.copy()
    else:
        # Check negative-definite denominator: num / den <= 0  <=>  -num <= 0.
        var neg_den = spoly_neg(rf.den)
        if _spoly_is_strictly_pos(arena, neg_den):
            cleared_poly = spoly_neg(rf.num)
        elif _spoly_is_nonneg(arena, rf.den):
            cleared_poly = rf.num.copy()
        elif _spoly_is_nonneg(arena, neg_den):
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
        var poly = _strip_strictly_pos_factors(arena, poly_raw)
        if poly.is_const():
            var cv = poly.const_val()
            var holds: Bool
            if sym == SYM_LE:
                holds = (cv.sign() <= 0)
            else:
                holds = (cv.sign() == 0)
            if lit.negated:
                holds = not holds
            return (LIT_TRUE if holds else LIT_FALSE, lit.copy(), extra^)

        # Exact sign-definite / semidefinite polynomial evaluation (`exp(1)^4 > 0`, `-X^4*exp(1) <= 0`, ...).
        if _spoly_is_strictly_pos(arena, poly):
            # poly > 0 everywhere => `poly <= 0` and `poly = 0` are both FALSE.
            var holds = lit.negated
            return (LIT_TRUE if holds else LIT_FALSE, lit.copy(), extra^)
        var neg_poly = spoly_neg(poly)
        if _spoly_is_strictly_pos(arena, neg_poly):
            # poly < 0 everywhere => `poly <= 0` is TRUE, `poly = 0` is FALSE.
            var holds = (sym == SYM_LE)
            if lit.negated:
                holds = not holds
            return (LIT_TRUE if holds else LIT_FALSE, lit.copy(), extra^)
        if sym == SYM_LE and _spoly_is_nonneg(arena, neg_poly):
            # poly <= 0 everywhere => `poly <= 0` is TRUE!
            var holds = not lit.negated
            return (LIT_TRUE if holds else LIT_FALSE, lit.copy(), extra^)

        if sym == SYM_EQ:
            var max_sf_eq = _max_special_atom(arena, poly)
            if case .Some(sf) = max_sf_eq:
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
                                    if zres[0] != LIT_KEEP:
                                        return (zres[0], zres[1], extra^)
                                    var sub = simplify_literal_arith(arena, zres[1])
                                    for j in range(len(sub[2])):
                                        extra.append(sub[2][j])
                                    return (sub[0], sub[1], extra^)
                            return (LIT_KEEP, cand, extra^)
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
                    return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, sk_atom.value(), rhs_r)), extra^)
            var normed = _normalize_coeff_scale(poly)
            var nt = spoly_to_term(arena, normed)
            return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_EQ, nt, zero)), extra^)

        # SYM_LE: attempt special-function isolation for KBO-maximal special function!
        var max_sf = _max_special_atom(arena, poly)
        if case .Some(sf) = max_sf:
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
                                if zres[0] != LIT_KEEP:
                                    return (zres[0], zres[1], extra^)
                                var sub = simplify_literal_arith(arena, zres[1])
                                for j in range(len(sub[2])):
                                    extra.append(sub[2][j])
                                return (sub[0], sub[1], extra^)
                        return (LIT_KEEP, cand, extra^)
                else:
                    # Non-constant factor: keep `sf * factor <= -rest` for product_split!
                    var fac_t = spoly_to_term(arena, c_poly)
                    var rhs_t = spoly_to_term(arena, spoly_neg(rest))
                    var prod_t = arena.mk_binary(SYM_MUL, sf, fac_t)
                    return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, prod_t, rhs_t)), extra^)
            else:
                # Degree >= 2 in `sf`: Horner extraction `sf * Q <= -R` for product_split!
                var horner = _extract_horner_in_atom(poly, sf)
                if case .Some(hpair) = horner:
                    var fac_t = spoly_to_term(arena, hpair[0])
                    var rhs_t = spoly_to_term(arena, spoly_neg(hpair[1]))
                    var prod_t = arena.mk_binary(SYM_MUL, sf, fac_t)
                    return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, prod_t, rhs_t)), extra^)

        # Pure algebraic or nonlinear special-function inequality: canonicalize `normed <= 0`.
        var normed = _normalize_coeff_scale(poly)
        var nt = spoly_to_term(arena, normed)
        return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(SYM_LE, nt, zero)), extra^)

    # Non-constant denominator remains: flatten into single quotient `num / den <= 0` (or `= 0`).
    if not already_single_quo:
        for i in range(len(rf.guards)):
            extra.append(Literal(False, arena.mk_binary(SYM_EQ, rf.guards[i], zero)))
    var num_t = spoly_to_term(arena, rf.num)
    var den_t = spoly_to_term(arena, rf.den)
    var quo_t = arena.mk_binary(SYM_DIV, num_t, den_t)
    return (LIT_KEEP, Literal(lit.negated, arena.mk_binary(sym, quo_t, zero)), extra^)


def is_arith_tautology(arena: TermArena, lits: List[Literal]) -> Bool:
    """Fast sign-based arithmetic tautology deletion (MetiTarski 2.4 §4.4).

    Detects e.g. `X <= 0 | 0 <= X`, `X <= 0 | Y <= 0 | ~(X*Y <= 0)`, `~(exp(t) <= 0)`.
    """
    var zero_id: Optional[TermId] = None
    for i in range(len(arena.nodes)):
        if arena.nodes[i].kind == KIND_RAT and arena.rationals[Int(arena.nodes[i].data)].sign() == 0:
            zero_id = TermId(i)
            break
    if not zero_id:
        return False
    var zero = zero_id.value()

    # Collect known positive/nonneg terms from negated literals (`t <= 0` in clause => assume `t > 0`
    # when testing whether another literal is forced true!).
    var pos_terms = Dict[TermId, Bool]()
    var neg_terms = Dict[TermId, Bool]()
    for i in range(len(lits)):
        ref lit = lits[i]
        if not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        var a = arena.arg(lit.atom, 0)
        var b = arena.arg(lit.atom, 1)
        # In a clause `L1 | L2`: to test tautology, assume `~L1`.
        if not lit.negated:
            if b == zero:
                # L is `a <= 0`, so ~L is `a > 0`.
                pos_terms[a] = True
            elif a == zero:
                # L is `0 <= b`, so ~L is `b < 0`.
                neg_terms[b] = True

    for i in range(len(lits)):
        ref lit = lits[i]
        if not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        var a = arena.arg(lit.atom, 0)
        var b = arena.arg(lit.atom, 1)
        # `a <= 0 | 0 <= a` (i.e. a in pos_terms and literal is `0 <= a`).
        if not lit.negated and a == zero and b in pos_terms:
            return True
        if not lit.negated and b == zero and a in neg_terms:
            return True
        # `~(t <= 0)` (i.e. `t > 0`): check if `t` is provably positive from signs!
        if lit.negated and b == zero:
            if _is_known_positive(arena, a, pos_terms, neg_terms):
                return True
        # `0 <= t`: check if `t` is provably non-negative!
        if not lit.negated and a == zero:
            if _is_known_nonneg(arena, b, pos_terms, neg_terms):
                return True
    return False


def _is_known_positive(
    arena: TermArena,
    tid: TermId,
    pos_terms: Dict[TermId, Bool],
    neg_terms: Dict[TermId, Bool],
) -> Bool:
    if tid in pos_terms:
        return True
    if arena.is_rat(tid):
        return arena.rat_value(tid).sign() > 0
    if not arena.is_app(tid):
        return False
    var sym = arena.nodes[Int(tid)].sym
    if sym == SYM_EXP or sym == SYM_COSH:
        return True
    if sym == SYM_MUL and arena.nodes[Int(tid)].arity == 2:
        var a = arena.arg(tid, 0)
        var b = arena.arg(tid, 1)
        if _is_known_positive(arena, a, pos_terms, neg_terms) and _is_known_positive(arena, b, pos_terms, neg_terms):
            return True
        if (a in neg_terms) and (b in neg_terms):
            return True
    return False


def _is_known_nonneg(
    arena: TermArena,
    tid: TermId,
    pos_terms: Dict[TermId, Bool],
    neg_terms: Dict[TermId, Bool],
) -> Bool:
    if _is_known_positive(arena, tid, pos_terms, neg_terms):
        return True
    if arena.is_rat(tid):
        return arena.rat_value(tid).sign() >= 0
    if not arena.is_app(tid):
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
    for i in range(len(lits)):
        ref lit = lits[i]
        if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_LE:
            continue
        if Int(arena.nodes[Int(lit.atom)].size) > 120:
            continue
        var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
        var rf_opt = lower_rfrac(arena, diff, max_terms=64)
        if not rf_opt:
            continue
        var rf = rf_opt.take()
        if rf.den.is_const() and rf.den.const_val().sign() != 0 and not rf.num.is_zero():
            le_keys[_spoly_canon_scale_key(arena, rf.num)] = True
    if len(le_keys) == 0:
        return lits.copy()

    var out = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        ref lit = lits[i]
        var drop = False
        if (not lit.negated and arena.is_app(lit.atom)
                and arena.nodes[Int(lit.atom)].sym == SYM_EQ
                and Int(arena.nodes[Int(lit.atom)].size) <= 120):
            var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
            var rf_opt = lower_rfrac(arena, diff, max_terms=64)
            if rf_opt:
                var rf = rf_opt.take()
                if rf.den.is_const() and rf.den.const_val().sign() != 0 and not rf.num.is_zero():
                    var ek = _spoly_canon_scale_key(arena, rf.num)
                    if ek in le_keys:
                        drop = True
        if not drop:
            out.append(lit)
    return out^


def simplify_clause_arith(
    mut arena: TermArena,
    lits: List[Literal],
) raises -> Optional[List[Literal]]:
    """Apply `simplify_literal_arith` to every literal in `lits`.

    Returns `None` if the clause is simplified to a tautology; otherwise returns the cleaned,
    sorted, deduplicated literal list (empty list = contradiction `$false`!).
    """
    var out = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        var res = simplify_literal_arith(arena, lits[i])
        var status = res[0]
        if status == LIT_TRUE:
            return None
        elif status == LIT_KEEP:
            out.append(res[1])
        # Canonicalize every emitted Scalar-safe denominator guard literal as well!
        for j in range(len(res[2])):
            var gres = simplify_literal_arith(arena, res[2][j])
            if gres[0] == LIT_TRUE:
                return None
            elif gres[0] == LIT_KEEP:
                out.append(gres[1])
    var cleaned = sort_and_dedup_lits(out^)
    if cleaned[1]:
        return None
    if is_arith_tautology(arena, cleaned[0]):
        return None
    var pruned = _drop_subsumed_zero_eqs(arena, cleaned[0])
    return pruned^


def _is_elem_prod(arena: TermArena, tid: TermId) -> Bool:
    """MetiTarski `Active.sml:25-27` `is_elem_prod`: `f(t) * u` where `f(t)` is special and `u` is non-constant."""
    if not arena.is_app(tid) or arena.nodes[Int(tid)].sym != SYM_MUL or arena.nodes[Int(tid)].arity != 2:
        return False
    var f = arena.arg(tid, 0)
    var u = arena.arg(tid, 1)
    return (
        arena.is_app(f)
        and is_special_sym(arena.nodes[Int(f)].sym, Int(arena.nodes[Int(f)].arity))
        and not arena.is_rat(u)
    )


def _lit_index_in(idx: Int, allowed: List[Int]) -> Bool:
    for i in range(len(allowed)):
        if allowed[i] == idx:
            return True
    return False


def _has_skolem_const(arena: TermArena, tid: TermId) -> Bool:
    """True iff `tid` contains at least one 0-ary Skolem constant (`Active.sml:117`)."""
    var stack: List[TermId] = [tid]
    while len(stack) > 0:
        var cur = stack.pop()
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            if Int(node.arity) == 0 and arena.is_skolem_sym(node.sym):
                return True
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append(arena.arg_pool[start + i])
    return False


def product_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
) raises -> List[List[Literal]]:
    """MetiTarski product-splitting rule (`Active.sml:51-108` `quotient_split_clause`):
    inspects `largestLiterals` (when `only_maximal=True`); if a literal has `(f(t) * u) <= v`
    or `v <= (f(t) * u)`, returns 3 sign-case clauses:
      1. `f(t) <= v / u | u <= 0 | C`
      2. `v / u <= f(t) | 0 <= u | C`
      3. `0 <= v | ~(u <= 0) | ~(0 <= u) | C`   (i.e. `u = 0 => 0 <= v`)
    """
    var out = List[List[Literal]]()
    var max_idxs = select_maximal_literals(arena, lits) if only_maximal else List[Int]()
    var target_idx = -1
    var best_atom: TermId = 0
    for i in range(len(lits)):
        if only_maximal and not _lit_index_in(i, max_idxs):
            continue
        var atom = lits[i].atom
        if not arena.is_app(atom) or arena.nodes[Int(atom)].sym != SYM_LE:
            continue
        var lhs = arena.arg(atom, 0)
        var rhs = arena.arg(atom, 1)
        if _is_elem_prod(arena, lhs) or _is_elem_prod(arena, rhs):
            if target_idx < 0 or kbo_compare(arena, atom, best_atom) == KBO_GREATER:
                target_idx = i
                best_atom = atom
    if target_idx < 0:
        return out^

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

    # Branch 3: u = 0  ->  0 <= v (with polarity `pol`) | ~(u <= 0) | ~(0 <= u) | rest
    var b3 = rest.copy()
    b3.append(Literal(pol, arena.mk_binary(SYM_LE, zero, v)))
    b3.append(Literal(True, arena.mk_binary(SYM_LE, u, zero)))
    b3.append(Literal(True, arena.mk_binary(SYM_LE, zero, u)))
    out.append(b3^)

    return out^


def _is_bare_special(arena: TermArena, tid: TermId) -> Bool:
    return (
        arena.is_app(tid)
        and is_special_sym(arena.nodes[Int(tid)].sym, Int(arena.nodes[Int(tid)].arity))
    )


def quotient_zero_split_clause(mut arena: TermArena, lits: List[Literal]) raises -> List[List[Literal]]:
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
        if target_idx < 0 or kbo_compare(arena, atom, best_atom) == KBO_GREATER:
            target_idx = i
            split_left_side = choose_left
            best_atom = atom
    if target_idx < 0:
        return out^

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

    return out^


def _has_piecewise_sym(arena: TermArena, tid: TermId) -> Bool:
    from .term import SYM_ABS, SYM_MIN, SYM_MAX
    var stack: List[TermId] = [tid]
    while len(stack) > 0:
        var cur = stack.pop()
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            if node.sym == SYM_ABS or node.sym == SYM_MIN or node.sym == SYM_MAX:
                return True
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append(arena.arg_pool[start + i])
    return False


def equals_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
    require_skolem: Bool = True,
) -> List[List[Literal]]:
    """MetiTarski `Active.sml:117-143` `equals_split_clause`: split a maximal ground positive
    non-algebraic equality `t = u | C` (containing a Skolem constant when `require_skolem=True`)
    into `t <= u | C` and `u <= t | C`.
    """
    var out = List[List[Literal]]()
    var max_idxs = select_maximal_literals(arena, lits) if only_maximal else List[Int]()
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
        if require_skolem and not _has_skolem_const(arena, lit.atom):
            continue
        if not arena.has_special(lit.atom) and not arena.has_div(lit.atom):
            continue
        # Don't split definitional `abs(...) = ...` or `min/max(...) = ...` before paramodulation.
        if _has_piecewise_sym(arena, lit.atom):
            continue
        if target_idx < 0 or kbo_compare(arena, lit.atom, best_atom) == KBO_GREATER:
            target_idx = i
            best_atom = lit.atom
    if target_idx < 0:
        return out^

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
    return out^


def _collect_mul_factors(mut arena: TermArena, root: TermId) raises -> List[TermId]:
    """Iteratively flatten `a * b`, `-a`, and `a^k` (small integer `k >= 2`) into multiplicative factors."""
    var out = List[TermId]()
    var stack: List[TermId] = [root]
    while len(stack) > 0:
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


def square_split_clause(
    mut arena: TermArena,
    lits: List[Literal],
    only_maximal: Bool = True,
) raises -> List[List[Literal]]:
    """MetiTarski `Active.sml:145-241` `square_split_clause`:
      - inspects `largestLiterals` (when `only_maximal=True`)
      - `t^2 * u <= 0 | C` -> `t = 0 | u <= 0 | C`  (and symmetric `0 <= t^2 * u`, and negated splits)
      - `t * u = 0 | C`    -> `t = 0 | u = 0 | C`   (and `t^2 = 0 | C` -> `t = 0 | C`)
      - `~(t * u = 0) | C` -> `~(t = 0) | C` and `~(u = 0) | C`
    """
    var out = List[List[Literal]]()
    var max_idxs = select_maximal_literals(arena, lits) if only_maximal else List[Int]()
    var zero = arena.mk_int(0)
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

        var rest = List[Literal](capacity=len(lits) - 1)
        for k in range(len(lits)):
            if k != idx:
                rest.append(lits[k])

        if rel == SYM_EQ:
            var sq = _find_non_alg_square(arena, expr)
            if case .Some(pair) = sq:
                var x = pair[0]
                var y = pair[1]
                var y_one = arena.is_rat(y) and arena.rat_value(y) == Rational(1)
                if not lit.negated:
                    var b = rest.copy()
                    b.append(Literal(False, arena.mk_binary(SYM_EQ, x, zero)))
                    if not y_one:
                        b.append(Literal(False, arena.mk_binary(SYM_EQ, y, zero)))
                    out.append(b^)
                    return out^
                else:
                    var b1 = rest.copy()
                    b1.append(Literal(True, arena.mk_binary(SYM_EQ, x, zero)))
                    out.append(b1^)
                    if not y_one:
                        var b2 = rest.copy()
                        b2.append(Literal(True, arena.mk_binary(SYM_EQ, y, zero)))
                        out.append(b2^)
                    return out^
            if arena.is_app(expr) and arena.nodes[Int(expr)].sym == SYM_MUL and Int(arena.nodes[Int(expr)].arity) == 2:
                var f0 = arena.arg(expr, 0)
                var f1 = arena.arg(expr, 1)
                if not lit.negated:
                    var b = rest.copy()
                    b.append(Literal(False, arena.mk_binary(SYM_EQ, f0, zero)))
                    if f1 != f0:
                        b.append(Literal(False, arena.mk_binary(SYM_EQ, f1, zero)))
                    out.append(b^)
                    return out^
                else:
                    var b1 = rest.copy()
                    b1.append(Literal(True, arena.mk_binary(SYM_EQ, f0, zero)))
                    out.append(b1^)
                    if f1 != f0:
                        var b2 = rest.copy()
                        b2.append(Literal(True, arena.mk_binary(SYM_EQ, f1, zero)))
                        out.append(b2^)
                    return out^
        else:
            # rel == SYM_LE
            var sq = _find_non_alg_square(arena, expr)
            if case .Some(pair) = sq:
                var x = pair[0]
                var y = pair[1]
                var y_le = arena.mk_binary(SYM_LE, zero, y) if t_zero else arena.mk_binary(SYM_LE, y, zero)
                if not lit.negated:
                    var b = rest.copy()
                    b.append(Literal(False, arena.mk_binary(SYM_EQ, x, zero)))
                    b.append(Literal(False, y_le))
                    out.append(b^)
                    return out^
                else:
                    var b1 = rest.copy()
                    b1.append(Literal(True, arena.mk_binary(SYM_EQ, x, zero)))
                    out.append(b1^)
                    var b2 = rest.copy()
                    b2.append(Literal(True, y_le))
                    out.append(b2^)
                    return out^
    return out^
