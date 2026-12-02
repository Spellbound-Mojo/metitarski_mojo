"""Extended Knuth-Bendix Ordering (Ludwig & Waldmann, LPAR 2007) with subterm coefficients
and unsigned maximal literal selection (ported from MetiTarski 2.4 `KnuthBendixOrder.sml`).
"""

from std.collections import Dict
from .term import (
    TermArena, TermId, VarId, SymId, Subst,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    is_special_sym,
)
from .clause import Literal


comptime KBO_LESS: Int = -1
comptime KBO_EQUAL: Int = 0
comptime KBO_GREATER: Int = 1
comptime KBO_INCOMPARABLE: Int = 2


def sym_weight(arena: TermArena, sym: SymId, arity: Int = 1) -> Int:
    """MetiTarski 2.4 non-uniform KBO symbol weights (`KnuthBendixOrder.sml`).

    Note: Polynomial integer powers `X^k` use algebraic weight `5` so rational/Taylor bounds
    never outweigh special functions; user-defined special functions (`pow`, `cosec`, `j0`, ...)
    get proper dominance weights when `arity > 0`.
    """
    if arity == 0:
        return 5
    if sym == SYM_ARCCOS:
        return 5500
    if sym == SYM_ARCSIN:
        return 5000
    if sym == SYM_SIN or sym == SYM_COS or sym == SYM_TAN:
        return 3500
    if sym == SYM_LOG:
        return 3000
    if (sym == SYM_LN or sym == SYM_EXP or sym == SYM_SQRT or sym == SYM_CBRT
            or sym == SYM_NTHRT or sym == SYM_ARCTAN or sym == SYM_SINH
            or sym == SYM_COSH or sym == SYM_TANH):
        return 2500
    if sym == SYM_ABS or sym == SYM_MIN or sym == SYM_MAX:
        return 2000
    if sym == SYM_DIV:
        return 175
    if is_special_sym(sym, arity):
        var name = arena.sym_names[Int(sym)]
        if name == "pow":
            return 5500
        if name == "cosec" or name == "sec" or name == "cot":
            return 4000
        if name.startswith("j") and name.byte_length() <= 3:
            return 3500
        return 2500
    return 5


def sym_subterm_coeff(arena: TermArena, sym: SymId, arity: Int = 1) -> Int:
    """MetiTarski 2.4 Ludwig-Waldmann subterm coefficients (`KnuthBendixOrder.sml`).

    Exact hierarchy: `pow` (10000) > user fns (1000) > `arcsin`/`arccos` (200, dominates `sqrt`)
    > standard special fns (100) > `abs`/`/`/algebraic ops (1).
    """
    if arity == 0:
        return 1
    if sym == SYM_ARCSIN or sym == SYM_ARCCOS:
        return 200
    if (sym == SYM_LN or sym == SYM_LOG or sym == SYM_EXP
            or sym == SYM_SIN or sym == SYM_COS or sym == SYM_TAN
            or sym == SYM_ARCTAN or sym == SYM_SINH or sym == SYM_COSH
            or sym == SYM_TANH or sym == SYM_SQRT or sym == SYM_CBRT
            or sym == SYM_NTHRT):
        return 100
    if is_special_sym(sym, arity):
        var name = arena.sym_names[Int(sym)]
        if name == "pow":
            return 10000
        if name == "cosec" or name == "sec" or name == "cot":
            return 200
        if name.startswith("j") and name.byte_length() <= 3:
            return 100
        return 1000
    return 1


def sym_precedence(arena: TermArena, a: SymId, b: SymId) -> Int:
    """Total symbol precedence: special functions > div > algebraic ops > Skolems > constants."""
    if a == b:
        return 0
    var ar_a = 0 if arena.is_skolem_sym(a) else 1
    var ar_b = 0 if arena.is_skolem_sym(b) else 1
    var wa = sym_weight(arena, a, ar_a)
    var wb = sym_weight(arena, b, ar_b)
    if wa != wb:
        return 1 if wa > wb else -1
    var sa = arena.is_skolem_sym(a)
    var sb = arena.is_skolem_sym(b)
    if sa != sb:
        return 1 if sa else -1
    return 1 if a > b else -1


def _kbo_stats(
    arena: TermArena,
    tid: TermId,
    mut var_coeffs: Dict[VarId, Int],
    sign: Int,
) -> Int:
    """Compute weighted term weight and accumulate signed variable coefficients iteratively."""
    var total_weight = 0
    # Stack entries: (TermId, multiplier)
    var stack: List[Tuple[TermId, Int]] = [(tid, 1)]
    while len(stack) > 0:
        var top = stack.pop()
        var cur = top[0]
        var mult = top[1]
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_VAR:
            total_weight += mult  # variable base weight = 1
            var prev = var_coeffs.get(node.data).or_else(0)
            var_coeffs[node.data] = prev + sign * mult
        elif node.kind == KIND_RAT:
            total_weight += mult  # rational constant weight = 1
        else:
            var ar = Int(node.arity)
            var w = sym_weight(arena, node.sym, ar)
            total_weight += mult * w
            var sc = sym_subterm_coeff(arena, node.sym, ar)
            var child_mult = mult * sc
            if child_mult > 1_000_000:
                child_mult = 1_000_000
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append((arena.arg_pool[start + i], child_mult))
    return total_weight


def kbo_compare(arena: TermArena, t1: TermId, t2: TermId) -> Int:
    """Iterative extended KBO comparison with subterm coefficients.

    Returns `KBO_LESS` (-1), `KBO_EQUAL` (0), `KBO_GREATER` (1), or `KBO_INCOMPARABLE` (2).
    """
    var stack: List[Tuple[TermId, TermId]] = [(t1, t2)]
    while len(stack) > 0:
        var pair = stack.pop()
        var a = pair[0]
        var b = pair[1]
        if a == b:
            continue
        var ka = arena.nodes[Int(a)].kind
        var kb = arena.nodes[Int(b)].kind
        # Variable checks: a > v iff v occurs in a.
        if ka == KIND_VAR and kb == KIND_VAR:
            return KBO_INCOMPARABLE
        if ka == KIND_VAR:
            var empty = Subst()
            if arena.occurs(arena.nodes[Int(a)].data, b, empty):
                return KBO_LESS
            return KBO_INCOMPARABLE
        if kb == KIND_VAR:
            var empty = Subst()
            if arena.occurs(arena.nodes[Int(b)].data, a, empty):
                return KBO_GREATER
            return KBO_INCOMPARABLE

        var coeffs = Dict[VarId, Int]()
        var wa = _kbo_stats(arena, a, coeffs, 1)
        var wb = _kbo_stats(arena, b, coeffs, -1)

        var can_gt = True
        var can_lt = True
        for entry in coeffs.items():
            var diff = entry.value
            if diff < 0:
                can_gt = False
            elif diff > 0:
                can_lt = False

        if wa > wb:
            return KBO_GREATER if can_gt else KBO_INCOMPARABLE
        if wa < wb:
            return KBO_LESS if can_lt else KBO_INCOMPARABLE

        # Equal weight: compare heads / rationals.
        if ka == KIND_RAT and kb == KIND_RAT:
            var ra = arena.rat_value(a)
            var rb = arena.rat_value(b)
            if ra == rb:
                continue
            try:
                return KBO_GREATER if ra > rb else KBO_LESS
            except:
                return KBO_GREATER if a > b else KBO_LESS
        if ka == KIND_RAT:
            return KBO_LESS if can_lt else KBO_INCOMPARABLE
        if kb == KIND_RAT:
            return KBO_GREATER if can_gt else KBO_INCOMPARABLE

        ref na = arena.nodes[Int(a)]
        ref nb = arena.nodes[Int(b)]
        var pcmp = sym_precedence(arena, na.sym, nb.sym)
        if pcmp > 0:
            return KBO_GREATER if can_gt else KBO_INCOMPARABLE
        if pcmp < 0:
            return KBO_LESS if can_lt else KBO_INCOMPARABLE
        if na.arity != nb.arity:
            if na.arity > nb.arity:
                return KBO_GREATER if can_gt else KBO_INCOMPARABLE
            return KBO_LESS if can_lt else KBO_INCOMPARABLE

        # Same head & arity: lexicographic comparison on first differing child.
        var sa = Int(na.data)
        var sb = Int(nb.data)
        var pushed = False
        for i in range(Int(na.arity)):
            var ca = arena.arg_pool[sa + i]
            var cb = arena.arg_pool[sb + i]
            if ca != cb:
                stack.append((ca, cb))
                pushed = True
                break
        if not pushed:
            continue
    return KBO_EQUAL


def select_maximal_literals(arena: TermArena, lits: List[Literal]) -> List[Int]:
    """Unsigned maximal literal selection (MetiTarski 2.4 `Clause.sml:180-183`).

    Ignores ground algebraic literals unless ALL literals in the clause are algebraic;
    among the remaining candidate literals, returns indices of KBO-maximal literals.
    """
    var n = len(lits)
    var selected = List[Int]()
    if n == 0:
        return selected^
    if n == 1:
        selected.append(0)
        return selected^
    var has_non_alg = False
    for i in range(n):
        if not lits[i].is_algebraic(arena):
            has_non_alg = True
            break
    var cands = List[Int](capacity=n)
    for i in range(n):
        if not has_non_alg or not lits[i].is_algebraic(arena):
            cands.append(i)
    if len(cands) == 1:
        selected.append(cands[0])
        return selected^
    for ci in range(len(cands)):
        var i = cands[ci]
        var dominated = False
        for cj in range(len(cands)):
            if ci == cj:
                continue
            var j = cands[cj]
            var cmp = kbo_compare(arena, lits[j].atom, lits[i].atom)
            if cmp == KBO_GREATER:
                dominated = True
                break
        if not dominated:
            selected.append(i)
    if len(selected) == 0:
        selected.append(cands[0])
    return selected^
