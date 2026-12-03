"""Extended Knuth-Bendix Ordering (Ludwig & Waldmann, LPAR 2007) with subterm coefficients
and unsigned maximal literal selection (ported faithfully from MetiTarski 2.4
`KnuthBendixOrder.sml` and `Clause.sml:159-194`).
"""

from std.collections import Dict
from apn_mojo import Integer, Rational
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
comptime _KBO_FAST_MULT_CAP: Int = 1_000_000_000_000  # 10^12; switch to exact Integer above this


def _is_bessel_j(name: String) -> Bool:
    """Match MetiTarski 2.4 Bessel functions `j0`..`j10` (`KnuthBendixOrder.sml:63-73`)."""
    return (
        name == "j0" or name == "j1" or name == "j2" or name == "j3"
        or name == "j4" or name == "j5" or name == "j6" or name == "j7"
        or name == "j8" or name == "j9" or name == "j10"
    )


def sym_weight(arena: TermArena, sym: SymId, arity: Int = 1) -> Int:
    """MetiTarski 2.4 non-uniform KBO symbol weights (`KnuthBendixOrder.sml:43-91`).

    Weights:
    - `pow`, `arccos`: 5500 (`arccos` sits above `wt(pi/2 - arcsin(X))` ~ 5392 so `arccos.ax`
      is directly KBO-selectable; Original uses 5000 and relies on backward-chaining `arcsin`)
    - `arcsin`: 5000
    - `sin`, `cos`, `tan`, `j0`..`j10`: 3500
    - `log`: 3000
    - `ln`, `exp`, `sinh`, `cosh`, `tanh`, `arctan`, `sqrt`, `cbrt`, `nthrt`: 2500
    - `abs`: 2000
    - `/`: 175
    - Constants (`arity == 0`), algebraic ops, `min`, `max`, predicates, and unknown/user
      functions: 5 (user functions dominate via `subterm_coeff = 1000`).
    """
    if arity == 0:
        return 5
    # `arccos.ax` defines `arccos(X)` via `pi/2 - arcsin(X)` (analogous to `log = 3000 > ln = 2500`),
    # so `arccos` needs weight > `wt(pi/2 - arcsin(X))` (~5392) for `arccos.ax` to be KBO-selectable.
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
    if sym == SYM_ABS:
        return 2000
    if sym == SYM_DIV:
        return 175
    if sym == SYM_MIN or sym == SYM_MAX:
        return 5
    if is_special_sym(sym, arity):
        var name = arena.sym_names[Int(sym)]
        if name == "pow":
            return 5500
        if _is_bessel_j(name):
            return 3500
        return 5
    return 5


def sym_subterm_coeff(arena: TermArena, sym: SymId, arity: Int = 1) -> Int:
    """MetiTarski 2.4 Ludwig-Waldmann subterm coefficients (`KnuthBendixOrder.sml:98-146`).

    Exact hierarchy: `pow` (10000) > unknown/user functions (1000) > `arcsin`/`arccos` (200)
    > standard special fns & `j0`..`j10` (100) > `/`, `*`, `+`, `-`, `abs`, `min`, `max`, `^`,
    `<=`, `lgen`, `interval`, `=` (1).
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
    if (sym == SYM_ADD or sym == SYM_SUB or sym == SYM_MUL or sym == SYM_DIV
            or sym == SYM_NEG or sym == SYM_POW or sym == SYM_ABS
            or sym == SYM_MIN or sym == SYM_MAX or sym == SYM_LE
            or sym == SYM_EQ or sym == SYM_LGEN):
        return 1
    if is_special_sym(sym, arity):
        var name = arena.sym_names[Int(sym)]
        if name == "pow":
            return 10000
        if _is_bessel_j(name):
            return 100
        if name == "interval":
            return 1
        return 1000
    return 1


def sym_precedence(
    arena: TermArena,
    a: SymId,
    b: SymId,
    arity_a: Int = -1,
    arity_b: Int = -1,
) -> Int:
    """MetiTarski 2.4 `arityPrecedence` (`KnuthBendixOrder.sml:150-155`):
    compare arity first, then symbol name alphabetically (`Name.compare`).
    """
    if a == b and arity_a == arity_b:
        return 0
    if arity_a >= 0 and arity_b >= 0 and arity_a != arity_b:
        return 1 if arity_a > arity_b else -1
    var na = arena.sym_names[Int(a)]
    var nb = arena.sym_names[Int(b)]
    if na == nb:
        return 0
    return 1 if na > nb else -1


def _kbo_topo_order(arena: TermArena, root: TermId) -> List[TermId]:
    """Iterative postorder DAG traversal: every parent appears AFTER all of its children."""
    var topo = List[TermId]()
    var seen = Dict[TermId, Bool]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var vis = item[1]
        if vis:
            topo.append(cur)
            continue
        if cur in seen:
            continue
        seen[cur] = True
        work.append((cur, True))
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            var ar = Int(node.arity)
            var start = Int(node.data)
            for i in range(ar - 1, -1, -1):
                var child = arena.arg_pool[start + i]
                if child not in seen:
                    work.append((child, False))
    return topo^


def _kbo_stats_fast(
    arena: TermArena,
    tid: TermId,
    mut var_coeffs: Dict[VarId, Int],
    sign: Int,
) -> Tuple[Int, Bool]:
    """DAG-linear `Int` weighted term weight and signed variable coefficients.

    Uses reverse-topological multiplicity accumulation (`O(V + E)` even on exponentially
    shared hash-consed DAGs). Returns `(total_weight, overflowed)`; when `overflowed == True`,
    caller falls back to exact arbitrary-precision `_kbo_stats_exact`.
    """
    var topo = _kbo_topo_order(arena, tid)
    var node_mult = Dict[TermId, Int]()
    node_mult[tid] = 1
    var total_weight = 0
    for idx in range(len(topo) - 1, -1, -1):
        var cur = topo[idx]
        var mult = node_mult.get(cur).or_else(0)
        if mult == 0:
            continue
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_VAR:
            if total_weight > _KBO_FAST_MULT_CAP or mult > _KBO_FAST_MULT_CAP:
                return (0, True)
            total_weight += mult
            var prev = var_coeffs.get(node.data).or_else(0)
            var_coeffs[node.data] = prev + sign * mult
        elif node.kind == KIND_RAT:
            if total_weight > _KBO_FAST_MULT_CAP or mult > _KBO_FAST_MULT_CAP:
                return (0, True)
            total_weight += mult
        else:
            var ar = Int(node.arity)
            var w = sym_weight(arena, node.sym, ar)
            if mult > _KBO_FAST_MULT_CAP // 10000:
                return (0, True)
            total_weight += mult * w
            if total_weight > _KBO_FAST_MULT_CAP * 10:
                return (0, True)
            var sc = sym_subterm_coeff(arena, node.sym, ar)
            if sc > 1 and mult > _KBO_FAST_MULT_CAP // sc:
                return (0, True)
            var child_mult = mult * sc
            var start = Int(node.data)
            for i in range(ar):
                var child = arena.arg_pool[start + i]
                var cm_prev = node_mult.get(child).or_else(0)
                if cm_prev > _KBO_FAST_MULT_CAP - child_mult:
                    return (0, True)
                node_mult[child] = cm_prev + child_mult
    return (total_weight, False)


def _kbo_stats_exact(
    arena: TermArena,
    tid: TermId,
    mut var_coeffs: Dict[VarId, Integer],
    sign: Int,
) -> Integer:
    """DAG-linear exact arbitrary-precision (`apn_mojo.Integer`) KBO weight & variable coefficients,
    matching Original's `IntInf` in `O(V + E)` time even on exponentially shared DAGs.
    """
    var total_weight = Integer(0)
    try:
        var topo = _kbo_topo_order(arena, tid)
        var node_mult = Dict[TermId, Integer]()
        node_mult[tid] = Integer(1)
        var sign_int = Integer(sign)
        var zero = Integer(0)
        for idx in range(len(topo) - 1, -1, -1):
            var cur = topo[idx]
            var mult_opt = node_mult.get(cur)
            if not mult_opt:
                continue
            var mult = mult_opt.take()
            if mult == zero:
                continue
            ref node = arena.nodes[Int(cur)]
            if node.kind == KIND_VAR:
                total_weight = total_weight + mult
                var prev = var_coeffs.get(node.data).or_else(Integer(0))
                var_coeffs[node.data] = prev + sign_int * mult
            elif node.kind == KIND_RAT:
                total_weight = total_weight + mult
            else:
                var ar = Int(node.arity)
                var w = sym_weight(arena, node.sym, ar)
                total_weight = total_weight + mult * Integer(w)
                var sc = sym_subterm_coeff(arena, node.sym, ar)
                var child_mult = mult * Integer(sc) if sc != 1 else mult.copy()
                var start = Int(node.data)
                for i in range(ar):
                    var child = arena.arg_pool[start + i]
                    var cm_prev = node_mult.get(child).or_else(Integer(0))
                    node_mult[child] = cm_prev + child_mult
    except:
        pass
    return total_weight^


def _rat_wf_gt(ra: Rational, rb: Rational) -> Bool:
    """Well-founded strict total order on `Q` for equal-weight `KIND_RAT` KBO ties.

    Orders rationals by `(abs(num) + den, den, abs(num), is_neg)` with unique minimum `0 = 0/1`,
    eliminating infinite descending chains (`0 > -1 > -2 > ...` and `1 > 1/2 > 1/3 > ...`).
    """
    try:
        var na = ra.numerator()
        var da = ra.denominator()
        var nb = rb.numerator()
        var db = rb.denominator()
        var neg_a = ra.sign() < 0
        var neg_b = rb.sign() < 0
        var abs_na = -na if neg_a else na
        var abs_nb = -nb if neg_b else nb
        var sum_a = abs_na + da
        var sum_b = abs_nb + db
        if sum_a != sum_b:
            return sum_a > sum_b
        if da != db:
            return da > db
        if abs_na != abs_nb:
            return abs_na > abs_nb
        return neg_a and not neg_b
    except:
        return False


def kbo_compare(arena: TermArena, t1: TermId, t2: TermId) -> Int:
    """Iterative extended KBO comparison with Ludwig-Waldmann subterm coefficients
    (`KnuthBendixOrder.sml`).

    Note: Checks the exact per-variable Ludwig-Waldmann condition `coeff(v, a) >= coeff(v, b)`
    for every variable `v` (strictly more faithful to Ludwig & Waldmann's theorem than
    Original's aggregate `coeffsum` approximation).

    Returns `KBO_LESS` (-1), `KBO_EQUAL` (0), `KBO_GREATER` (1), or `KBO_INCOMPARABLE` (2).
    """
    var stack: List[Tuple[TermId, TermId]] = [(t1, t2)]
    var allow_gt = True
    var allow_lt = True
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
            if allow_lt and arena.occurs(arena.nodes[Int(a)].data, b, empty):
                return KBO_LESS
            return KBO_INCOMPARABLE
        if kb == KIND_VAR:
            var empty = Subst()
            if allow_gt and arena.occurs(arena.nodes[Int(b)].data, a, empty):
                return KBO_GREATER
            return KBO_INCOMPARABLE

        var coeffs = Dict[VarId, Int]()
        var ra_fast = _kbo_stats_fast(arena, a, coeffs, 1)
        var rb_fast = _kbo_stats_fast(arena, b, coeffs, -1)

        var can_gt = True
        var can_lt = True
        var wt_cmp = 0  # -1 if wa < wb, 0 if equal, 1 if wa > wb
        if not ra_fast[1] and not rb_fast[1]:
            for entry in coeffs.items():
                var diff = entry.value
                if diff < 0:
                    can_gt = False
                elif diff > 0:
                    can_lt = False
            if ra_fast[0] > rb_fast[0]:
                wt_cmp = 1
            elif ra_fast[0] < rb_fast[0]:
                wt_cmp = -1
        else:
            var exact_coeffs = Dict[VarId, Integer]()
            var wa_ex = _kbo_stats_exact(arena, a, exact_coeffs, 1)
            var wb_ex = _kbo_stats_exact(arena, b, exact_coeffs, -1)
            var zero = Integer(0)
            for entry in exact_coeffs.items():
                if entry.value < zero:
                    can_gt = False
                elif entry.value > zero:
                    can_lt = False
            if wa_ex > wb_ex:
                wt_cmp = 1
            elif wa_ex < wb_ex:
                wt_cmp = -1

        allow_gt = allow_gt and can_gt
        allow_lt = allow_lt and can_lt
        if not allow_gt and not allow_lt:
            return KBO_INCOMPARABLE

        if wt_cmp > 0:
            return KBO_GREATER if allow_gt else KBO_INCOMPARABLE
        if wt_cmp < 0:
            return KBO_LESS if allow_lt else KBO_INCOMPARABLE

        # Equal weight: compare heads / rationals (`KnuthBendixOrder.sml:205-215`, well-founded on Q).
        if ka == KIND_RAT and kb == KIND_RAT:
            var ra = arena.rat_value(a)
            var rb = arena.rat_value(b)
            if ra == rb:
                continue
            if _rat_wf_gt(ra, rb):
                return KBO_GREATER if allow_gt else KBO_INCOMPARABLE
            return KBO_LESS if allow_lt else KBO_INCOMPARABLE
        if ka == KIND_RAT:
            return KBO_LESS if allow_lt else KBO_INCOMPARABLE
        if kb == KIND_RAT:
            return KBO_GREATER if allow_gt else KBO_INCOMPARABLE

        ref na = arena.nodes[Int(a)]
        ref nb = arena.nodes[Int(b)]
        var pcmp = sym_precedence(arena, na.sym, nb.sym, Int(na.arity), Int(nb.arity))
        if pcmp > 0:
            return KBO_GREATER if allow_gt else KBO_INCOMPARABLE
        if pcmp < 0:
            return KBO_LESS if allow_lt else KBO_INCOMPARABLE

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


def _is_label_literal(arena: TermArena, lit: Literal) -> Bool:
    """A 0-ary predicate literal represents a split label (`Clause.sml:160`, `Literal.is_label`)."""
    ref anode = arena.nodes[Int(lit.atom)]
    return anode.kind == KIND_APP and Int(anode.arity) == 0


def _atom_to_terms(arena: TermArena, atom: TermId) -> List[TermId]:
    """MetiTarski 2.4 `Clause.sml:163-166` `atomToTerms`:
    unpack equality `l = r` into `[l, r]`; keep non-equality atoms as `[atom]`.
    """
    var out = List[TermId](capacity=2)
    ref anode = arena.nodes[Int(atom)]
    if anode.kind == KIND_APP and anode.sym == SYM_EQ and Int(anode.arity) == 2:
        var st = Int(anode.data)
        out.append(arena.arg_pool[st])
        out.append(arena.arg_pool[st + 1])
    else:
        out.append(atom)
    return out^


def _not_strictly_less_any(arena: TermArena, xs: List[TermId], ys: List[TermId]) -> Bool:
    """MetiTarski 2.4 `Clause.sml:168-173` `notStrictlyLess`:
    True iff NOT every `x in xs` has some `y in ys` with `x < y` under KBO.
    """
    for xi in range(len(xs)):
        var x = xs[xi]
        var has_strictly_larger = False
        for yi in range(len(ys)):
            if kbo_compare(arena, x, ys[yi]) == KBO_LESS:
                has_strictly_larger = True
                break
        if not has_strictly_larger:
            return True
    return False


def select_maximal_literals(
    arena: TermArena,
    lits: List[Literal],
    ground_only: Bool = True,
) -> List[Int]:
    """Unsigned maximal literal selection (`Clause.sml:159-194` `UnsignedLiteralOrder`).

    - Ignores algebraic literals (ground when `ground_only=True`, all pure-poly when
      `ground_only=False`) unless all non-label literals are algebraic.
    - If any negated 0-ary split label is present, forces selection of maximal negated labels.
    - Unpacks equality atoms `l = r` via `atomToTerms` into `[l, r]` while keeping non-equality
      atoms as `[atom]`, and keeps literals where at least one unpacked term is not strictly
      dominated by any term in the candidate pool.
    """
    var n = len(lits)
    var selected = List[Int]()
    if n == 0:
        return selected^
    if n == 1:
        selected.append(0)
        return selected^

    # Check if any negated 0-ary split label exists (`Clause.sml:186-192`).
    var neg_label_idxs = List[Int]()
    var neg_label_terms = List[TermId]()
    for i in range(n):
        if lits[i].negated and _is_label_literal(arena, lits[i]):
            neg_label_idxs.append(i)
            neg_label_terms.append(lits[i].atom)
    if len(neg_label_idxs) > 0:
        for k in range(len(neg_label_idxs)):
            var idx = neg_label_idxs[k]
            var single = List[TermId](capacity=1)
            single.append(lits[idx].atom)
            if _not_strictly_less_any(arena, single, neg_label_terms):
                selected.append(idx)
        if len(selected) == 0:
            selected.append(neg_label_idxs[0])
        return selected^

    # Ignore algebraic literals unless ALL non-label literals are algebraic (`Clause.sml:182-183`).
    var has_non_alg_non_label = False
    for i in range(n):
        if not lits[i].is_algebraic(arena, ground_only) and not _is_label_literal(arena, lits[i]):
            has_non_alg_non_label = True
            break
    var cands = List[Int](capacity=n)
    for i in range(n):
        if not has_non_alg_non_label or not lits[i].is_algebraic(arena, ground_only) or _is_label_literal(arena, lits[i]):
            cands.append(i)
    if len(cands) == 1:
        selected.append(cands[0])
        return selected^

    # Collect `tms = concat(atomToTerms(l) for l in cands)` (`Clause.sml:184-185`).
    var tms = List[TermId](capacity=len(cands) * 2)
    for ci in range(len(cands)):
        var parts = _atom_to_terms(arena, lits[cands[ci]].atom)
        for pi in range(len(parts)):
            tms.append(parts[pi])

    for ci in range(len(cands)):
        var idx = cands[ci]
        var xs = _atom_to_terms(arena, lits[idx].atom)
        if _not_strictly_less_any(arena, xs, tms):
            selected.append(idx)
    if len(selected) == 0:
        selected.append(cands[0])
    return selected^
