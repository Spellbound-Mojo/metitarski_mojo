"""Ordered unit rewriting / demodulation (`RewriteSet`, ported from MetiTarski `Rewrite.sml`)
and non-ground unit reduction (`UnitStore`, ported from MetiTarski `Units.sml`).

Both structures are strictly label-subset hygienic (`labels_subset`) with `SplitStack`
and strictly iterative (zero recursion). Every demodulation or unit-deletion step emits
an exact `INF_EQUALITY` or `INF_RESOLVE` proof step independently checkable by `reconstruct.mojo`.
"""

from std.collections import Dict
from .term import (
    TermArena, TermId, SymId, VarId, Subst,
    KIND_VAR, KIND_APP, SYM_EQ, SYM_MUL, SYM_SQRT, SYM_ABS, is_special_sym,
)
from .clause import Literal, ProofId
from .kbo import kbo_compare, KBO_GREATER
from .split_stack import SplitStack, labels_subset


def _term_contains_sym(arena: TermArena, root: TermId, target: SymId) -> Bool:
    var stack: List[TermId] = [root]
    while len(stack) > 0:
        var cur = stack.pop()
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            if node.sym == target:
                return True
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append(arena.arg_pool[start + i])
    return False


def _collect_vars(arena: TermArena, root: TermId, mut out: Dict[VarId, Bool]):
    var stack: List[TermId] = [root]
    while len(stack) > 0:
        var cur = stack.pop()
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_VAR:
            out[node.data] = True
        elif node.kind == KIND_APP:
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append(arena.arg_pool[start + i])


def _vars_subset(arena: TermArena, sub_term: TermId, sup_term: TermId) -> Bool:
    """True iff every variable occurring in `sub_term` also occurs in `sup_term`."""
    var sup_v = Dict[VarId, Bool]()
    _collect_vars(arena, sup_term, sup_v)
    var sub_v = Dict[VarId, Bool]()
    _collect_vars(arena, sub_term, sub_v)
    for v in sub_v:
        if v not in sup_v:
            return False
    return True


def is_def_expansion(arena: TermArena, lhs: TermId, rhs: TermId) -> Bool:
    """True iff `lhs = f(V1..Vk)` is a non-recursive definitional equation (`f` absent from `rhs`)."""
    if not arena.is_app(lhs):
        return False
    ref node = arena.nodes[Int(lhs)]
    if Int(node.arity) == 0:
        return False
    if not is_special_sym(node.sym, Int(node.arity)) and node.sym != SYM_ABS:
        return False
    var start = Int(node.data)
    var seen_v = Dict[VarId, Bool]()
    for i in range(Int(node.arity)):
        var c = arena.arg_pool[start + i]
        if not arena.is_var(c):
            return False
        var vid = arena.nodes[Int(c)].data
        if vid in seen_v:
            return False
        seen_v[vid] = True
    return not _term_contains_sym(arena, rhs, node.sym) and _vars_subset(arena, rhs, lhs)


def _replace_one_subterm(mut arena: TermArena, root: TermId, target: TermId, repl: TermId) -> TermId:
    """Iterative subterm replacement (`target -> repl`) inside `root`."""
    if root == target:
        return repl
    var memo = Dict[TermId, TermId]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var visited = item[1]
        if cur in memo:
            continue
        if cur == target:
            memo[cur] = repl
            continue
        if arena.nodes[Int(cur)].kind != KIND_APP:
            memo[cur] = cur
            continue
        var arity = Int(arena.nodes[Int(cur)].arity)
        var start = Int(arena.nodes[Int(cur)].data)
        var sym = arena.nodes[Int(cur)].sym
        if not visited:
            work.append((cur, True))
            for i in range(arity - 1, -1, -1):
                work.append((arena.arg_pool[start + i], False))
        else:
            var new_args = List[TermId](capacity=arity)
            var changed = False
            for i in range(arity):
                var oc = arena.arg_pool[start + i]
                var nc = memo.get(oc).or_else(oc)
                if nc != oc:
                    changed = True
                new_args.append(nc)
            memo[cur] = arena.mk_app(sym, new_args) if changed else cur
    return memo.get(root).or_else(root)


def _collect_subterms_preorder(arena: TermArena, root: TermId) -> List[TermId]:
    """Iterative preorder collection of distinct non-variable subterms of `root`."""
    var out = List[TermId]()
    var seen = Dict[TermId, Bool]()
    var stack: List[TermId] = [root]
    while len(stack) > 0:
        var cur = stack.pop()
        if cur in seen:
            continue
        seen[cur] = True
        if arena.nodes[Int(cur)].kind == KIND_APP:
            out.append(cur)
            var start = Int(arena.nodes[Int(cur)].data)
            for i in range(Int(arena.nodes[Int(cur)].arity) - 1, -1, -1):
                stack.append(arena.arg_pool[start + i])
    return out^


struct RewriteRule(Copyable, Movable):
    var lhs: TermId
    var rhs: TermId
    var pid: ProofId
    var labels: List[Int32]
    var is_def: Bool

    def __init__(out self, lhs: TermId, rhs: TermId, pid: ProofId, var labels: List[Int32], is_def: Bool):
        self.lhs = lhs
        self.rhs = rhs
        self.pid = pid
        self.labels = labels^
        self.is_def = is_def

    def __init__(out self, *, copy: Self):
        self.lhs = copy.lhs
        self.rhs = copy.rhs
        self.pid = copy.pid
        self.labels = copy.labels.copy()
        self.is_def = copy.is_def


struct RewriteSet(Movable):
    """Indexed set of terminating unit rewrite rules (`lhs -> rhs`), label-subset hygienic."""

    var rules: List[RewriteRule]
    var by_sym: Dict[SymId, List[Int]]

    def __init__(out self):
        self.rules = List[RewriteRule]()
        self.by_sym = Dict[SymId, List[Int]]()

    def _insert_rule(mut self, arena: TermArena, var r: RewriteRule) raises:
        var sym = arena.nodes[Int(r.lhs)].sym
        var idx = len(self.rules)
        self.rules.append(r^)
        if sym not in self.by_sym:
            self.by_sym[sym] = List[Int]()
        self.by_sym[sym].append(idx)

    def add_unit_eq(
        mut self,
        arena: TermArena,
        lit: Literal,
        pid: ProofId,
        labels: List[Int32],
    ) raises -> Bool:
        """If `lit` is a positive orientable unit equality `l = r`, register it as a rewrite rule."""
        if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
            return False
        var l = arena.arg(lit.atom, 0)
        var r = arena.arg(lit.atom, 1)
        if l == r:
            return False
        # Orient via KBO first so termination is guaranteed and rules like
        # `besselJ(1, X) = j1(X)` are never reversed; fall back to `is_def_expansion`
        # only when KBO returns incomparable.
        var orient_l = False
        var orient_r = False
        var is_def = False
        var cmp = kbo_compare(arena, l, r)
        if cmp == KBO_GREATER and arena.is_app(l) and _vars_subset(arena, r, l):
            orient_l = True
            is_def = is_def_expansion(arena, l, r)
        elif cmp == -1 and arena.is_app(r) and _vars_subset(arena, l, r):
            orient_r = True
            is_def = is_def_expansion(arena, r, l)
        elif is_def_expansion(arena, l, r):
            orient_l = True
            is_def = True
        elif is_def_expansion(arena, r, l):
            orient_r = True
            is_def = True
        if not orient_l and not orient_r:
            return False
        var lhs = l if orient_l else r
        var rhs = r if orient_l else l
        # Allow `lar == 0` (Skolem/const equalities like `a = 4`), definitional/special-function LHS
        # (`besselJ(1, X) = j1(X)`, `abs(X) = ...`), and `sqrt(X) * sqrt(X) = X`; reject arbitrary
        # polynomial sums/negations like `(-5 + ... + sin(S)) = 0` that pollute demodulation.
        var lsym = arena.nodes[Int(lhs)].sym
        var lar = Int(arena.nodes[Int(lhs)].arity)
        if lar > 0 and not is_def and not is_special_sym(lsym, lar) and lsym != SYM_ABS:
            var is_sqrt_sq = (
                lsym == SYM_MUL and lar == 2
                and arena.is_app(arena.arg(lhs, 0)) and arena.nodes[Int(arena.arg(lhs, 0))].sym == SYM_SQRT
                and arena.is_app(arena.arg(lhs, 1)) and arena.nodes[Int(arena.arg(lhs, 1))].sym == SYM_SQRT
            )
            if not is_sqrt_sq:
                return False
        # Avoid trivial duplicate rules already present at a subset label.
        if lsym in self.by_sym:
            ref bucket = self.by_sym[lsym]
            for i in range(len(bucket)):
                ref ex = self.rules[bucket[i]]
                if ex.lhs == lhs and ex.rhs == rhs and labels_subset(ex.labels, labels):
                    return False
        self._insert_rule(arena, RewriteRule(lhs, rhs, pid, labels.copy(), is_def))
        return True

    def purge_deleted(mut self, arena: TermArena, splits: SplitStack) raises:
        var kept = List[RewriteRule](capacity=len(self.rules))
        self.by_sym.clear()
        for i in range(len(self.rules)):
            if not splits.is_deleted(self.rules[i].labels):
                var idx = len(kept)
                var sym = arena.nodes[Int(self.rules[i].lhs)].sym
                kept.append(self.rules[i].copy())
                if sym not in self.by_sym:
                    self.by_sym[sym] = List[Int]()
                self.by_sym[sym].append(idx)
        self.rules = kept^

    def rewrite_one_step(
        self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
        poly_def_only: Bool = False,
    ) raises -> Optional[Tuple[List[Literal], ProofId]]:
        """Apply ONE matching rewrite rule (`rule.labels subset cl_labels`) to ONE subterm of `lits`.

        When `poly_def_only=True`, only applies definitional polynomial-expansion rules
        (`rule.is_def and not arena.has_special(rule.rhs)`, e.g. `Bessel.ax` `j_15_1(X) = poly(X)`).
        Returns `Some((new_lits, rule_pid))` if rewritten, or `None` if irreducible.
        """
        if len(self.rules) == 0:
            return None
        for li in range(len(lits)):
            var atom = lits[li].atom
            var subs = _collect_subterms_preorder(arena, atom)
            for si in range(len(subs)):
                var sub = subs[si]
                var sym = arena.nodes[Int(sub)].sym
                if sym not in self.by_sym:
                    continue
                ref bucket = self.by_sym[sym]
                for bi in range(len(bucket)):
                    ref rule = self.rules[bucket[bi]]
                    if poly_def_only and (not rule.is_def or arena.has_special(rule.rhs)):
                        continue
                    if rule.pid == skip_pid:
                        continue
                    if not labels_subset(rule.labels, cl_labels):
                        continue
                    var subst = Subst()
                    if not arena.match_term(rule.lhs, sub, subst):
                        continue
                    var repl = arena.apply_subst(rule.rhs, subst)
                    if repl == sub:
                        continue
                    var new_atom = _replace_one_subterm(arena, atom, sub, repl)
                    if new_atom == atom:
                        continue
                    var new_lits = lits.copy()
                    new_lits[li] = Literal(lits[li].negated, new_atom)
                    return (new_lits^, rule.pid)
        return None


struct UnitEntry(Copyable, Movable):
    var lit: Literal
    var pid: ProofId
    var labels: List[Int32]
    var is_ground: Bool

    def __init__(out self, lit: Literal, pid: ProofId, var labels: List[Int32], is_ground: Bool):
        self.lit = lit
        self.pid = pid
        self.labels = labels^
        self.is_ground = is_ground

    def __init__(out self, *, copy: Self):
        self.lit = copy.lit
        self.pid = copy.pid
        self.labels = copy.labels.copy()
        self.is_ground = copy.is_ground


struct UnitStore(Movable):
    """MetiTarski `Units.sml`: indexed ground + non-ground unit store for subsumption & literal deletion."""

    var entries: List[UnitEntry]
    var by_key: Dict[Int, List[Int]]

    def __init__(out self):
        self.entries = List[UnitEntry]()
        self.by_key = Dict[Int, List[Int]]()

    def _bucket_key(self, arena: TermArena, lit: Literal) -> Int:
        var sym = Int(arena.nodes[Int(lit.atom)].sym) if arena.is_app(lit.atom) else -1
        return (sym << 1) | (1 if lit.negated else 0)

    def add(mut self, arena: TermArena, lit: Literal, pid: ProofId, labels: List[Int32]) raises:
        var key = self._bucket_key(arena, lit)
        if key in self.by_key:
            ref b = self.by_key[key]
            for i in range(len(b)):
                ref ex = self.entries[b[i]]
                if ex.lit == lit and labels_subset(ex.labels, labels):
                    return
        var idx = len(self.entries)
        var gnd = arena.is_ground(lit.atom)
        self.entries.append(UnitEntry(lit, pid, labels.copy(), gnd))
        if key not in self.by_key:
            self.by_key[key] = List[Int]()
        self.by_key[key].append(idx)

    def purge_deleted(mut self, arena: TermArena, splits: SplitStack) raises:
        var kept = List[UnitEntry](capacity=len(self.entries))
        self.by_key.clear()
        for i in range(len(self.entries)):
            if not splits.is_deleted(self.entries[i].labels):
                var idx = len(kept)
                var key = self._bucket_key(arena, self.entries[i].lit)
                kept.append(self.entries[i].copy())
                if key not in self.by_key:
                    self.by_key[key] = List[Int]()
                self.by_key[key].append(idx)
        self.entries = kept^

    def check_literal(
        self,
        arena: TermArena,
        lit: Literal,
        cl_labels: List[Int32],
    ) raises -> Tuple[UInt8, ProofId]:
        """Check `lit` against active units (ground & non-ground) with `labels_subset`.

        Returns `(0, 0)` = no match, `(1, pid)` = subsumed by unit, `(2, pid)` = falsified by ~unit.
        """
        # 1. Check same-sign units (subsumption).
        var pos_key = self._bucket_key(arena, lit)
        if pos_key in self.by_key:
            ref b = self.by_key[pos_key]
            for i in range(len(b)):
                ref u = self.entries[b[i]]
                if not labels_subset(u.labels, cl_labels):
                    continue
                if u.is_ground:
                    if u.lit.atom == lit.atom:
                        return (UInt8(1), u.pid)
                else:
                    var subst = Subst()
                    if arena.match_term(u.lit.atom, lit.atom, subst):
                        return (UInt8(1), u.pid)
        # 2. Check opposite-sign units (unit literal deletion).
        var neg_key = self._bucket_key(arena, lit.negate())
        if neg_key in self.by_key:
            ref b = self.by_key[neg_key]
            for i in range(len(b)):
                ref u = self.entries[b[i]]
                if not labels_subset(u.labels, cl_labels):
                    continue
                if u.is_ground:
                    if u.lit.atom == lit.atom:
                        return (UInt8(2), u.pid)
                else:
                    var subst = Subst()
                    if arena.match_term(u.lit.atom, lit.atom, subst):
                        return (UInt8(2), u.pid)
        return (UInt8(0), ProofId(0))
