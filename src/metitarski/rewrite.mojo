"""Ordered & unordered unit rewriting / demodulation (`RewriteSet`, ported from MetiTarski `Rewrite.sml`),
in-clause negative-equality rewriting (`mk_neq_convs`), and non-ground unit reduction (`UnitStore`,
ported from MetiTarski `Units.sml`).

Both structures are strictly label-hygienic with `SplitStack` and strictly iterative (zero recursion).
Every demodulation, rule inter-reduction, `neq_conv`, or unit-deletion step emits an exact
`INF_EQUALITY` or `INF_RESOLVE` proof step independently checkable by `reconstruct.mojo`.
"""

from std.collections import Dict
from fp.data import Result, Ok, Err
from .term import (
    TermArena, TermId, SymId, VarId, Subst,
    KIND_APP, SYM_ADD, SYM_SUB, SYM_EQ, SYM_ABS, is_special_sym,
)
from .clause import Literal, ProofId, NO_PROOF, MTProof, INF_EQUALITY
from .kbo import kbo_compare_checked, kbo_error_message, KBO_GREATER, KBO_LESS, KBOFailure
from .arith import simplify_clause_arith_checked
from .split_stack import SplitStack, labels_subset


def _term_contains_sym(arena: TermArena, root: TermId, target: SymId) -> Bool:
    var seen = Dict[TermId, Bool]()
    var stack: List[TermId] = [root]
    while len(stack) > 0:
        var cur = stack.pop()
        if cur in seen:
            continue
        seen[cur] = True
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            if node.sym == target:
                return True
            var start = Int(node.data)
            for i in range(Int(node.arity)):
                stack.append(arena.arg_pool[start + i])
    return False


def _vars_subset(arena: TermArena, sub_term: TermId, sup_term: TermId) -> Bool:
    """True iff every variable occurring in `sub_term` also occurs in `sup_term`."""
    var sup_v = Dict[VarId, Bool]()
    arena.collect_vars(sup_term, sup_v)
    var sub_v = Dict[VarId, Bool]()
    arena.collect_vars(sub_term, sub_v)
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


def _collect_arg_subterms_preorder(arena: TermArena, atom: TermId) -> List[TermId]:
    """Iterative preorder collection of distinct non-variable subterms strictly inside `atom`'s arguments."""
    var out = List[TermId]()
    if not arena.is_app(atom):
        return out^
    var seen = Dict[TermId, Bool]()
    var stack = List[TermId]()
    var astart = Int(arena.nodes[Int(atom)].data)
    var aarity = Int(arena.nodes[Int(atom)].arity)
    for i in range(aarity - 1, -1, -1):
        stack.append(arena.arg_pool[astart + i])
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


def rewrite_neq_convs_one_step_checked(
    mut arena: TermArena,
    lits: List[Literal],
) raises -> Result[Optional[List[Literal]], KBOFailure]:
    """MetiTarski `Rewrite.sml:272-397` `mkNeqConvs`:
    use an orientable negative equality `~(l = r)` within a clause to rewrite its sibling literals
    (replacing the KBO-larger side by the KBO-smaller side). Returns `Some(new_lits)` if changed.
    """
    if len(lits) < 2:
        return Ok(Optional[List[Literal]]())
    for ni in range(len(lits)):
        ref nlit = lits[ni]
        if not nlit.negated or not arena.is_app(nlit.atom) or arena.nodes[Int(nlit.atom)].sym != SYM_EQ:
            continue
        if Int(arena.nodes[Int(nlit.atom)].arity) != 2:
            continue
        var l = arena.arg(nlit.atom, 0)
        var r = arena.arg(nlit.atom, 1)
        if l == r:
            continue
        var comparison = kbo_compare_checked(arena, l, r)
        if comparison.is_err():
            return Err(comparison.get[1]().value.copy())
        var cmp = comparison.get[0]().value
        var from_t: TermId
        var to_t: TermId
        if cmp == KBO_GREATER:
            from_t = l
            to_t = r
        elif cmp == KBO_LESS:
            from_t = r
            to_t = l
        else:
            continue
        # Rewrite the first sibling literal containing `from_t`.
        for ki in range(len(lits)):
            if ki == ni:
                continue
            var orig_atom = lits[ki].atom
            var new_atom = arena.replace_subterm(orig_atom, from_t, to_t)
            if new_atom != orig_atom:
                var out = lits.copy()
                out[ki] = Literal(lits[ki].negated, new_atom)
                return Ok(Optional[List[Literal]](out^))
    return Ok(Optional[List[Literal]]())


def rewrite_neq_convs_one_step(
    mut arena: TermArena,
    lits: List[Literal],
) raises -> Optional[List[Literal]]:
    """Temporary raising adapter; use `rewrite_neq_convs_one_step_checked`."""
    var result = rewrite_neq_convs_one_step_checked(arena, lits)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value.copy()


struct RewriteRule(Copyable, Movable):
    var lhs: TermId
    var rhs: TermId
    var pid: ProofId
    var labels: List[Int32]
    var is_def: Bool
    var ordered: Bool

    def __init__(
        out self,
        lhs: TermId,
        rhs: TermId,
        pid: ProofId,
        var labels: List[Int32],
        is_def: Bool,
        ordered: Bool = True,
    ):
        self.lhs = lhs
        self.rhs = rhs
        self.pid = pid
        self.labels = labels^
        self.is_def = is_def
        self.ordered = ordered

    def __init__(out self, *, copy: Self):
        self.lhs = copy.lhs
        self.rhs = copy.rhs
        self.pid = copy.pid
        self.labels = copy.labels.copy()
        self.is_def = copy.is_def
        self.ordered = copy.ordered


struct RewriteSet(Movable):
    """Indexed set of terminating ordered & unordered unit rewrite rules (`lhs -> rhs`),
    with rule inter-reduction (`Rewrite.sml:493-640`) and label-subset hygiene.
    """

    var rules: List[RewriteRule]
    var by_sym: Dict[SymId, List[Int]]
    var needs_reduce: Bool

    def __init__(out self):
        self.rules = List[RewriteRule]()
        self.by_sym = Dict[SymId, List[Int]]()
        self.needs_reduce = False

    def _rebuild_index(mut self, arena: TermArena) raises:
        self.by_sym.clear()
        for i in range(len(self.rules)):
            var sym = arena.nodes[Int(self.rules[i].lhs)].sym
            if sym not in self.by_sym:
                self.by_sym[sym] = List[Int]()
            self.by_sym[sym].append(i)

    def _has_dup_rule(self, arena: TermArena, lhs: TermId, rhs: TermId, labels: List[Int32]) raises -> Bool:
        var lsym = arena.nodes[Int(lhs)].sym
        if lsym in self.by_sym:
            ref bucket = self.by_sym[lsym]
            for i in range(len(bucket)):
                ref ex = self.rules[bucket[i]]
                if ex.lhs == lhs and ex.rhs == rhs and labels_subset(ex.labels, labels):
                    return True
        return False

    def _insert_rule(mut self, arena: TermArena, var r: RewriteRule) raises:
        var sym = arena.nodes[Int(r.lhs)].sym
        var idx = len(self.rules)
        self.rules.append(r^)
        if sym not in self.by_sym:
            self.by_sym[sym] = List[Int]()
        self.by_sym[sym].append(idx)

    def _add_oriented_pair(
        mut self,
        arena: TermArena,
        l: TermId,
        r: TermId,
        pid: ProofId,
        labels: List[Int32],
    ) raises -> Result[Bool, KBOFailure]:
        """Orient `(l, r)` via KBO (or `is_def_expansion`, or unordered both directions) and insert."""
        if l == r:
            return Ok(False)
        var comparison = kbo_compare_checked(arena, l, r)
        if comparison.is_err():
            return Err(comparison.get[1]().value.copy())
        var cmp = comparison.get[0]().value
        if cmp == KBO_GREATER and arena.is_app(l) and _vars_subset(arena, r, l):
            if self._has_dup_rule(arena, l, r, labels):
                return Ok(False)
            self._insert_rule(arena, RewriteRule(l, r, pid, labels.copy(), is_def_expansion(arena, l, r), ordered=True))
            return Ok(True)
        if cmp == KBO_LESS and arena.is_app(r) and _vars_subset(arena, l, r):
            if self._has_dup_rule(arena, r, l, labels):
                return Ok(False)
            self._insert_rule(arena, RewriteRule(r, l, pid, labels.copy(), is_def_expansion(arena, r, l), ordered=True))
            return Ok(True)
        if is_def_expansion(arena, l, r):
            if self._has_dup_rule(arena, l, r, labels):
                return Ok(False)
            self._insert_rule(arena, RewriteRule(l, r, pid, labels.copy(), True, ordered=True))
            return Ok(True)
        if is_def_expansion(arena, r, l):
            if self._has_dup_rule(arena, r, l, labels):
                return Ok(False)
            self._insert_rule(arena, RewriteRule(r, l, pid, labels.copy(), True, ordered=True))
            return Ok(True)
        # KBO-incomparable: register unordered rules in both valid directions (`Rewrite.sml:195-200`),
        # checked dynamically per matched instance (`kbo_compare(sub, repl) == KBO_GREATER`)!
        var added = False
        if arena.is_app(l) and _vars_subset(arena, r, l) and not self._has_dup_rule(arena, l, r, labels):
            self._insert_rule(arena, RewriteRule(l, r, pid, labels.copy(), False, ordered=False))
            added = True
        if arena.is_app(r) and _vars_subset(arena, l, r) and not self._has_dup_rule(arena, r, l, labels):
            self._insert_rule(arena, RewriteRule(r, l, pid, labels.copy(), False, ordered=False))
            added = True
        return Ok(added)

    def add_unit_eq_checked(
        mut self,
        arena: TermArena,
        lit: Literal,
        pid: ProofId,
        labels: List[Int32],
    ) raises -> Result[Bool, KBOFailure]:
        """If `lit` is a positive unit equality `l = r`, register it as ordered or unordered rewrite rule(s)."""
        if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
            return Ok(False)
        var l = arena.arg(lit.atom, 0)
        var r = arena.arg(lit.atom, 1)
        var added_result = self._add_oriented_pair(arena, l, r, pid, labels)
        if added_result.is_err():
            return Err(added_result.get[1]().value.copy())
        if added_result.get[0]().value:
            self.needs_reduce = True
        return Ok(added_result.get[0]().value)

    def add_unit_eq(
        mut self,
        arena: TermArena,
        lit: Literal,
        pid: ProofId,
        labels: List[Int32],
    ) raises -> Bool:
        """Temporary raising adapter; use `add_unit_eq_checked`."""
        var result = self.add_unit_eq_checked(arena, lit, pid, labels)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value

    def purge_deleted(mut self, arena: TermArena, splits: SplitStack) raises:
        var kept = List[RewriteRule](capacity=len(self.rules))
        for i in range(len(self.rules)):
            if not splits.is_deleted(self.rules[i].labels):
                kept.append(self.rules[i].copy())
        self.rules = kept^
        self._rebuild_index(arena)

    def _rewrite_term_one_step(
        self,
        mut arena: TermArena,
        root: TermId,
        cl_labels: List[Int32],
        skip_pid: ProofId,
        poly_def_only: Bool = False,
    ) raises -> Result[Optional[Tuple[TermId, ProofId]], KBOFailure]:
        var subs = _collect_subterms_preorder(arena, root)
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
                var repl = arena.apply_match_subst(rule.rhs, subst)
                if repl == sub:
                    continue
                # Dynamic KBO termination check for unordered rules (`Rewrite.sml:255-257`).
                if not rule.ordered:
                    var comparison = kbo_compare_checked(arena, sub, repl)
                    if comparison.is_err():
                        return Err(comparison.get[1]().value.copy())
                    if comparison.get[0]().value != KBO_GREATER:
                        continue
                var new_root = arena.replace_subterm(root, sub, repl)
                if new_root != root:
                    return Ok(Optional[Tuple[TermId, ProofId]]((new_root, rule.pid)))
        return Ok(Optional[Tuple[TermId, ProofId]]())

    def rewrite_one_step_from_checked(
        self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
        start_li: Int = 0,
        poly_def_only: Bool = False,
    ) raises -> Result[Optional[Tuple[List[Literal], ProofId, Int]], KBOFailure]:
        """Apply ONE matching rewrite rule (`rule.labels subset cl_labels`) to ONE subterm of
        `lits[start_li..]`, returning `Some((new_lits, rule_pid, matched_li))` or `None`.
        """
        if len(self.rules) == 0 or start_li >= len(lits):
            return Ok(Optional[Tuple[List[Literal], ProofId, Int]]())
        for li in range(start_li, len(lits)):
            var atom = lits[li].atom
            var subs = _collect_arg_subterms_preorder(arena, atom)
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
                    var repl = arena.apply_match_subst(rule.rhs, subst)
                    if repl == sub:
                        continue
                    # Dynamic KBO termination check for unordered rules (`Rewrite.sml:255-257`).
                    if not rule.ordered:
                        var comparison = kbo_compare_checked(arena, sub, repl)
                        if comparison.is_err():
                            return Err(comparison.get[1]().value.copy())
                        if comparison.get[0]().value != KBO_GREATER:
                            continue
                    var new_atom = arena.replace_subterm(atom, sub, repl)
                    if new_atom == atom:
                        continue
                    var new_lits = lits.copy()
                    new_lits[li] = Literal(lits[li].negated, new_atom)
                    return Ok(Optional[Tuple[List[Literal], ProofId, Int]]((new_lits^, rule.pid, li)))
        return Ok(Optional[Tuple[List[Literal], ProofId, Int]]())

    def rewrite_one_step_from(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
        start_li: Int = 0,
        poly_def_only: Bool = False,
    ) raises -> Optional[Tuple[List[Literal], ProofId, Int]]:
        """Temporary raising adapter; use `rewrite_one_step_from_checked`."""
        var result = self.rewrite_one_step_from_checked(
            arena, lits, cl_labels, skip_pid, start_li, poly_def_only
        )
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()

    def rewrite_one_step_checked(
        self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
        poly_def_only: Bool = False,
    ) raises -> Result[Optional[Tuple[List[Literal], ProofId]], KBOFailure]:
        """Apply ONE matching rewrite rule (`rule.labels subset cl_labels`) to ONE subterm of `lits`.

        When `poly_def_only=True`, only applies definitional polynomial-expansion rules
        (`rule.is_def and not arena.has_special(rule.rhs)`, e.g. `Bessel.ax` `j_15_1(X) = poly(X)`).
        Returns `Some((new_lits, rule_pid))` if rewritten, or `None` if irreducible.
        """
        var res = self.rewrite_one_step_from_checked(
            arena, lits, cl_labels, skip_pid, start_li=0, poly_def_only=poly_def_only
        )
        if res.is_err():
            return Err(res.get[1]().value.copy())
        if case .Some(r) = res.get[0]().value:
            return Ok(Optional[Tuple[List[Literal], ProofId]]((r[0].copy(), r[1])))
        return Ok(Optional[Tuple[List[Literal], ProofId]]())

    def rewrite_one_step(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
        poly_def_only: Bool = False,
    ) raises -> Optional[Tuple[List[Literal], ProofId]]:
        """Temporary raising adapter; use `rewrite_one_step_checked`."""
        var result = self.rewrite_one_step_checked(arena, lits, cl_labels, skip_pid, poly_def_only)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()

    def is_clause_rewritable_checked(
        self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
    ) raises -> Result[Bool, KBOFailure]:
        """True iff any rule in `self` can rewrite a subterm in `lits` (`Active.sml:1124`)."""
        if len(self.rules) == 0 or len(lits) == 0:
            return Ok(False)
        for li in range(len(lits)):
            var subs = _collect_arg_subterms_preorder(arena, lits[li].atom)
            for si in range(len(subs)):
                var sub = subs[si]
                var sym = arena.nodes[Int(sub)].sym
                if sym not in self.by_sym:
                    continue
                ref bucket = self.by_sym[sym]
                for bi in range(len(bucket)):
                    ref rule = self.rules[bucket[bi]]
                    if rule.pid == skip_pid:
                        continue
                    if not labels_subset(rule.labels, cl_labels):
                        continue
                    var subst = Subst()
                    if not arena.match_term(rule.lhs, sub, subst):
                        continue
                    var repl = arena.apply_match_subst(rule.rhs, subst)
                    if repl == sub:
                        continue
                    if not rule.ordered:
                        var comparison = kbo_compare_checked(arena, sub, repl)
                        if comparison.is_err():
                            return Err(comparison.get[1]().value.copy())
                        if comparison.get[0]().value != KBO_GREATER:
                            continue
                    return Ok(True)
        return Ok(False)

    def is_clause_rewritable(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        cl_labels: List[Int32],
        skip_pid: ProofId,
    ) raises -> Bool:
        """Temporary raising adapter; use `is_clause_rewritable_checked`."""
        var result = self.is_clause_rewritable_checked(arena, lits, cl_labels, skip_pid)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value

    def reduce_rules_with_labels_checked(
        mut self,
        mut arena: TermArena,
        mut proof: MTProof,
        ground_only: Bool = False,
    ) raises -> Result[List[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """Inter-reduce existing rules in `self` (`Rewrite.sml:493-640`), rewriting the whole
        original equality atom from `proof.steps[cur_pid]` and simplifying via
        `simplify_clause_arith(..., ground_only=ground_only)` BEFORE recording `INF_EQUALITY`
        (`rw_reduce`) and BEFORE re-inserting into `self.rules`. Returns `(new_pid, labels)` for
        every non-tautological reduced clause (including empty `[]` from `1 = 0`).
        """
        var changed = List[Tuple[ProofId, List[Int32]]]()
        if not self.needs_reduce or len(self.rules) <= 1:
            self.needs_reduce = False
            return Ok(changed^)

        var superseded = Dict[ProofId, Bool]()
        var steps = 0
        var max_steps = 256
        var made_progress = True
        while made_progress and steps < max_steps:
            made_progress = False
            # Deduplicate by `pid` so unordered pairs sharing a `pid` are reduced once together.
            var seen_pids = Dict[ProofId, Bool]()
            var eq_idx = 0
            while eq_idx < len(self.rules) and steps < max_steps:
                var cur_pid = self.rules[eq_idx].pid
                if cur_pid in seen_pids:
                    eq_idx += 1
                    continue
                seen_pids[cur_pid] = True
                var cur_l = self.rules[eq_idx].lhs
                var cur_r = self.rules[eq_idx].rhs
                var cur_lbls = self.rules[eq_idx].labels.copy()

                # Rewrite the WHOLE original equality atom from `proof` (preserving `cur_pid`'s
                # original orientation so `reconstruct_recipe` verifies `rw_reduce` 100%).
                var orig_lits: List[Literal]
                if Int(cur_pid) < len(proof.steps) and len(proof.steps[Int(cur_pid)].conclusion) == 1:
                    orig_lits = proof.steps[Int(cur_pid)].conclusion.copy()
                else:
                    orig_lits = [Literal(False, arena.mk_binary(SYM_EQ, cur_l, cur_r))]

                var rw_step = self.rewrite_one_step_from_checked(
                    arena, orig_lits, cur_lbls, cur_pid, start_li=0, poly_def_only=False
                )
                if rw_step.is_err():
                    return Err(rw_step.get[1]().value.copy())
                if case .Some(st) = rw_step.get[0]().value:
                    var rw_lits = st[0].copy()
                    var rw_pid = st[1]
                    steps += 1
                    made_progress = True
                    superseded[cur_pid] = True
                    # Remove all existing entries for `cur_pid`.
                    var kept = List[RewriteRule](capacity=len(self.rules))
                    for k in range(len(self.rules)):
                        if self.rules[k].pid != cur_pid:
                            kept.append(self.rules[k].copy())
                    self.rules = kept^
                    self._rebuild_index(arena)

                    var simp = simplify_clause_arith_checked(arena, rw_lits, ground_only=ground_only)
                    if simp.is_err():
                        return Err(simp.get[1]().value.copy())
                    if case .Some(r_lits) = simp.get[0]().value:
                        # Preserve clean `l = r` rewrite form when `simplify_clause_arith` only
                        # de-isolated a 2-symbol equality `z_a = a_c` into `(a_c - z_a) = 0`.
                        var rec_lits = r_lits.copy()
                        if (len(r_lits) == 1 and len(rw_lits) == 1
                                and not r_lits[0].negated and not rw_lits[0].negated
                                and arena.is_app(r_lits[0].atom) and arena.nodes[Int(r_lits[0].atom)].sym == SYM_EQ
                                and arena.is_app(rw_lits[0].atom) and arena.nodes[Int(rw_lits[0].atom)].sym == SYM_EQ):
                            var rl = arena.arg(r_lits[0].atom, 0)
                            var rr = arena.arg(r_lits[0].atom, 1)
                            var wl = arena.arg(rw_lits[0].atom, 0)
                            var wr = arena.arg(rw_lits[0].atom, 1)
                            var r_is_sub0 = (
                                arena.is_app(rl)
                                and (arena.nodes[Int(rl)].sym == SYM_ADD or arena.nodes[Int(rl)].sym == SYM_SUB)
                                and arena.is_rat(rr) and arena.rat_value(rr).sign() == 0
                            )
                            var w_is_clean = not (
                                arena.is_app(wl)
                                and (arena.nodes[Int(wl)].sym == SYM_ADD or arena.nodes[Int(wl)].sym == SYM_SUB)
                            ) and not (
                                arena.is_app(wr)
                                and (arena.nodes[Int(wr)].sym == SYM_ADD or arena.nodes[Int(wr)].sym == SYM_SUB)
                            )
                            if r_is_sub0 and w_is_clean:
                                rec_lits = rw_lits.copy()
                        var rp: List[ProofId] = [rw_pid, cur_pid]
                        var new_pid = proof.record(INF_EQUALITY, rec_lits, rp^, "rw_reduce")
                        if (len(rec_lits) == 1 and not rec_lits[0].negated
                                and arena.is_app(rec_lits[0].atom)
                                and arena.nodes[Int(rec_lits[0].atom)].sym == SYM_EQ
                                and Int(arena.nodes[Int(rec_lits[0].atom)].arity) == 2):
                            var readded = self._add_oriented_pair(
                                arena,
                                arena.arg(rec_lits[0].atom, 0),
                                arena.arg(rec_lits[0].atom, 1),
                                new_pid,
                                cur_lbls,
                            )
                            if readded.is_err():
                                return Err(readded.get[1]().value.copy())
                        changed.append((new_pid, cur_lbls^))
                    # Restart scan safely after rebuilding `self.rules`.
                    break
                eq_idx += 1

        self.needs_reduce = False
        var final_changed = List[Tuple[ProofId, List[Int32]]](capacity=len(changed))
        for i in range(len(changed)):
            if changed[i][0] not in superseded:
                final_changed.append((changed[i][0], changed[i][1].copy()))
        return Ok(final_changed^)

    def reduce_rules_with_labels(
        mut self,
        mut arena: TermArena,
        mut proof: MTProof,
        ground_only: Bool = False,
    ) raises -> List[Tuple[ProofId, List[Int32]]]:
        """Temporary raising adapter; use `reduce_rules_with_labels_checked`."""
        var result = self.reduce_rules_with_labels_checked(arena, proof, ground_only)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()

    def reduce_rules_checked(
        mut self,
        mut arena: TermArena,
        mut proof: MTProof,
        ground_only: Bool = False,
    ) raises -> Result[List[ProofId], KBOFailure]:
        """Inter-reduce existing rules in `self`, returning newly reduced rule `ProofId`s."""
        var pairs_result = self.reduce_rules_with_labels_checked(arena, proof, ground_only=ground_only)
        if pairs_result.is_err():
            return Err(pairs_result.get[1]().value.copy())
        ref pairs = pairs_result.get[0]().value
        var out = List[ProofId](capacity=len(pairs))
        for i in range(len(pairs)):
            out.append(pairs[i][0])
        return Ok(out^)

    def reduce_rules(
        mut self,
        mut arena: TermArena,
        mut proof: MTProof,
        ground_only: Bool = False,
    ) raises -> List[ProofId]:
        """Temporary raising adapter; use `reduce_rules_checked`."""
        var result = self.reduce_rules_checked(arena, proof, ground_only)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()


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
    """MetiTarski `Units.sml`: indexed ground + non-ground unit store for subsumption & literal deletion,
    with full equality symmetry (`l = r` <-> `r = l`, `l != r` <-> `r != l`).
    """

    var entries: List[UnitEntry]
    var by_key: Dict[Int, List[Int]]

    def __init__(out self):
        self.entries = List[UnitEntry]()
        self.by_key = Dict[Int, List[Int]]()

    def _bucket_key(self, arena: TermArena, lit: Literal) -> Int:
        var sym = Int(arena.nodes[Int(lit.atom)].sym) if arena.is_app(lit.atom) else -1
        return (sym << 1) | (1 if lit.negated else 0)

    def _insert_one(mut self, arena: TermArena, lit: Literal, pid: ProofId, labels: List[Int32]) raises:
        var key = self._bucket_key(arena, lit)
        if key in self.by_key:
            ref b = self.by_key[key]
            for i in range(len(b)):
                ref ex = self.entries[b[i]]
                if labels_subset(ex.labels, labels) and self._entry_matches(arena, ex, lit.atom):
                    return
        var idx = len(self.entries)
        var gnd = arena.is_ground(lit.atom)
        self.entries.append(UnitEntry(lit, pid, labels.copy(), gnd))
        if key not in self.by_key:
            self.by_key[key] = List[Int]()
        self.by_key[key].append(idx)

    def add(mut self, mut arena: TermArena, lit: Literal, pid: ProofId, labels: List[Int32]) raises:
        """Register unit `lit` and (if `=`/`!=`) its symmetric counterpart (`Units.sml:40-48`)."""
        self._insert_one(arena, lit, pid, labels)
        if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_EQ and Int(arena.nodes[Int(lit.atom)].arity) == 2:
            var l = arena.arg(lit.atom, 0)
            var r = arena.arg(lit.atom, 1)
            if l != r:
                var sym_lit = Literal(lit.negated, arena.mk_binary(SYM_EQ, r, l))
                self._insert_one(arena, sym_lit, pid, labels)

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

    def _entry_matches(self, arena: TermArena, u: UnitEntry, target_atom: TermId) -> Bool:
        if u.is_ground:
            return u.lit.atom == target_atom
        var subst = Subst()
        return arena.match_term(u.lit.atom, target_atom, subst)

    def check_literal(
        self,
        arena: TermArena,
        lit: Literal,
        cl_labels: List[Int32],
        skip_pid: ProofId = NO_PROOF,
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
                if u.pid == skip_pid:
                    continue
                if labels_subset(u.labels, cl_labels) and self._entry_matches(arena, u, lit.atom):
                    return (UInt8(1), u.pid)
        # 2. Check opposite-sign units (unit literal deletion).
        var neg_key = self._bucket_key(arena, lit.negate())
        if neg_key in self.by_key:
            ref b = self.by_key[neg_key]
            for i in range(len(b)):
                ref u = self.entries[b[i]]
                if u.pid == skip_pid:
                    continue
                if labels_subset(u.labels, cl_labels) and self._entry_matches(arena, u, lit.atom):
                    return (UInt8(2), u.pid)
        return (UInt8(0), ProofId(0))

    def check_literal_cross_level(
        self,
        arena: TermArena,
        lit: Literal,
        cl_labels: List[Int32],
        splits: SplitStack,
        skip_pid: ProofId = NO_PROOF,
    ) raises -> Tuple[UInt8, ProofId, List[Int32]]:
        """Check `lit` against deeper split-level active units (`not labels_subset(u.labels, cl_labels)`).

        Returns `(0, 0, [])` = no match, `(1, pid, u.labels)` = subsumed by deeper unit,
        `(2, pid, u.labels)` = falsified by deeper ~unit.
        """
        var pos_key = self._bucket_key(arena, lit)
        if pos_key in self.by_key:
            ref b = self.by_key[pos_key]
            for i in range(len(b)):
                ref u = self.entries[b[i]]
                if u.pid == skip_pid:
                    continue
                if (not labels_subset(u.labels, cl_labels) and not splits.is_deleted(u.labels)
                        and self._entry_matches(arena, u, lit.atom)):
                    return (UInt8(1), u.pid, u.labels.copy())
        var neg_key = self._bucket_key(arena, lit.negate())
        if neg_key in self.by_key:
            ref b = self.by_key[neg_key]
            for i in range(len(b)):
                ref u = self.entries[b[i]]
                if u.pid == skip_pid:
                    continue
                if (not labels_subset(u.labels, cl_labels) and not splits.is_deleted(u.labels)
                        and self._entry_matches(arena, u, lit.atom)):
                    return (UInt8(2), u.pid, u.labels.copy())
        return (UInt8(0), ProofId(0), List[Int32]())
