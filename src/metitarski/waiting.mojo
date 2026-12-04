"""MetiTarski 2.4 waiting-clause priority heap (`Waiting.sml` + `Term.sml` depth-aware `typedSymbols`)."""

from std.collections import Dict
from std.math import log
from .term import (
    TermArena, TermId, VarId, SymId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_ABS, SYM_EQ,
)
from .clause import Clause, ClauseId
from .split_stack import empty_labels_better


def _add_term_occurrences(
    mut occurrences: Dict[Tuple[TermId, Int], Int],
    mut stack: List[Tuple[TermId, Int]],
    tid: TermId,
    depth: Int,
    count: Int,
):
    var key = (tid, depth)
    var previous = occurrences.get(key).or_else(0)
    occurrences[key] = previous + count
    if previous == 0:
        stack.append(key)


def _clause_typed_symbols_and_vars(arena: TermArena, c: Clause) -> Tuple[Int, Int]:
    """MetiTarski 2.4 `Literal.sml:188-192` + `Atom.sml:216-217` + `Term.sml:351-369`
    depth-aware `typedSymbols` and distinct free variable count.
    """
    var clause_vars = Dict[VarId, Bool]()
    var total = 0
    for li in range(len(c.lits)):
        ref lit = c.lits[li]
        ref anode = arena.nodes[Int(lit.atom)]
        # `Atom.typedSymbols`: predicate itself contributes 1 (`Atom.sml:217`).
        total += 1
        # `Literal.typedSymbols`: positive equality gets +1000 penalty (`Literal.sml:188`).
        if not lit.negated and anode.kind == KIND_APP and anode.sym == SYM_EQ:
            total += 1000
        if anode.kind != KIND_APP:
            continue
        var astart = Int(anode.data)
        var aarity = Int(anode.arity)
        for ai in range(aarity):
            var term_vars = Dict[VarId, Bool]()
            var occurrences = Dict[Tuple[TermId, Int], Int]()
            var stack = List[Tuple[TermId, Int]]()
            var root = arena.arg_pool[astart + ai]
            occurrences[(root, 1)] = 1
            stack.append((root, 1))
            while len(stack) > 0:
                var item = stack.pop()
                var cur = item[0]
                var depth = item[1]
                var count = occurrences.get(item).or_else(0)
                _ = occurrences.pop(item, 0)
                ref node = arena.nodes[Int(cur)]
                if node.kind == KIND_VAR:
                    clause_vars[node.data] = True
                    term_vars[node.data] = True
                    total += 10 * count
                elif node.kind == KIND_RAT:
                    total += count
                else:
                    var sym = node.sym
                    var ar = Int(node.arity)
                    if ar == 0:
                        continue
                    var start = Int(node.data)
                    if sym == SYM_ADD or sym == SYM_SUB or sym == SYM_NEG:
                        total += 7 * count
                        for i in range(ar):
                            _add_term_occurrences(occurrences, stack, arena.arg_pool[start + i], depth, count)
                    elif sym == SYM_MUL:
                        total += 12 * count
                        for i in range(ar):
                            _add_term_occurrences(occurrences, stack, arena.arg_pool[start + i], depth + 1, count)
                    elif sym == SYM_POW and ar == 2:
                        total += 7 * count
                        _add_term_occurrences(occurrences, stack, arena.arg_pool[start], depth + 1, count)
                        _add_term_occurrences(occurrences, stack, arena.arg_pool[start + 1], depth, count)
                    elif sym == SYM_DIV:
                        total += 25 * count
                        for i in range(ar):
                            _add_term_occurrences(occurrences, stack, arena.arg_pool[start + i], depth, count)
                    elif sym == SYM_ABS:
                        total += 450 * count
                        for i in range(ar):
                            _add_term_occurrences(occurrences, stack, arena.arg_pool[start + i], depth, count)
                    else:
                        total += 100 * depth * count
                        for i in range(ar):
                            _add_term_occurrences(occurrences, stack, arena.arg_pool[start + i], depth, count)
            total += 440 * len(term_vars)
    return (total, len(clause_vars))


comptime DEFAULT_MAX_WEIGHT: Float64 = 2000.0
comptime DEFAULT_SOS_WEIGHT_FACTOR: Float64 = 2.0


def clause_priority_weight(
    arena: TermArena,
    c: Clause,
    sos_weight_factor: Float64 = DEFAULT_SOS_WEIGHT_FACTOR,
) -> Float64:
    """MetiTarski 2.4 `Waiting.sml:141-199` multiplicative clause weight (smaller = popped earlier):
      `dist * (typedSymbols / 100) * (numVars + 1)^0.4 * (numLits)^0.1 + ln(id) / 10`
      multiplied by `sos_weight_factor` (default `2.0`) when not in SOS.
    """
    if len(c.lits) == 0:
        return -1.0e9
    var sv = _clause_typed_symbols_and_vars(arena, c)
    var sym_w = Float64(sv[0]) / 100.0
    var var_w = Float64(sv[1] + 1) ** 0.4
    var lit_w = Float64(len(c.lits)) ** 0.1
    var dist = c.distance if c.distance > 0.0 else 1.0
    var cid = Int(c.id)
    var prio = log(Float64(cid if cid >= 1 else 1)) / 10.0
    var total = dist * sym_w * var_w * lit_w + prio
    if not c.is_sos:
        total *= sos_weight_factor
    return total


@fieldwise_init
struct _HeapEntry(Copyable, Movable):
    var weight: Float64
    var clause: Clause

    def lt(self, other: Self) -> Bool:
        if self.weight != other.weight:
            return self.weight < other.weight
        return self.clause.id < other.clause.id


struct WaitingQueue(Movable):
    """Binary min-heap of passive clauses with immediate `empty_clauses` and `priority_clauses` slots
    (matching MetiTarski 2.4 `Waiting.sml:57-58, 209`).
    """

    var heap: List[_HeapEntry]
    var priority_clauses: List[Clause]
    var empty_clauses: List[Clause]
    var max_weight: Float64
    var sos_weight_factor: Float64

    def __init__(
        out self,
        max_weight: Float64 = DEFAULT_MAX_WEIGHT,
        sos_weight_factor: Float64 = DEFAULT_SOS_WEIGHT_FACTOR,
    ):
        self.heap = List[_HeapEntry]()
        self.priority_clauses = List[Clause]()
        self.empty_clauses = List[Clause]()
        self.max_weight = max_weight
        self.sos_weight_factor = sos_weight_factor

    def is_empty(self) -> Bool:
        return len(self.empty_clauses) == 0 and len(self.priority_clauses) == 0 and len(self.heap) == 0

    def size(self) -> Int:
        return len(self.heap) + len(self.priority_clauses) + len(self.empty_clauses)

    def _push_empty(mut self, var c: Clause):
        """Retain all distinct-label empty clauses (deduplicated by exact sorted label list)."""
        for i in range(len(self.empty_clauses)):
            ref cur = self.empty_clauses[i]
            if len(cur.labels) == len(c.labels):
                var same = True
                for j in range(len(cur.labels)):
                    if cur.labels[j] != c.labels[j]:
                        same = False
                        break
                if same:
                    return
        self.empty_clauses.append(c^)

    def push_front(mut self, var c: Clause):
        """MetiTarski `Waiting.addToFrontOfQueue` (used for `split_right` after backtracking)."""
        if len(c.lits) == 0:
            self._push_empty(c^)
            return
        self.priority_clauses.append(c^)

    def push(mut self, arena: TermArena, var c: Clause, bypass_max_weight: Bool = False):
        if len(c.lits) == 0:
            self._push_empty(c^)
            return
        var w = clause_priority_weight(arena, c, self.sos_weight_factor)
        if not bypass_max_weight and self.max_weight > 0.0 and w > self.max_weight:
            return
        self.heap.append(_HeapEntry(w, c^))
        var idx = len(self.heap) - 1
        while idx > 0:
            var parent = (idx - 1) // 2
            if self.heap[idx].lt(self.heap[parent]):
                var tmp = self.heap[idx].copy()
                self.heap[idx] = self.heap[parent].copy()
                self.heap[parent] = tmp^
                idx = parent
            else:
                break

    def pop(mut self) -> Optional[Clause]:
        if len(self.empty_clauses) > 0:
            var best_idx = 0
            for i in range(1, len(self.empty_clauses)):
                if empty_labels_better(self.empty_clauses[i].labels, self.empty_clauses[best_idx].labels):
                    best_idx = i
            return self.empty_clauses.pop(best_idx)
        if len(self.priority_clauses) > 0:
            return self.priority_clauses.pop()
        var n = len(self.heap)
        if n == 0:
            return None
        var top = self.heap[0].clause.copy()
        var last = self.heap.pop()
        if len(self.heap) > 0:
            self.heap[0] = last^
            var idx = 0
            var m = len(self.heap)
            while True:
                var left = 2 * idx + 1
                var right = 2 * idx + 2
                var smallest = idx
                if left < m and self.heap[left].lt(self.heap[smallest]):
                    smallest = left
                if right < m and self.heap[right].lt(self.heap[smallest]):
                    smallest = right
                if smallest == idx:
                    break
                var tmp = self.heap[idx].copy()
                self.heap[idx] = self.heap[smallest].copy()
                self.heap[smallest] = tmp^
                idx = smallest
        return top^
