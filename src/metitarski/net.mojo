"""Iterative top-symbol / polarity discrimination index (`LiteralNet`) for active clauses.

Avoids linear scans over all active clauses during binary resolution by bucketing active
clauses by `(polarity, predicate_sym, lhs_head_tag, rhs_head_tag)`, with wildcard tags
for variables so unification candidates are retrieved in O(bucket_size).
"""

from std.collections import Dict
from .term import TermArena, TermId, KIND_VAR, KIND_RAT, KIND_APP
from .clause import Literal, Clause
from .kbo import select_maximal_literals


comptime HEAD_ANY: Int = -1
comptime HEAD_RAT: Int = -2


def _head_tag(arena: TermArena, tid: TermId) -> Int:
    ref nd = arena.nodes[Int(tid)]
    if nd.kind == KIND_VAR:
        return HEAD_ANY
    if nd.kind == KIND_RAT:
        return HEAD_RAT
    return Int(nd.sym)


def _bucket_key(negated: Bool, pred_sym: Int, h0: Int, h1: Int) -> String:
    return String("1:" if negated else "0:", pred_sym, ":", h0, ":", h1)


struct LiteralNet(Movable):
    """Two-level top-symbol index over KBO-maximal literals of active clauses."""

    var buckets: Dict[String, List[Int]]

    def __init__(out self):
        self.buckets = Dict[String, List[Int]]()

    def clear(mut self):
        self.buckets.clear()

    def insert_clause(mut self, arena: TermArena, active_idx: Int, cl: Clause):
        var sel = select_maximal_literals(arena, cl.lits)
        var added_keys = Dict[String, Bool]()
        for i in range(len(sel)):
            ref lit = cl.lits[sel[i]]
            if not arena.is_app(lit.atom):
                continue
            ref nd = arena.nodes[Int(lit.atom)]
            var h0 = _head_tag(arena, arena.arg(lit.atom, 0)) if nd.arity >= 1 else HEAD_ANY
            var h1 = _head_tag(arena, arena.arg(lit.atom, 1)) if nd.arity >= 2 else HEAD_ANY
            var key = _bucket_key(lit.negated, Int(nd.sym), h0, h1)
            if key in added_keys:
                continue
            added_keys[key] = True
            if key not in self.buckets:
                var lst = List[Int]()
                lst.append(active_idx)
                self.buckets[key] = lst^
            else:
                try:
                    self.buckets[key].append(active_idx)
                except:
                    pass

    def _collect_bucket(self, key: String, mut seen: Dict[Int, Bool], mut out: List[Int]):
        if key not in self.buckets:
            return
        try:
            ref lst = self.buckets[key]
            for i in range(len(lst)):
                var idx = lst[i]
                if idx not in seen:
                    seen[idx] = True
                    out.append(idx)
        except:
            pass

    def query_complementary(self, arena: TermArena, cl: Clause) -> List[Int]:
        """Return candidate active clause indices whose maximal literals may unify complementarily with `cl`."""
        var sel = select_maximal_literals(arena, cl.lits)
        var seen = Dict[Int, Bool]()
        var out = List[Int]()

        for i in range(len(sel)):
            ref lit = cl.lits[sel[i]]
            if not arena.is_app(lit.atom):
                continue
            ref nd = arena.nodes[Int(lit.atom)]
            var target_neg = not lit.negated
            var psym = Int(nd.sym)
            var h0 = _head_tag(arena, arena.arg(lit.atom, 0)) if nd.arity >= 1 else HEAD_ANY
            var h1 = _head_tag(arena, arena.arg(lit.atom, 1)) if nd.arity >= 2 else HEAD_ANY

            if h0 == HEAD_ANY or h1 == HEAD_ANY:
                # Query literal has a variable on LHS or RHS: match any bucket with matching polarity & pred.
                var prefix = String("1:" if target_neg else "0:", psym, ":")
                for entry in self.buckets.items():
                    if entry.key.startswith(prefix):
                        for k in range(len(entry.value)):
                            var idx = entry.value[k]
                            if idx not in seen:
                                seen[idx] = True
                                out.append(idx)
            else:
                # Query literal has concrete heads `(h0, h1)`: only 4 buckets can unify!
                self._collect_bucket(_bucket_key(target_neg, psym, h0, h1), seen, out)
                self._collect_bucket(_bucket_key(target_neg, psym, HEAD_ANY, h1), seen, out)
                self._collect_bucket(_bucket_key(target_neg, psym, h0, HEAD_ANY), seen, out)
                self._collect_bucket(_bucket_key(target_neg, psym, HEAD_ANY, HEAD_ANY), seen, out)
        return out^
