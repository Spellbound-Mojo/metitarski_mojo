"""Iterative top-symbol / polarity discrimination index (`LiteralNet`) for active clauses.

Avoids linear scans over all active clauses during binary resolution by bucketing active
clauses by `(polarity, predicate_sym, lhs_head_tag, rhs_head_tag)`, with wildcard tags
for variables so unification candidates are retrieved in O(bucket_size).
"""

from std.collections import Dict
from fp.data import Result, Ok, Err
from .term import TermArena, TermId, SYM_EQ
from .clause import Literal, Clause, HEAD_ANY, HEAD_RAT, term_head_tag, lit_bucket_key
from .kbo import select_maximal_literals_checked, kbo_error_message, KBOFailure


struct LiteralNet(Movable):
    """Two-level top-symbol index over KBO-maximal literals of active clauses."""

    var buckets: Dict[String, List[Int]]

    def __init__(out self):
        self.buckets = Dict[String, List[Int]]()

    def clear(mut self):
        self.buckets.clear()

    def insert_clause_checked(
        mut self,
        arena: TermArena,
        active_idx: Int,
        cl: Clause,
        ground_only: Bool = True,
    ) raises -> Result[NoneType, KBOFailure]:
        var selection = select_maximal_literals_checked(arena, cl.lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        ref sel = selection.get[0]().value
        var added_keys = Dict[String, Bool]()
        for i in range(len(sel)):
            ref lit = cl.lits[sel[i]]
            if not arena.is_app(lit.atom):
                continue
            ref nd = arena.nodes[Int(lit.atom)]
            # MetiTarski `Active.sml:893, 1042`: skip equality atoms `=`
            # (handled solely by paramodulation, rewriting, and reflexivity resolution).
            if nd.sym == SYM_EQ:
                continue
            var h0 = term_head_tag(arena, arena.arg(lit.atom, 0)) if nd.arity >= 1 else HEAD_ANY
            var h1 = term_head_tag(arena, arena.arg(lit.atom, 1)) if nd.arity >= 2 else HEAD_ANY
            var key = lit_bucket_key(lit.negated, Int(nd.sym), h0, h1)
            if key in added_keys:
                continue
            added_keys[key] = True
            if key not in self.buckets:
                var lst = List[Int]()
                lst.append(active_idx)
                self.buckets[key] = lst^
            else:
                self.buckets[key].append(active_idx)
        return Ok(NoneType())

    def insert_clause(
        mut self,
        arena: TermArena,
        active_idx: Int,
        cl: Clause,
        ground_only: Bool = True,
    ) raises:
        """Temporary raising adapter; use `insert_clause_checked`."""
        var result = self.insert_clause_checked(arena, active_idx, cl, ground_only)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))

    def _collect_bucket(self, key: String, mut seen: Dict[Int, Bool], mut out: List[Int]) raises:
        if key not in self.buckets:
            return
        ref lst = self.buckets[key]
        for i in range(len(lst)):
            var idx = lst[i]
            if idx not in seen:
                seen[idx] = True
                out.append(idx)

    def query_complementary_checked(
        self,
        arena: TermArena,
        cl: Clause,
        ground_only: Bool = True,
    ) raises -> Result[List[Int], KBOFailure]:
        """Return candidate active clause indices whose maximal literals may unify complementarily with `cl`."""
        var selection = select_maximal_literals_checked(arena, cl.lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        ref sel = selection.get[0]().value
        var seen = Dict[Int, Bool]()
        var out = List[Int]()

        for i in range(len(sel)):
            ref lit = cl.lits[sel[i]]
            if not arena.is_app(lit.atom):
                continue
            ref nd = arena.nodes[Int(lit.atom)]
            # MetiTarski `Active.sml:893, 1042`: skip equality atoms `=`
            # (handled solely by paramodulation, rewriting, and reflexivity resolution).
            if nd.sym == SYM_EQ:
                continue
            var target_neg = not lit.negated
            var psym = Int(nd.sym)
            var h0 = term_head_tag(arena, arena.arg(lit.atom, 0)) if nd.arity >= 1 else HEAD_ANY
            var h1 = term_head_tag(arena, arena.arg(lit.atom, 1)) if nd.arity >= 2 else HEAD_ANY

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
                self._collect_bucket(lit_bucket_key(target_neg, psym, h0, h1), seen, out)
                self._collect_bucket(lit_bucket_key(target_neg, psym, HEAD_ANY, h1), seen, out)
                self._collect_bucket(lit_bucket_key(target_neg, psym, h0, HEAD_ANY), seen, out)
                self._collect_bucket(lit_bucket_key(target_neg, psym, HEAD_ANY, HEAD_ANY), seen, out)
        return Ok(out^)


    def query_complementary(
        self,
        arena: TermArena,
        cl: Clause,
        ground_only: Bool = True,
    ) raises -> List[Int]:
        """Temporary raising adapter; use `query_complementary_checked`."""
        var result = self.query_complementary_checked(arena, cl, ground_only)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()
