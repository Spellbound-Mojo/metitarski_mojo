"""On-demand ordered factor candidate generation for eager clause factoring."""

from std.collections import Dict
from fp.data import Result, Ok, Err
from .term import TermArena, Subst, SYM_EQ
from .clause import Literal, Clause
from .kbo import select_maximal_literals, select_maximal_literals_checked, kbo_error_message, KBOFailure
from .arith import simplify_clause_arith_checked


struct FactorCursor(Copyable, Movable):
    var selected: List[Int]
    var si: Int
    var sj: Int
    var orientation: Int

    def __init__(out self, arena: TermArena, lits: List[Literal], ground_only: Bool) raises:
        self.selected = select_maximal_literals(arena, lits, ground_only)
        self.si = 0
        self.sj = 1
        self.orientation = 0

    def __init__(out self, var selected: List[Int]):
        self.selected = selected^
        self.si = 0
        self.sj = 1
        self.orientation = 0

    @staticmethod
    def create(arena: TermArena, lits: List[Literal], ground_only: Bool) -> Result[FactorCursor, KBOFailure]:
        var selection = select_maximal_literals_checked(arena, lits, ground_only)
        if selection.is_err():
            return Err(selection.get[1]().value.copy())
        return Ok(FactorCursor(selection.get[0]().value.copy()))

    def next_checked(
        mut self,
        mut arena: TermArena,
        cl_lits: List[Literal],
        ground_only: Bool,
        arith_ground_only: Bool,
        mut local_seen: Dict[String, Bool],
        mut generated: Int,
    ) raises -> Result[Optional[List[Literal]], KBOFailure]:
        while self.si < len(self.selected):
            var i = self.selected[self.si]
            ref li = cl_lits[i]
            if not arena.is_app(li.atom):
                self.si += 1
                self.sj = self.si + 1
                self.orientation = 0
                continue
            if self.sj <= self.si:
                self.sj = self.si + 1
                self.orientation = 0
            if self.sj >= len(self.selected):
                self.si += 1
                self.sj = self.si + 1
                self.orientation = 0
                continue

            var j = self.selected[self.sj]
            ref lj = cl_lits[j]
            var sym_i = arena.nodes[Int(li.atom)].sym
            if li.negated != lj.negated or not arena.is_app(lj.atom) or sym_i != arena.nodes[Int(lj.atom)].sym:
                self.sj += 1
                self.orientation = 0
                continue
            var is_eq = sym_i == SYM_EQ and Int(arena.nodes[Int(li.atom)].arity) == 2
            var n_orient = 2 if is_eq and Int(arena.nodes[Int(lj.atom)].arity) == 2 else 1
            if self.orientation >= n_orient:
                self.sj += 1
                self.orientation = 0
                continue
            var orientation = self.orientation
            self.orientation += 1

            var subst = Subst()
            var ok: Bool
            if orientation == 0:
                ok = arena.unify(li.atom, lj.atom, subst)
            else:
                var l1 = arena.arg(li.atom, 0)
                var r1 = arena.arg(li.atom, 1)
                var l2 = arena.arg(lj.atom, 0)
                var r2 = arena.arg(lj.atom, 1)
                ok = (l2 != r2) and arena.unify(l1, r2, subst) and arena.unify(r1, l2, subst)
            if not ok:
                continue

            var out = List[Literal](capacity=len(cl_lits) - 1)
            for k in range(len(cl_lits)):
                if k != j:
                    out.append(Literal(cl_lits[k].negated, arena.apply_subst(cl_lits[k].atom, subst)))
            var simplified = simplify_clause_arith_checked(arena, out, ground_only=arith_ground_only)
            if simplified.is_err():
                return Err(simplified.get[1]().value.copy())
            if case .Some(simplified_lits) = simplified.get[0]().value:
                var factor_key = Clause(0, simplified_lits.copy()).canonical_key()
                if factor_key in local_seen:
                    continue
                local_seen[factor_key] = True
                generated += 1
                return Ok(Optional[List[Literal]](out^))
            continue
        return Ok(Optional[List[Literal]]())


    def next(
        mut self,
        mut arena: TermArena,
        cl_lits: List[Literal],
        ground_only: Bool,
        arith_ground_only: Bool,
        mut local_seen: Dict[String, Bool],
        mut generated: Int,
    ) raises -> Optional[List[Literal]]:
        """Temporary raising adapter; use `next_checked`."""
        var result = self.next_checked(
            arena, cl_lits, ground_only, arith_ground_only, local_seen, generated
        )
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()
