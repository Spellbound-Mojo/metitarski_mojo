"""Bounded exact-rational model history for the RCF cascade."""

from std.collections import Dict
from apn_mojo import Rational
from .term import TermArena, SymId, SYM_PI
from .clause import Literal
from .model_eval import _model_satisfies_clauses


struct ModelHistory(Movable):
    var entries: List[Dict[SymId, Rational]]
    var max_models: Int

    def __init__(out self, max_models: Int = 64):
        self.entries = List[Dict[SymId, Rational]]()
        self.max_models = max_models

    def record(mut self, var model: Dict[SymId, Rational]):
        if len(model) == 0:
            return
        # Guard against huge-denominator witnesses poisoning exact evaluation on high-degree queries.
        for entry in model.items():
            if (
                entry.value.numerator().magnitude_bit_length() > 36
                or entry.value.denominator().magnitude_bit_length() > 20
            ):
                return
        if len(self.entries) >= self.max_models:
            _ = self.entries.pop(0)
        self.entries.append(model^)

    def has_satisfying_model(
        self,
        arena: TermArena,
        clauses: List[List[Literal]],
        pi_bounds: Tuple[Rational, Rational],
    ) raises -> Bool:
        for i in range(len(self.entries) - 1, -1, -1):
            ref model = self.entries[i]
            if SYM_PI in model:
                var pi = model[SYM_PI]
                if pi <= pi_bounds[0] or pi >= pi_bounds[1]:
                    continue
            if _model_satisfies_clauses(arena, clauses, model):
                return True
        return False
