"""Unit reduction and forward syntactic subsumption for clause admission."""

from .term import TermArena
from .clause import (
    Literal, Clause, ProofId, MTProof,
    INF_RESOLVE, merge_labels, clause_subsumes,
)
from .rewrite import UnitStore
from .split_stack import SplitStack, RestoredClause, labels_subset


comptime UNIT_REDUCE_KEEP: UInt8 = 0
comptime UNIT_REDUCE_DROP: UInt8 = 1
comptime UNIT_REDUCE_EMPTY: UInt8 = 2


def reduce_clause_with_units(
    arena: TermArena,
    units: UnitStore,
    mut splits: SplitStack,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut labels: List[Int32],
    mut pid: ProofId,
    distance: Float64,
    is_sos: Bool,
    note: String,
) raises -> UInt8:
    var i = 0
    while i < len(lits):
        var check = units.check_literal(arena, lits[i], labels)
        if check[0] == 1:
            return UNIT_REDUCE_DROP
        if check[0] == 2:
            _ = lits.pop(i)
            var parents: List[ProofId] = [pid, check[1]]
            pid = proof.record(INF_RESOLVE, lits, parents^, "unit_del")
            if len(lits) == 0:
                return UNIT_REDUCE_EMPTY
        else:
            i += 1

    if splits.depth() > 0:
        i = 0
        while i < len(lits):
            var check = units.check_literal_cross_level(arena, lits[i], labels, splits)
            if check[0] == 1:
                splits.save_deleted_clause(
                    check[2],
                    RestoredClause(lits.copy(), labels.copy(), pid, distance, is_sos, note),
                )
                return UNIT_REDUCE_DROP
            if check[0] == 2:
                var new_labels = merge_labels(labels, check[2])
                splits.save_deleted_clause(
                    new_labels,
                    RestoredClause(lits.copy(), labels.copy(), pid, distance, is_sos, note),
                )
                _ = lits.pop(i)
                labels = new_labels^
                var parents: List[ProofId] = [pid, check[1]]
                pid = proof.record(INF_RESOLVE, lits, parents^, "unit_del")
                if len(lits) == 0:
                    return UNIT_REDUCE_EMPTY
            else:
                i += 1
    return UNIT_REDUCE_KEEP


def is_forward_subsumed(
    arena: TermArena,
    active: List[Clause],
    clause: Clause,
    mut splits: SplitStack,
) raises -> Bool:
    for i in range(len(active)):
        ref candidate = active[i]
        if len(candidate.lits) > len(clause.lits):
            continue
        if splits.is_deleted(candidate.labels):
            continue
        if labels_subset(candidate.labels, clause.labels):
            if clause_subsumes(arena, candidate, clause):
                return True
        elif splits.depth() > 0:
            if clause_subsumes(arena, candidate, clause):
                splits.save_deleted_clause(
                    candidate.labels.copy(),
                    RestoredClause(
                        clause.lits.copy(), clause.labels.copy(), clause.proof_id,
                        clause.distance, clause.is_sos, clause.origin_name,
                    ),
                )
                return True
    return False
