"""Derived-clause representation and pure given-clause split inference generation."""

from .term import TermArena, SYM_EQ
from .clause import Clause, Literal, ProofId, NO_PROOF, INF_SPLIT, INF_DECISION
from .kbo import select_maximal_literals
from .arith import (
    product_split_clause, equals_split_clause, square_split_clause, quotient_zero_split_clause,
)
from .rcf import sturm_deduce_sf_bounds
from .prover_config import ProverConfig


def _idx_in_list(idx: Int, indices: List[Int]) -> Bool:
    for i in range(len(indices)):
        if indices[i] == idx:
            return True
    return False


def _split_lits_by_max(
    arena: TermArena,
    lits: List[Literal],
    ground_only: Bool = True,
) -> Tuple[List[Literal], List[Literal]]:
    """Partition `lits` into `(largest_lits, non_largest_lits)` via `select_maximal_literals`."""
    var selected = select_maximal_literals(arena, lits, ground_only)
    var max_lits = List[Literal](capacity=len(selected))
    var non_max = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        if _idx_in_list(i, selected):
            max_lits.append(lits[i])
        else:
            non_max.append(lits[i])
    return (max_lits^, non_max^)


struct _DerivedClause(Copyable, Movable):
    """One candidate clause derived during a given-clause deduction step prior to uniform-distance
    and utility-sorted admission (`Resolution.sml:463`, `Active.sml:1325`).
    """

    var lits: List[Literal]
    var labels: List[Int32]
    var is_sos: Bool
    var rule: UInt8
    var parents: List[ProofId]
    var note: String
    var skip_rewrite_pid: ProofId

    def __init__(
        out self,
        var lits: List[Literal],
        var labels: List[Int32],
        is_sos: Bool,
        rule: UInt8,
        var parents: List[ProofId],
        note: String,
        skip_rewrite_pid: ProofId = NO_PROOF,
    ):
        self.lits = lits^
        self.labels = labels^
        self.is_sos = is_sos
        self.rule = rule
        self.parents = parents^
        self.note = note
        self.skip_rewrite_pid = skip_rewrite_pid

    def __init__(out self, *, copy: Self):
        self.lits = copy.lits.copy()
        self.labels = copy.labels.copy()
        self.is_sos = copy.is_sos
        self.rule = copy.rule
        self.parents = copy.parents.copy()
        self.note = copy.note
        self.skip_rewrite_pid = copy.skip_rewrite_pid


def collect_case_split_inferences(
    mut arena: TermArena,
    given: Clause,
    config: ProverConfig,
    ground_only: Bool,
    mut step_derived: List[_DerivedClause],
) raises:
    var max_part = _split_lits_by_max(arena, given.lits, ground_only)
    ref max_lits = max_part[0]
    ref non_max_lits = max_part[1]

    # 1. Product sign-splitting restricted to `largestLiterals` (`Active.sml:103`).
    var p_splits = product_split_clause(arena, max_lits, ground_only=ground_only)
    for si in range(len(p_splits)):
        var br = p_splits[si].copy()
        for ni in range(len(non_max_lits)):
            br.append(non_max_lits[ni])
        var parents: List[ProofId] = [given.proof_id]
        # Zero-factor branches contain three replacement literals plus one equality per guard.
        var product_note = String("product_split_zero") if si == 2 and len(br) > len(given.lits) + 2 else String("product_split")
        step_derived.append(_DerivedClause(br^, given.labels.copy(), given.is_sos, INF_SPLIT, parents^, product_note))

    # 2. Ground quotient sign-splitting restricted to `largestLiterals` (guarded by config toggle).
    if config.use_quotient_zero_split and (not config.use_sos or given.is_sos):
        var q_splits = quotient_zero_split_clause(arena, max_lits)
        for si in range(len(q_splits)):
            var br = q_splits[si].copy()
            for ni in range(len(non_max_lits)):
                br.append(non_max_lits[ni])
            var parents: List[ProofId] = [given.proof_id]
            step_derived.append(_DerivedClause(br^, given.labels.copy(), given.is_sos, INF_SPLIT, parents^, "quotient_split"))

    # 3. Equality splitting restricted to `largestLiterals` + Skolem check (`Active.sml:117, 134`).
    if not config.use_sos or given.is_sos:
        var eq_cands = List[Literal]()
        var eq_rest = non_max_lits.copy()
        for mi in range(len(max_lits)):
            ref ml = max_lits[mi]
            if (not ml.negated and arena.is_app(ml.atom)
                    and arena.nodes[Int(ml.atom)].sym == SYM_EQ
                    and arena.has_skolem_const(ml.atom)):
                eq_cands.append(ml)
            else:
                eq_rest.append(ml)
        if len(eq_cands) > 0:
            var eq_splits = equals_split_clause(
                arena, eq_cands,
                skip_piecewise=config.skip_piecewise_eq_split,
                ground_only=ground_only,
            )
            for si in range(len(eq_splits)):
                var br = eq_splits[si].copy()
                for ni in range(len(eq_rest)):
                    br.append(eq_rest[ni])
                var parents: List[ProofId] = [given.proof_id]
                step_derived.append(
                    _DerivedClause(
                        br^, given.labels.copy(), given.is_sos, INF_SPLIT,
                        parents^, "equals_split", skip_rewrite_pid=given.proof_id,
                    )
                )

        # 4. Square/product-zero splitting restricted to `largestLiterals` (`Active.sml:236`).
        var sq_splits = square_split_clause(arena, max_lits, ground_only=ground_only)
        for si in range(len(sq_splits)):
            var br = sq_splits[si].copy()
            for ni in range(len(non_max_lits)):
                br.append(non_max_lits[ni])
            var parents: List[ProofId] = [given.proof_id]
            step_derived.append(_DerivedClause(br^, given.labels.copy(), given.is_sos, INF_SPLIT, parents^, "square_split"))


def collect_sturm_inferences(
    mut arena: TermArena,
    given: Clause,
    config: ProverConfig,
    mut step_derived: List[_DerivedClause],
) raises:
    if config.use_sturm_deduce and (not config.use_sos or given.is_sos):
        var sf_bounds = sturm_deduce_sf_bounds(arena, given.lits)
        for bi in range(len(sf_bounds)):
            var parents: List[ProofId] = [given.proof_id]
            step_derived.append(
                _DerivedClause(sf_bounds[bi].copy(), given.labels.copy(), given.is_sos, INF_DECISION, parents^, "sturm_sf_bound")
            )
