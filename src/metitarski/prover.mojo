"""Iterative MetiTarski given-clause resolution + paramodulation + SplitStack + RCF prover loop."""

from std.collections import Dict
from std.time import perf_counter_ns
from fp.adt import Choice
from fp.data import Result, Ok, Err
from .term import (
    TermArena, TermId,
    KIND_APP, SYM_EQ, SYM_LE, SYM_ABS,
    is_special_sym,
)
from .clause import (
    Literal, Clause, ClauseId, ProofId, NO_PROOF, MTProof,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION, INF_SPLIT, INF_CASE_SPLIT,
    INF_SUBST, INF_RESOLVE,
    sort_and_dedup_lits, simplify_clause_eq_rules,
    merge_labels, clause_subsumes,
)
from .kbo import (
    kbo_compare_checked, kbo_error_message, select_maximal_literals_checked,
    KBO_GREATER, KBO_LESS, KBOFailure,
)
from .arith import simplify_clause_arith_checked
from .rcf import RCFEngine, RCF_UNSAT
from .waiting import WaitingQueue, clause_priority_weight
from .net import LiteralNet
from .rewrite import RewriteSet, UnitStore
from .split_stack import SplitStack, RestoredClause, labels_subset, labels_contains, empty_labels_better
from .refute import preflight_refute
from .axioms import AxiomDef, auto_include_axioms
from .prover_config import (
    ProverConfig, ValidatedProverConfig,
    validate_prover_config, config_validation_message, _validated_config_or_raise,
)
from .prove_result import (
    ProveResult, ProveOutcome,
    ProofSucceeded, ProofCounterexample, ProofExhausted, ProofLimit,
)
from .clause_simplification import (
    demodulate_clause_checked, apply_neq_convs_checked, expand_abbrevs_checked,
)
from .factoring import FactorCursor
from .clause_admission import (
    reduce_clause_with_units, is_forward_subsumed,
    UNIT_REDUCE_DROP, UNIT_REDUCE_EMPTY,
)
from .inference import (
    _idx_in_list, _DerivedClause,
    collect_case_split_inferences_checked, collect_sturm_inferences,
    collect_resolve_pair_checked, collect_paramodulate_checked, collect_reflexivity_resolve_checked,
)


comptime _EmptyClause = Optional[Tuple[ProofId, List[Int32]]]
comptime _AdmittedClause = Optional[Tuple[List[Literal], List[Int32], ProofId]]
comptime _Admission = Tuple[_EmptyClause, _AdmittedClause]
comptime _SplitLeft = Tuple[UInt8, Optional[Clause], _EmptyClause, List[Int32]]


def _split_drop(var labels: List[Int32]) -> _SplitLeft:
    return (UInt8(1), Optional[Clause](), _EmptyClause(), labels^)


def _split_empty(pid: ProofId, var labels: List[Int32]) -> _SplitLeft:
    var found: _EmptyClause = (pid, labels^)
    return (UInt8(0), Optional[Clause](), found^, List[Int32]())


def _split_refutation(var found: _EmptyClause) -> _SplitLeft:
    return (UInt8(0), Optional[Clause](), found^, List[Int32]())


def _split_ready(var clause: Clause) -> _SplitLeft:
    return (UInt8(2), Optional[Clause](clause^), _EmptyClause(), List[Int32]())


def _no_admission() -> _Admission:
    return (_EmptyClause(), _AdmittedClause())


def _empty_admission(pid: ProofId, var labels: List[Int32]) -> _Admission:
    var found: _EmptyClause = (pid, labels^)
    return (found^, _AdmittedClause())


def _clause_admission(var lits: List[Literal], var labels: List[Int32], pid: ProofId) -> _Admission:
    var admitted: _AdmittedClause = (lits^, labels^, pid)
    return (_EmptyClause(), admitted^)


def _clause_utility(arena: TermArena, lits: List[Literal]) -> Int:
    """MetiTarski `Active.sml:1327` `sort_utilitywise`:
    `0-lit -> -1`, `unit eq -> 0`, `unit -> 1`, `n-lit -> n`.
    """
    var n = len(lits)
    if n == 0:
        return -1
    if n == 1:
        ref l0 = lits[0]
        if not l0.negated and arena.is_app(l0.atom) and arena.nodes[Int(l0.atom)].sym == SYM_EQ:
            return 0
        return 1
    return n


def _has_positive_max_eq(arena: TermArena, cl: Clause, ground_only: Bool = True) -> Result[Bool, KBOFailure]:
    var selection = select_maximal_literals_checked(arena, cl.lits, ground_only)
    if selection.is_err():
        return Err(selection.get[1]().value.copy())
    ref sel = selection.get[0]().value
    for i in range(len(sel)):
        ref lit = cl.lits[sel[i]]
        if not lit.negated and arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_EQ:
            return Ok(True)
    return Ok(False)


struct Prover(Movable):
    """Stateful MetiTarski saturation prover with `LiteralNet`, `RewriteSet`, `UnitStore`, `SplitStack`, and 4-tier RCF."""

    var config: ProverConfig
    var rcf: RCFEngine
    var proof: MTProof
    var splits: SplitStack
    var active: List[Clause]
    var lit_net: LiteralNet
    var eq_active: List[Int]
    var rewrites: RewriteSet
    var units: UnitStore
    var waiting: WaitingQueue
    var alg_clauses: List[List[Literal]]
    var alg_proof_ids: List[ProofId]
    var alg_labels: List[List[Int32]]
    var univ_alg_clauses: List[List[Literal]]
    var univ_alg_pids: List[ProofId]
    var univ_alg_labels: List[List[Int32]]
    var seen_labels: Dict[String, List[Int32]]
    var no_split_pids: Dict[ProofId, Bool]
    var speculative_split_lits: Dict[ProofId, Literal]
    var next_clause_id: ClauseId
    var clauses_generated: Int
    var given_steps: Int
    var eff_max_alg_syms: Int
    var skipped_by_alg_or_weight: Bool
    var ground_only: Bool
    var _back_demod_depth: Int
    var start_ns: Int
    var limit_ns: Int

    def __init__(out self, validated: ValidatedProverConfig) raises:
        """Create a prover after revalidating the supplied configuration marker."""
        var config = _validated_config_or_raise(validated)
        self.config = config.copy()
        self.rcf = RCFEngine(rlimit=config.rcf_rlimit, tlimit_ms=config.rcf_tlimit_ms)
        self.proof = MTProof()
        self.splits = SplitStack(max_depth=config.max_split_depth)
        self.active = List[Clause]()
        self.lit_net = LiteralNet()
        self.eq_active = List[Int]()
        self.rewrites = RewriteSet()
        self.units = UnitStore()
        var mw = 0.0 if config.max_alg_clause_syms >= 500 else config.max_weight
        self.waiting = WaitingQueue(max_weight=mw)
        self.alg_clauses = List[List[Literal]]()
        self.alg_proof_ids = List[ProofId]()
        self.alg_labels = List[List[Int32]]()
        self.univ_alg_clauses = List[List[Literal]]()
        self.univ_alg_pids = List[ProofId]()
        self.univ_alg_labels = List[List[Int32]]()
        self.seen_labels = Dict[String, List[Int32]]()
        self.no_split_pids = Dict[ProofId, Bool]()
        self.speculative_split_lits = Dict[ProofId, Literal]()
        self.next_clause_id = 0
        self.clauses_generated = 0
        self.given_steps = 0
        self.eff_max_alg_syms = config.max_alg_clause_syms
        self.skipped_by_alg_or_weight = False
        self.ground_only = True
        self._back_demod_depth = 0
        self.start_ns = 0
        self.limit_ns = config.time_limit_ms * 1_000_000 if config.time_limit_ms > 0 else 0

    def __init__(out self, config: ProverConfig = ProverConfig()) raises:
        """Validate raw limits during the compatibility period before the next major API revision."""
        var validation = validate_prover_config(config)
        if not validation.is_ok():
            raise Error(config_validation_message(validation))
        self = Prover(ValidatedProverConfig(config.copy()))

    def _timed_out(self) -> Bool:
        if self.limit_ns <= 0:
            return False
        return Int(perf_counter_ns() - self.start_ns) >= self.limit_ns

    def _refutation_tlimit_ms(self) -> Int:
        """Timeout for full `alg_clauses` refutation: generous up to 2.5s (clamped to remaining budget)."""
        var target = self.config.rcf_tlimit_ms if self.config.rcf_tlimit_ms > 2500 else 2500
        if self.limit_ns > 0:
            var rem_ms = (self.limit_ns - Int(perf_counter_ns() - self.start_ns)) // 1_000_000
            if rem_ms <= 200:
                return 50
            var safe_rem = rem_ms - 200
            if safe_rem < target:
                return safe_rem
        return target

    def _union_alg_labels(self) -> List[Int32]:
        var out = List[Int32]()
        for i in range(len(self.alg_labels)):
            if len(self.alg_labels[i]) > 0:
                out = merge_labels(out, self.alg_labels[i])
        return out^

    def _arith_ground_only(self) -> Bool:
        return self.config.faithful_nonground_arith and self.ground_only

    def _index_clause(mut self, arena: TermArena, idx: Int, cl: Clause) raises -> Result[Bool, KBOFailure]:
        var inserted = self.lit_net.insert_clause_checked(arena, idx, cl, self.ground_only)
        if inserted.is_err():
            return Err(inserted.get[1]().value.copy())
        return _has_positive_max_eq(arena, cl, self.ground_only)

    def _rebuild_active_indices(mut self, arena: TermArena) raises -> Result[NoneType, KBOFailure]:
        self.lit_net.clear()
        self.eq_active.clear()
        for i in range(len(self.active)):
            var cl = self.active[i].copy()
            var has_eq = self._index_clause(arena, i, cl)
            if has_eq.is_err():
                return Err(has_eq.get[1]().value.copy())
            if has_eq.get[0]().value:
                self.eq_active.append(i)
        return Ok(NoneType())

    def _purge_deleted_clauses(mut self, arena: TermArena) raises -> Result[NoneType, KBOFailure]:
        """Remove all clauses carrying deleted split levels from `active`, `alg_*`, `rewrites`, `units`."""
        var new_active = List[Clause](capacity=len(self.active))
        self.lit_net.clear()
        self.eq_active.clear()
        for i in range(len(self.active)):
            if not self.splits.is_deleted(self.active[i].labels):
                var idx = len(new_active)
                var cl = self.active[i].copy()
                var has_eq = self._index_clause(arena, idx, cl)
                if has_eq.is_err():
                    return Err(has_eq.get[1]().value.copy())
                if has_eq.get[0]().value:
                    self.eq_active.append(idx)
                new_active.append(cl^)
        self.active = new_active^

        var new_alg = List[List[Literal]](capacity=len(self.alg_clauses))
        var new_pids = List[ProofId](capacity=len(self.alg_proof_ids))
        var new_lbls = List[List[Int32]](capacity=len(self.alg_labels))
        for i in range(len(self.alg_clauses)):
            if not self.splits.is_deleted(self.alg_labels[i]):
                new_alg.append(self.alg_clauses[i].copy())
                new_pids.append(self.alg_proof_ids[i])
                new_lbls.append(self.alg_labels[i].copy())
        self.alg_clauses = new_alg^
        self.alg_proof_ids = new_pids^
        self.alg_labels = new_lbls^

        var new_ualg = List[List[Literal]](capacity=len(self.univ_alg_clauses))
        var new_upids = List[ProofId](capacity=len(self.univ_alg_pids))
        var new_ulbls = List[List[Int32]](capacity=len(self.univ_alg_labels))
        for i in range(len(self.univ_alg_clauses)):
            if not self.splits.is_deleted(self.univ_alg_labels[i]):
                new_ualg.append(self.univ_alg_clauses[i].copy())
                new_upids.append(self.univ_alg_pids[i])
                new_ulbls.append(self.univ_alg_labels[i].copy())
        self.univ_alg_clauses = new_ualg^
        self.univ_alg_pids = new_upids^
        self.univ_alg_labels = new_ulbls^

        self.rewrites.purge_deleted(arena, self.splits)
        self.units.purge_deleted(arena, self.splits)
        return Ok(NoneType())

    def _check_alg_refutation(
        mut self,
        mut arena: TermArena,
        extra_lits: Optional[List[Literal]],
        extra_pid: ProofId,
        extra_labels: List[Int32],
    ) raises -> Optional[Tuple[ProofId, List[Int32]]]:
        """Test `self.alg_clauses` (plus optional `extra_lits`) for RCF contradiction WITHOUT inline
        unsat-core minimization (`SplitStack.sml:518` minimizes post-hoc after proof is found).

        When inside a split (`splits.depth() > 0`), checks subset-label clauses first so lower-level
        contradictions trigger clean non-chronological backjumping!
        """
        var tlim = self._refutation_tlimit_ms()
        if self.splits.depth() > 0:
            var sub_cls = List[List[Literal]]()
            var sub_pids = List[ProofId]()
            var sub_lbls = extra_labels.copy()
            var all_included = True
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], extra_labels):
                    sub_cls.append(self.alg_clauses[k].copy())
                    sub_pids.append(self.alg_proof_ids[k])
                else:
                    all_included = False
            if case .Some(el) = extra_lits:
                sub_cls.append(el.copy())
                sub_pids.append(extra_pid)
            if not all_included and len(sub_cls) > 0:
                if self.rcf.check_sat(arena, sub_cls, quick=False, tlimit_override_ms=tlim) == RCF_UNSAT:
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, sub_pids^, "rcf_contradiction")
                    return (ref_pid, sub_lbls^)
                if self._timed_out():
                    return None
                tlim = self._refutation_tlimit_ms()

        var full_cls = self.alg_clauses.copy()
        var full_pids = self.alg_proof_ids.copy()
        var full_lbls = self._union_alg_labels()
        if case .Some(el) = extra_lits:
            full_cls.append(el.copy())
            full_pids.append(extra_pid)
            full_lbls = merge_labels(full_lbls, extra_labels)

        if len(full_cls) == 0:
            return None
        if self.rcf.check_sat(arena, full_cls, quick=False, tlimit_override_ms=tlim) == RCF_UNSAT:
            var empty = List[Literal]()
            var ref_pid = self.proof.record(INF_DECISION, empty, full_pids^, "rcf_contradiction")
            return (ref_pid, full_lbls^)
        return None

    def _has_univ_alg_pid(self, pid: ProofId) -> Bool:
        for i in range(len(self.univ_alg_pids)):
            if self.univ_alg_pids[i] == pid:
                return True
        return False

    def _check_univ_single_refutation(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        pid: ProofId,
        clause_labels: List[Int32],
    ) raises -> Optional[Tuple[ProofId, List[Int32]]]:
        """Test a single non-ground pure-polynomial clause for universal RCF refutation.

        Tests subset-label `alg_clauses` FIRST when inside a split so lower-level contradictions
        carry ONLY `clause_labels` (zero tainting from deeper split levels).
        """
        if self.splits.depth() > 0:
            var sub_alg = List[List[Literal]]()
            var sub_pids = List[ProofId]()
            var all_included = True
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], clause_labels):
                    sub_alg.append(self.alg_clauses[k].copy())
                    sub_pids.append(self.alg_proof_ids[k])
                else:
                    all_included = False
            if not all_included:
                if self.rcf.check_univ_clause_false(arena, lits, sub_alg):
                    sub_pids.append(pid)
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, sub_pids^, "rcf_univ_contradiction")
                    return (ref_pid, clause_labels.copy())

        if self.rcf.check_univ_clause_false(arena, lits, self.alg_clauses):
            var used_pids = self.alg_proof_ids.copy()
            used_pids.append(pid)
            var used_lbls = merge_labels(clause_labels, self._union_alg_labels())
            var empty = List[Literal]()
            var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
            return (ref_pid, used_lbls^)
        return None

    def _check_univ_multi_refutation(
        mut self,
        mut arena: TermArena,
        clause_labels: List[Int32],
    ) raises -> Optional[Tuple[ProofId, List[Int32]]]:
        """Test `self.univ_alg_clauses` jointly for universal RCF refutation, subset-label first."""
        if len(self.univ_alg_clauses) < 2:
            return None
        if self.splits.depth() > 0:
            var sub_ucls = List[List[Literal]]()
            var sub_upids = List[ProofId]()
            var sub_alg = List[List[Literal]]()
            var sub_apids = List[ProofId]()
            var all_included = True
            for k in range(len(self.univ_alg_clauses)):
                if labels_subset(self.univ_alg_labels[k], clause_labels):
                    sub_ucls.append(self.univ_alg_clauses[k].copy())
                    sub_upids.append(self.univ_alg_pids[k])
                else:
                    all_included = False
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], clause_labels):
                    sub_alg.append(self.alg_clauses[k].copy())
                    sub_apids.append(self.alg_proof_ids[k])
                else:
                    all_included = False
            if not all_included and len(sub_ucls) >= 2:
                if self.rcf.check_univ_clauses_false(arena, sub_ucls, sub_alg):
                    var used_pids = sub_apids.copy()
                    for uk in range(len(sub_upids)):
                        used_pids.append(sub_upids[uk])
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
                    return (ref_pid, clause_labels.copy())

            var u_union = List[Int32]()
            for uk in range(len(self.univ_alg_labels)):
                u_union = merge_labels(u_union, self.univ_alg_labels[uk])
            var sub_alg_u = List[List[Literal]]()
            var sub_apids_u = List[ProofId]()
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], u_union):
                    sub_alg_u.append(self.alg_clauses[k].copy())
                    sub_apids_u.append(self.alg_proof_ids[k])
            if len(sub_alg_u) < len(self.alg_clauses):
                if self.rcf.check_univ_clauses_false(arena, self.univ_alg_clauses, sub_alg_u):
                    var used_pids = sub_apids_u.copy()
                    for uk in range(len(self.univ_alg_pids)):
                        used_pids.append(self.univ_alg_pids[uk])
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
                    return (ref_pid, u_union^)

        if self.rcf.check_univ_clauses_false(arena, self.univ_alg_clauses, self.alg_clauses):
            var used_pids = self.alg_proof_ids.copy()
            var used_lbls = self._union_alg_labels()
            for uk in range(len(self.univ_alg_pids)):
                used_pids.append(self.univ_alg_pids[uk])
                used_lbls = merge_labels(used_lbls, self.univ_alg_labels[uk])
            var empty = List[Literal]()
            var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
            return (ref_pid, used_lbls^)
        return None

    def _register_unit_rewrite_and_back_demod(
        mut self,
        mut arena: TermArena,
        lit: Literal,
        pid: ProofId,
        labels: List[Int32],
    ) raises -> Result[Optional[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """Add a level-0 unit equality to `RewriteSet`, inter-reduce existing rules (`Rewrite.sml`),
        re-admit any reduced equations (including non-orientable / `1 = 0` contradictions), and
        backward-demodulate newly rewritable clauses in `active` (`Active.sml:1123-1302`).

        Never early-returns on a split-level contradiction before saving/re-queuing all remaining
        reduced equations and extracted active clauses.
        """
        if len(labels) != 0:
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())
        var added = self.rewrites.add_unit_eq_checked(arena, lit, pid, labels)
        if added.is_err():
            return Err(added.get[1]().value.copy())
        if not added.get[0]().value:
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())

        var best_emp: Optional[Tuple[ProofId, List[Int32]]] = None

        # Re-admit all inter-reduced equations from `reduce_rules_with_labels` (already
        # arithmetically simplified before recording `rw_reduce`, including `[]` from `1 = 0`).
        var reduced_result = self.rewrites.reduce_rules_with_labels_checked(
            arena, self.proof, ground_only=self._arith_ground_only()
        )
        if reduced_result.is_err():
            return Err(reduced_result.get[1]().value.copy())
        ref reduced_eqs = reduced_result.get[0]().value
        for ri in range(len(reduced_eqs)):
            var r_pid = reduced_eqs[ri][0]
            var r_lbls = reduced_eqs[ri][1].copy()
            if self.splits.is_deleted(r_lbls):
                continue
            var r_lits = self.proof.steps[Int(r_pid)].conclusion.copy()
            if len(r_lits) == 0:
                if len(r_lbls) == 0:
                    return Ok(Optional[Tuple[ProofId, List[Int32]]]((r_pid, r_lbls^)))
                if not best_emp or empty_labels_better(r_lbls, best_emp.value()[1]):
                    best_emp = (r_pid, r_lbls.copy())
                continue
            var r_cid = self.next_clause_id
            self.next_clause_id += 1
            var rcl = Clause(r_cid, r_lits.copy(), r_lbls.copy(), True, 1.0, r_pid, "rw_reduce")
            var rkey = rcl.canonical_key()
            if rkey in self.seen_labels:
                ref prev_r = self.seen_labels[rkey]
                if not self.splits.is_deleted(prev_r) and labels_subset(prev_r, rcl.labels):
                    continue
            self.seen_labels[rkey] = rcl.labels.copy()
            if len(rcl.lits) == 1:
                self.units.add(arena, rcl.lits[0], r_pid, rcl.labels)
            if rcl.is_algebraic(arena):
                if rcl.symbol_count(arena) <= self.eff_max_alg_syms:
                    if not self._has_alg_pid(r_pid):
                        self.alg_clauses.append(rcl.lits.copy())
                        self.alg_proof_ids.append(r_pid)
                        self.alg_labels.append(rcl.labels.copy())
                        var r_ref = self._check_alg_refutation(arena, None, NO_PROOF, rcl.labels)
                        if case .Some(rr) = r_ref:
                            if len(rr[1]) == 0:
                                return Ok(Optional[Tuple[ProofId, List[Int32]]]((rr[0], rr[1].copy())))
                            if not labels_subset(rr[1], rcl.labels):
                                self.splits.save_deleted_clause(
                                    rr[1],
                                    RestoredClause(rcl.lits.copy(), rcl.labels.copy(), r_pid, 1.0, True, rcl.origin_name),
                                )
                            if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                                best_emp = (rr[0], rr[1].copy())
                else:
                    self.skipped_by_alg_or_weight = True
            self.waiting.push(arena, rcl^, bypass_max_weight=True)

        if self._back_demod_depth >= 16 or len(self.active) == 0:
            return Ok(best_emp^)
        self._back_demod_depth += 1

        var extracted = List[Clause]()
        var kept_active = List[Clause](capacity=len(self.active))
        for i in range(len(self.active)):
            ref act = self.active[i]
            var rewritable = self.rewrites.is_clause_rewritable_checked(
                arena, act.lits, act.labels, act.proof_id
            )
            if rewritable.is_err():
                return Err(rewritable.get[1]().value.copy())
            if (act.origin_name != "equals_split"
                    and not self.splits.is_deleted(act.labels)
                    and rewritable.get[0]().value):
                extracted.append(act.copy())
            else:
                kept_active.append(act.copy())

        if len(extracted) > 0:
            self.active = kept_active^
            var rebuilt = self._rebuild_active_indices(arena)
            if rebuilt.is_err():
                return Err(rebuilt.get[1]().value.copy())
            for ei in range(len(extracted)):
                var ecl = extracted[ei].copy()
                if self.splits.is_deleted(ecl.labels):
                    continue
                var old_pid = ecl.proof_id
                var demod = demodulate_clause_checked(arena, self.rewrites, self.proof, ecl.lits, ecl.labels, ecl.proof_id, ecl.proof_id, self._arith_ground_only())
                if demod.is_err():
                    return Err(demod.get[1]().value.copy())
                if not demod.get[0]().value:
                    continue
                var neq = apply_neq_convs_checked(arena, self.proof, ecl.lits, ecl.proof_id, self._arith_ground_only())
                if neq.is_err():
                    return Err(neq.get[1]().value.copy())
                if not neq.get[0]().value:
                    continue
                var expanded = expand_abbrevs_checked(arena, self.proof, ecl.lits, ecl.proof_id, self._arith_ground_only())
                if expanded.is_err():
                    return Err(expanded.get[1]().value.copy())
                if not expanded.get[0]().value:
                    continue
                if len(ecl.lits) == 0:
                    if len(ecl.labels) == 0:
                        self._back_demod_depth -= 1
                        return Ok(Optional[Tuple[ProofId, List[Int32]]]((ecl.proof_id, ecl.labels.copy())))
                    if not best_emp or empty_labels_better(ecl.labels, best_emp.value()[1]):
                        best_emp = (ecl.proof_id, ecl.labels.copy())
                    continue
                if ecl.proof_id == old_pid:
                    # No-op under `simplify_clause_arith` (e.g. `y*x -> x*y`): restore `ecl`
                    # directly to `active` intact rather than dropping it via `seen_labels`!
                    var act_idx = len(self.active)
                    self.active.append(ecl.copy())
                    var has_eq = self._index_clause(arena, act_idx, ecl)
                    if has_eq.is_err():
                        return Err(has_eq.get[1]().value.copy())
                    if has_eq.get[0]().value:
                        self.eq_active.append(act_idx)
                    continue
                var ekey = ecl.canonical_key()
                if ekey in self.seen_labels:
                    ref prev = self.seen_labels[ekey]
                    if not self.splits.is_deleted(prev) and labels_subset(prev, ecl.labels):
                        continue
                self.seen_labels[ekey] = ecl.labels.copy()
                if len(ecl.lits) == 1:
                    self.units.add(arena, ecl.lits[0], ecl.proof_id, ecl.labels)
                    if len(ecl.labels) == 0:
                        var added = self.rewrites.add_unit_eq_checked(arena, ecl.lits[0], ecl.proof_id, ecl.labels)
                        if added.is_err():
                            return Err(added.get[1]().value.copy())
                if ecl.is_algebraic(arena):
                    if ecl.symbol_count(arena) <= self.eff_max_alg_syms:
                        if not self._has_alg_pid(ecl.proof_id):
                            self.alg_clauses.append(ecl.lits.copy())
                            self.alg_proof_ids.append(ecl.proof_id)
                            self.alg_labels.append(ecl.labels.copy())
                            var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, ecl.labels)
                            if case .Some(rr) = ref_res:
                                if len(rr[1]) == 0:
                                    self._back_demod_depth -= 1
                                    return Ok(Optional[Tuple[ProofId, List[Int32]]]((rr[0], rr[1].copy())))
                                if not labels_subset(rr[1], ecl.labels):
                                    self.splits.save_deleted_clause(
                                        rr[1],
                                        RestoredClause(ecl.lits.copy(), ecl.labels.copy(), ecl.proof_id, ecl.distance, ecl.is_sos, ecl.origin_name),
                                    )
                                if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                                    best_emp = (rr[0], rr[1].copy())
                    else:
                        self.skipped_by_alg_or_weight = True
                self.waiting.push(arena, ecl^, bypass_max_weight=True)

        self._back_demod_depth -= 1
        return Ok(best_emp^)

    def _admit_single_clause(
        mut self,
        mut arena: TermArena,
        var raw_lits: List[Literal],
        var labels: List[Int32],
        is_sos: Bool,
        distance: Float64,
        rule: UInt8,
        var parents: List[ProofId],
        note: String = "",
        push_front: Bool = False,
        skip_rewrite_pid: ProofId = NO_PROOF,
    ) raises -> Result[_Admission, KBOFailure]:
        """Simplify, demodulate, neq-rewrite, unit-reduce, RCF-delete, subsume, deduplicate,
        and enqueue ONE clause (non-recursive).

        Returns `(Some(empty_res), None)` if the empty clause is derived,
        `(None, Some((lits, labels, pid)))` if admitted into `waiting`, or `(None, None)` if dropped.
        """
        if self.splits.is_deleted(labels):
            return Ok(_no_admission())
        if rule != INF_AXIOM and rule != INF_ASSUME and self._timed_out():
            return Ok(_no_admission())
        self.clauses_generated += 1
        var lits: List[Literal]
        if rule == INF_AXIOM:
            var cleaned = simplify_clause_eq_rules(arena, raw_lits^)
            if cleaned[1]:
                return Ok(_no_admission())
            lits = cleaned[0].copy()
        else:
            var simp_opt = simplify_clause_arith_checked(arena, raw_lits, ground_only=self._arith_ground_only())
            if simp_opt.is_err():
                return Err(simp_opt.get[1]().value.copy())
            if case .Some(simplified) = simp_opt.get[0]().value:
                lits = simplified.copy()
            else:
                return Ok(_no_admission())
        var pid = self.proof.record(rule, lits, parents^, note)

        if len(lits) == 0:
            return Ok(_empty_admission(pid, labels^))

        # Eager ordered/unordered unit rewriting (`Rewrite.sml`), subset-label hygienic!
        if len(self.rewrites.rules) > 0:
            var rw_skip = skip_rewrite_pid if skip_rewrite_pid != NO_PROOF else pid
            var demod = demodulate_clause_checked(arena, self.rewrites, self.proof, lits, labels, pid, rw_skip, self._arith_ground_only(), poly_def_only=(rule == INF_AXIOM))
            if demod.is_err():
                return Err(demod.get[1]().value.copy())
            if not demod.get[0]().value:
                return Ok(_no_admission())
            if len(lits) == 0:
                return Ok(_empty_admission(pid, labels^))

        # In-clause `mkNeqConvs` (`Rewrite.sml:272-397`) and `expandAbbrevs` (`Rule.sml:531-554`).
        if rule != INF_AXIOM and len(lits) >= 2:
            var neq = apply_neq_convs_checked(arena, self.proof, lits, pid, self._arith_ground_only())
            if neq.is_err():
                return Err(neq.get[1]().value.copy())
            if not neq.get[0]().value:
                return Ok(_no_admission())
            if len(lits) == 0:
                return Ok(_empty_admission(pid, labels^))
        if rule != INF_AXIOM and len(lits) >= 1:
            var expanded = expand_abbrevs_checked(arena, self.proof, lits, pid, self._arith_ground_only())
            if expanded.is_err():
                return Err(expanded.get[1]().value.copy())
            if not expanded.get[0]().value:
                return Ok(_no_admission())
            if len(lits) == 0:
                return Ok(_empty_admission(pid, labels^))

        # Ground & non-ground unit subsumption and unit literal deletion (`Units.sml`).
        # Phase 1: subset-label units (zero tainting!).
        if rule != INF_AXIOM and len(self.units.entries) > 0:
            var unit_result = reduce_clause_with_units(
                arena, self.units, self.splits, self.proof,
                lits, labels, pid, distance, is_sos, note,
            )
            if unit_result == UNIT_REDUCE_DROP:
                return Ok(_no_admission())
            if unit_result == UNIT_REDUCE_EMPTY:
                return Ok(_empty_admission(pid, labels^))

        # Preserve guarded zero-factor branches so later splitting can use their denominator guards.
        # Algebraic literal deletion: Phase A uses ONLY subset-label `alg_clauses` (zero tainting!).
        var spec_unk_lit: Optional[Literal] = None
        if rule != INF_AXIOM and note != "product_split_zero" and len(self.alg_clauses) > 0:
            var sub_alg = List[List[Literal]]()
            var sub_pids = List[ProofId]()
            var has_deeper_alg = False
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], labels):
                    sub_alg.append(self.alg_clauses[k].copy())
                    sub_pids.append(self.alg_proof_ids[k])
                else:
                    has_deeper_alg = True

            if len(sub_alg) > 0:
                var del_a = self.rcf.algebraic_literal_deletion_ex(
                    arena, lits, sub_alg, quick=self.config.quick_alg_simp, ground_only=self.ground_only
                )
                lits = sort_and_dedup_lits(del_a[0].copy())[0].copy()
                if del_a[2]:
                    spec_unk_lit = del_a[2]
                if del_a[1]:
                    var dp = sub_pids.copy()
                    dp.append(pid)
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return Ok(_empty_admission(pid, labels^))

            # Phase B: if inside a SplitStack branch, also simplify with deeper `alg_clauses`,
            # saving the un-tainted lower-level clause so backtracking restores it!
            if has_deeper_alg and self.splits.depth() > 0 and not self._timed_out():
                var pre_lits = lits.copy()
                var pre_lbls = labels.copy()
                var pre_pid = pid
                var del_b = self.rcf.algebraic_literal_deletion_ex(
                    arena, lits, self.alg_clauses, quick=self.config.quick_alg_simp, ground_only=self.ground_only
                )
                if del_b[2] and not spec_unk_lit:
                    spec_unk_lit = del_b[2]
                if del_b[1]:
                    var alg_lbl = self._union_alg_labels()
                    var new_lbls = merge_labels(labels, alg_lbl)
                    self.splits.save_deleted_clause(
                        new_lbls,
                        RestoredClause(pre_lits^, pre_lbls^, pre_pid, distance, is_sos, note),
                    )
                    lits = sort_and_dedup_lits(del_b[0].copy())[0].copy()
                    labels = new_lbls^
                    var dp = self.alg_proof_ids.copy()
                    dp.append(pid)
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return Ok(_empty_admission(pid, labels^))

        var cid = self.next_clause_id
        self.next_clause_id += 1
        var cl = Clause(cid, lits^, labels^, is_sos, distance, pid, note)
        var key = cl.canonical_key()
        if key in self.seen_labels:
            ref prev_lbls = self.seen_labels[key]
            if not self.splits.is_deleted(prev_lbls) and labels_subset(prev_lbls, cl.labels):
                return Ok(_no_admission())

        # Complete forward syntactic subsumption against ALL active clauses (`Active.sml`),
        # with cross-level subsumption restoration (`SplitStack.sml:647-698`)!
        if is_forward_subsumed(arena, self.active, cl, self.splits):
            return Ok(_no_admission())

        # Respect `Waiting.maxweight` BEFORE marking seen or polluting `alg_clauses`!
        var bypass_mw = push_front or (rule == INF_AXIOM) or (rule == INF_ASSUME)
        if not bypass_mw and self.waiting.max_weight > 0.0 and clause_priority_weight(arena, cl) > self.waiting.max_weight:
            self.skipped_by_alg_or_weight = True
            return Ok(_no_admission())

        self.seen_labels[key] = cl.labels.copy()
        if case .Some(ul) = spec_unk_lit:
            if len(cl.lits) >= 2 and cl.is_ground(arena):
                self.speculative_split_lits[pid] = ul

        # Record unit clauses into `UnitStore` (ground & non-ground, with equality symmetry)
        # and level-0 unit equalities into `RewriteSet` (+ inter-reduction & backward demodulation!).
        var pending_bd_emp: Optional[Tuple[ProofId, List[Int32]]] = None
        if len(cl.lits) == 1:
            self.units.add(arena, cl.lits[0], pid, cl.labels)
            if len(cl.labels) == 0:
                var bd_emp = self._register_unit_rewrite_and_back_demod(arena, cl.lits[0], pid, cl.labels)
                if bd_emp.is_err():
                    return Err(bd_emp.get[1]().value.copy())
                if case .Some(ep) = bd_emp.get[0]().value:
                    if len(ep[1]) == 0:
                        return Ok(_empty_admission(ep[0], ep[1].copy()))
                    # Split-level back-demod contradiction: still admit the triggering level-0
                    # equality below so it survives backtracking!
                    pending_bd_emp = (ep[0], ep[1].copy())

        # Record small ground algebraic clauses in `alg_clauses` and test immediate RCF refutation!
        if cl.is_algebraic(arena):
            if cl.symbol_count(arena) <= self.eff_max_alg_syms:
                self.alg_clauses.append(cl.lits.copy())
                self.alg_proof_ids.append(pid)
                self.alg_labels.append(cl.labels.copy())
                var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, cl.labels)
                if case .Some(rr) = ref_res:
                    var ref_pid = rr[0]
                    var used_lbls = rr[1].copy()
                    if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                        ref_pid = pending_bd_emp.value()[0]
                        used_lbls = pending_bd_emp.value()[1].copy()
                    if not labels_subset(used_lbls, cl.labels):
                        self.splits.save_deleted_clause(
                            used_lbls,
                            RestoredClause(cl.lits.copy(), cl.labels.copy(), pid, distance, is_sos, cl.origin_name),
                        )
                    return Ok(_empty_admission(ref_pid, used_lbls^))
            else:
                self.skipped_by_alg_or_weight = True
        elif not self.ground_only and rule != INF_AXIOM and (not self.config.use_sos or cl.is_sos) and not cl.is_ground(arena):
            # Existential conjecture (`? [X] : F` or `! [Y] : ? [X] : F`, matching `Resolution.sml:135`
            # `Poly.ground_only := List.all (all_clause_lits Literal.isGround) conj_cls`):
            # single + multi-clause quantified `NRA` (subset-label first for zero tainting)!
            if self.rcf.is_univ_poly_clause(arena, cl.lits):
                var uref = self._check_univ_single_refutation(arena, cl.lits, pid, cl.labels)
                if case .Some(rr) = uref:
                    var ref_pid = rr[0]
                    var used_lbls = rr[1].copy()
                    if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                        ref_pid = pending_bd_emp.value()[0]
                        used_lbls = pending_bd_emp.value()[1].copy()
                    if not labels_subset(used_lbls, cl.labels):
                        self.splits.save_deleted_clause(
                            used_lbls,
                            RestoredClause(cl.lits.copy(), cl.labels.copy(), pid, distance, is_sos, cl.origin_name),
                        )
                    return Ok(_empty_admission(ref_pid, used_lbls^))
                if (len(self.univ_alg_clauses) < 32
                        and cl.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_univ_alg_pid(pid)):
                    self.univ_alg_clauses.append(cl.lits.copy())
                    self.univ_alg_pids.append(pid)
                    self.univ_alg_labels.append(cl.labels.copy())
                    var mref = self._check_univ_multi_refutation(arena, cl.labels)
                    if case .Some(rr) = mref:
                        var ref_pid = rr[0]
                        var used_lbls = rr[1].copy()
                        if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                            ref_pid = pending_bd_emp.value()[0]
                            used_lbls = pending_bd_emp.value()[1].copy()
                        if not labels_subset(used_lbls, cl.labels):
                            self.splits.save_deleted_clause(
                                used_lbls,
                                RestoredClause(cl.lits.copy(), cl.labels.copy(), pid, distance, is_sos, cl.origin_name),
                            )
                        return Ok(_empty_admission(ref_pid, used_lbls^))
                elif cl.symbol_count(arena) > self.eff_max_alg_syms:
                    self.skipped_by_alg_or_weight = True

        var f_lits = cl.lits.copy()
        var f_lbls = cl.labels.copy()
        if push_front:
            self.waiting.push_front(cl^)
        else:
            self.waiting.push(arena, cl^, bypass_max_weight=(rule == INF_AXIOM or rule == INF_ASSUME))

        if pending_bd_emp:
            return Ok((pending_bd_emp^, _AdmittedClause()))
        return Ok(_clause_admission(f_lits^, f_lbls^, pid))

    def _eager_factor_clause(
        mut self,
        mut arena: TermArena,
        var init_lits: List[Literal],
        var init_labels: List[Int32],
        is_sos: Bool,
        distance: Float64,
        init_pid: ProofId,
    ) raises -> Result[Optional[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """Iteratively factor a clause on `largestLiterals` (`Active.sml:1352-1399`, `Clause.sml:339-346`)."""
        if len(init_lits) < 2 or self._timed_out():
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())
        var work: List[Tuple[List[Literal], List[Int32], ProofId]] = [(init_lits^, init_labels^, init_pid)]
        var generated = 0
        var max_factors = 64
        var local_seen = Dict[String, Bool]()

        while len(work) > 0 and generated < max_factors:
            if self.clauses_generated >= self.config.max_clauses or self._timed_out():
                break
            var cur = work.pop()
            var cl_lits = cur[0].copy()
            var cl_lbls = cur[1].copy()
            var cl_pid = cur[2]
            if len(cl_lits) < 2 or self.splits.is_deleted(cl_lbls):
                continue
            var cursor_result = FactorCursor.create(arena, cl_lits, self.ground_only)
            if cursor_result.is_err():
                return Err(cursor_result.get[1]().value.copy())
            var cursor = cursor_result.get[0]().value.copy()
            while generated < max_factors:
                var candidate = cursor.next_checked(
                    arena, cl_lits, self.ground_only, self._arith_ground_only(), local_seen, generated,
                )
                if candidate.is_err():
                    return Err(candidate.get[1]().value.copy())
                if case .Some(out) = candidate.get[0]().value:
                    var fparents: List[ProofId] = [cl_pid]
                    var fres = self._admit_single_clause(
                        arena, out.copy(), cl_lbls.copy(), is_sos, distance, INF_SUBST, fparents^, "factor"
                    )
                    if fres.is_err():
                        return Err(fres.get[1]().value.copy())
                    ref admission = fres.get[0]().value
                    if admission[0]:
                        return Ok(admission[0].copy())
                    if case .Some(admitted) = admission[1]:
                        if len(admitted[0]) >= 2:
                            work.append((admitted[0].copy(), admitted[1].copy(), admitted[2]))
                else:
                    break
        return Ok(Optional[Tuple[ProofId, List[Int32]]]())

    def _admit_clause(
        mut self,
        mut arena: TermArena,
        var raw_lits: List[Literal],
        var labels: List[Int32],
        is_sos: Bool,
        distance: Float64,
        rule: UInt8,
        var parents: List[ProofId],
        note: String = "",
        push_front: Bool = False,
        skip_rewrite_pid: ProofId = NO_PROOF,
        do_eager_factor: Bool = True,
    ) raises -> Result[Optional[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """Admit a derived clause and eagerly factor it recursively on `largestLiterals`
        (`Active.sml:1352-1399`, `Clause.sml:339-346`, strictly iterative — zero recursion).
        """
        var res = self._admit_single_clause(
            arena, raw_lits^, labels^, is_sos, distance, rule, parents^, note, push_front, skip_rewrite_pid
        )
        if res.is_err():
            return Err(res.get[1]().value.copy())
        ref admission = res.get[0]().value
        if admission[0]:
            return Ok(admission[0].copy())
        if not do_eager_factor or rule == INF_AXIOM:
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())
        if case .Some(base) = admission[1]:
            return self._eager_factor_clause(arena, base[0].copy(), base[1].copy(), is_sos, distance, base[2])
        return Ok(Optional[Tuple[ProofId, List[Int32]]]())

    def _admit_negated_left_split(
        mut self,
        mut arena: TermArena,
        neg_left: Literal,
        var labels: List[Int32],
        var parents: List[ProofId],
    ) raises -> Result[Optional[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """MetiTarski `SplitStack.sml:1011` (`enterRight`):
        register the learned negation `~left_lit` in `units`, `rewrites` (if level-0 unit eq),
        and `alg_clauses` (if algebraic), AND enqueue non-algebraic negations into `waiting`
        (`val waiting = Waiting.add waiting ((~1.0), negated)`) so right branches can resolve them.
        """
        if self.splits.is_deleted(labels):
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())
        var raw_lits: List[Literal] = [neg_left]
        var simp_opt = simplify_clause_arith_checked(arena, raw_lits, ground_only=self._arith_ground_only())
        if simp_opt.is_err():
            return Err(simp_opt.get[1]().value.copy())
        var lits: List[Literal]
        if case .Some(simplified) = simp_opt.get[0]().value:
            lits = simplified.copy()
        else:
            return Ok(Optional[Tuple[ProofId, List[Int32]]]())
        var pid = self.proof.record(INF_CASE_SPLIT, lits, parents^, "split_learn")
        if len(lits) == 0:
            return Ok(Optional[Tuple[ProofId, List[Int32]]]((pid, labels^)))

        if len(self.rewrites.rules) > 0:
            var demod = demodulate_clause_checked(arena, self.rewrites, self.proof, lits, labels, pid, pid, self._arith_ground_only())
            if demod.is_err():
                return Err(demod.get[1]().value.copy())
            if not demod.get[0]().value:
                return Ok(Optional[Tuple[ProofId, List[Int32]]]())
            if len(lits) == 0:
                return Ok(Optional[Tuple[ProofId, List[Int32]]]((pid, labels^)))

        if len(self.units.entries) > 0:
            var ui = 0
            while ui < len(lits):
                var chk = self.units.check_literal(arena, lits[ui], labels)
                if chk[0] == 1:
                    return Ok(Optional[Tuple[ProofId, List[Int32]]]())
                if chk[0] == 2:
                    _ = lits.pop(ui)
                    var rp: List[ProofId] = [pid, chk[1]]
                    pid = self.proof.record(INF_RESOLVE, lits, rp^, "unit_del")
                    if len(lits) == 0:
                        return Ok(Optional[Tuple[ProofId, List[Int32]]]((pid, labels^)))
                else:
                    ui += 1

        var pending_bd_emp: Optional[Tuple[ProofId, List[Int32]]] = None
        if len(lits) == 1:
            self.units.add(arena, lits[0], pid, labels)
            if len(labels) == 0:
                var bd_emp = self._register_unit_rewrite_and_back_demod(arena, lits[0], pid, labels)
                if bd_emp.is_err():
                    return Err(bd_emp.get[1]().value.copy())
                if case .Some(ep) = bd_emp.get[0]().value:
                    if len(ep[1]) == 0:
                        return Ok(Optional[Tuple[ProofId, List[Int32]]]((ep[0], ep[1].copy())))
                    pending_bd_emp = (ep[0], ep[1].copy())

        var tmp = Clause(0, lits.copy(), labels.copy(), True, 0.0, pid, "split_learn")
        if tmp.is_algebraic(arena):
            if tmp.symbol_count(arena) <= self.eff_max_alg_syms:
                self.alg_clauses.append(lits.copy())
                self.alg_proof_ids.append(pid)
                self.alg_labels.append(labels.copy())
                var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, labels)
                if case .Some(rr) = ref_res:
                    if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], rr[1]):
                        return Ok(pending_bd_emp^)
                    return Ok(Optional[Tuple[ProofId, List[Int32]]]((rr[0], rr[1].copy())))
            else:
                self.skipped_by_alg_or_weight = True
                var ref_res = self._check_alg_refutation(arena, lits.copy(), pid, labels)
                if case .Some(rr) = ref_res:
                    if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], rr[1]):
                        return Ok(pending_bd_emp^)
                    return Ok(Optional[Tuple[ProofId, List[Int32]]]((rr[0], rr[1].copy())))
        else:
            # Faithful to `SplitStack.sml:1011`: enqueue non-algebraic `~left_lit` into `waiting`
            # with initial distance so right branches can resolve against special-function bounds.
            var cid = self.next_clause_id
            self.next_clause_id += 1
            var cl = Clause(cid, lits^, labels^, True, 1.0, pid, "split_learn")
            var ckey = cl.canonical_key()
            if ckey not in self.seen_labels or not labels_subset(self.seen_labels[ckey], cl.labels):
                self.seen_labels[ckey] = cl.labels.copy()
                self.waiting.push(arena, cl^, bypass_max_weight=True)
        return Ok(pending_bd_emp^)

    def _has_alg_pid(self, pid: ProofId) -> Bool:
        for i in range(len(self.alg_proof_ids)):
            if self.alg_proof_ids[i] == pid:
                return True
        return False

    def _restore_clauses_list(
        mut self,
        mut arena: TermArena,
        restored_list: List[RestoredClause],
    ) raises -> Result[Optional[Tuple[ProofId, List[Int32]]], KBOFailure]:
        """Re-enqueue restored clauses into `waiting` and re-register their units/rewrites/alg_clauses."""
        var restored_alg = False
        var restored_univ = False
        var best_emp: Optional[Tuple[ProofId, List[Int32]]] = None
        for ri in range(len(restored_list)):
            ref rp = restored_list[ri]
            if not self.splits.is_deleted(rp.labels):
                var rcid = self.next_clause_id
                self.next_clause_id += 1
                var r_origin = rp.origin_name if rp.origin_name != "" else "restored"
                var rcl = Clause(rcid, rp.lits.copy(), rp.labels.copy(), rp.is_sos, rp.distance, rp.proof_id, r_origin)
                if len(rcl.lits) == 1:
                    self.units.add(arena, rcl.lits[0], rcl.proof_id, rcl.labels)
                    if len(rcl.labels) == 0:
                        var added = self.rewrites.add_unit_eq_checked(arena, rcl.lits[0], rcl.proof_id, rcl.labels)
                        if added.is_err():
                            return Err(added.get[1]().value.copy())
                if (rcl.is_algebraic(arena) and rcl.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_alg_pid(rcl.proof_id)):
                    self.alg_clauses.append(rcl.lits.copy())
                    self.alg_proof_ids.append(rcl.proof_id)
                    self.alg_labels.append(rcl.labels.copy())
                    restored_alg = True
                elif (not self.ground_only and (not self.config.use_sos or rcl.is_sos)
                        and not rcl.is_ground(arena) and self.rcf.is_univ_poly_clause(arena, rcl.lits)):
                    if (len(self.univ_alg_clauses) < 32
                            and rcl.symbol_count(arena) <= self.eff_max_alg_syms
                            and not self._has_univ_alg_pid(rcl.proof_id)):
                        self.univ_alg_clauses.append(rcl.lits.copy())
                        self.univ_alg_pids.append(rcl.proof_id)
                        self.univ_alg_labels.append(rcl.labels.copy())
                        restored_univ = True
                    var uref = self._check_univ_single_refutation(arena, rcl.lits, rcl.proof_id, rcl.labels)
                    if case .Some(rr) = uref:
                        if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                            best_emp = (rr[0], rr[1].copy())
                self.waiting.push(arena, rcl^, bypass_max_weight=True)
        if restored_alg:
            var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, List[Int32]())
            if case .Some(rr) = ref_res:
                if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                    best_emp = (rr[0], rr[1].copy())
        if (restored_univ or restored_alg) and not self.ground_only and len(self.univ_alg_clauses) > 0:
            if restored_alg:
                for uk in range(len(self.univ_alg_clauses)):
                    var ulits = self.univ_alg_clauses[uk].copy()
                    var upid = self.univ_alg_pids[uk]
                    var ulbls = self.univ_alg_labels[uk].copy()
                    var uref = self._check_univ_single_refutation(arena, ulits, upid, ulbls)
                    if case .Some(rr) = uref:
                        if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                            best_emp = (rr[0], rr[1].copy())
            var mref = self._check_univ_multi_refutation(arena, List[Int32]())
            if case .Some(rr) = mref:
                if not best_emp or empty_labels_better(rr[1], best_emp.value()[1]):
                    best_emp = (rr[0], rr[1].copy())
        return Ok(best_emp^)

    def _resolve_contradiction_loop(
        mut self,
        mut arena: TermArena,
        empty_pid: ProofId,
        var empty_labels: List[Int32],
    ) raises -> Result[Optional[ProofId], KBOFailure]:
        """Iteratively unwind `SplitStack` on contradiction; returns `Some(root_pid)` iff globally proved."""
        var pending: Optional[Tuple[ProofId, List[Int32]]] = (empty_pid, empty_labels^)
        while pending:
            var cur = pending.take()
            var cur_pid = cur[0]
            var cur_lbls = cur[1].copy()
            var bt = self.splits.handle_empty_clause(cur_lbls, cur_pid, self.proof)
            var merged_pid = bt.merged_empty_pid if bt.merged_empty_pid != NO_PROOF else cur_pid
            if bt.globally_proved:
                return Ok(Optional[ProofId](merged_pid))
            var purged = self._purge_deleted_clauses(arena)
            if purged.is_err():
                return Err(purged.get[1]().value.copy())
            var r_emp = self._restore_clauses_list(arena, bt.restored_parents)
            if r_emp.is_err():
                return Err(r_emp.get[1]().value.copy())
            if r_emp.get[0]().value:
                pending = r_emp.get[0]().value.copy()
                continue
            var parents: List[ProofId] = [bt.parent_proof_id, merged_pid]
            if case .Some(neg_left) = bt.learned_neg_left:
                var e1 = self._admit_negated_left_split(
                    arena, neg_left, bt.learn_labels.copy(), parents.copy()
                )
                if e1.is_err():
                    return Err(e1.get[1]().value.copy())
                if e1.get[0]().value:
                    pending = e1.get[0]().value.copy()
                    continue
            var e2 = self._admit_clause(
                arena, bt.new_right_lits.copy(), bt.new_labels.copy(), bt.is_sos,
                bt.distance, INF_CASE_SPLIT, parents^, "split_right", push_front=True,
            )
            if e2.is_err():
                return Err(e2.get[1]().value.copy())
            if e2.get[0]().value:
                pending = e2.get[0]().value.copy()
                continue
        return Ok(Optional[ProofId]())

    def _has_non_abs_special(self, arena: TermArena, root: TermId) -> Bool:
        """Iterative check for MetiTarski `Active.sml:323-326` + `Poly.sml:185` `hasSpecialFunction`:
        True iff `root` contains a special function other than `abs`.
        """
        if not arena.has_special(root):
            return False
        var seen = Dict[TermId, Bool]()
        var stack: List[TermId] = [root]
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            ref nd = arena.nodes[Int(cur)]
            if nd.kind == KIND_APP:
                var ar = Int(nd.arity)
                if ar > 0 and is_special_sym(nd.sym, ar) and nd.sym != SYM_ABS:
                    return True
                var st = Int(nd.data)
                for i in range(ar):
                    stack.append(arena.arg_pool[st + i])
        return False

    def _is_special_split_lit(self, arena: TermArena, lit: Literal) -> Bool:
        """MetiTarski 2.4 `Active.sml:330` `isSpecialLit`: `<=` literal containing a non-`abs` special function."""
        if not arena.is_app(lit.atom):
            return False
        var sym = arena.nodes[Int(lit.atom)].sym
        return sym == SYM_LE and self._has_non_abs_special(arena, lit.atom)

    def _count_non_alg_lits(self, arena: TermArena, lits: List[Literal]) -> Int:
        var c = 0
        for i in range(len(lits)):
            if self._is_special_split_lit(arena, lits[i]):
                c += 1
        return c

    def _pick_split_literal(self, arena: TermArena, lits: List[Literal]) -> Result[Int, KBOFailure]:
        """MetiTarski `Active.sml:356` split selection: pick the KBO-smallest special-function `<=` literal."""
        var best = -1
        for i in range(len(lits)):
            if not self._is_special_split_lit(arena, lits[i]):
                continue
            if best < 0:
                best = i
            else:
                var comparison = kbo_compare_checked(arena, lits[best].atom, lits[i].atom)
                if comparison.is_err():
                    return Err(comparison.get[1]().value.copy())
                var cmp = comparison.get[0]().value
                if cmp == KBO_GREATER:
                    best = i
                elif cmp != KBO_LESS and Int(arena.nodes[Int(lits[i].atom)].size) < Int(arena.nodes[Int(lits[best].atom)].size):
                    best = i
        return Ok(best if best >= 0 else 0)

    def _optimize_proof_cone(mut self, mut arena: TermArena, root_pid: ProofId) raises:
        """Post-hoc proof-cone unsat-core minimization (`SplitStack.sml:518` `--optProof`).

        Runs ONLY after a proof is found when `config.optimize_proof` is True (never inline during search!).
        """
        if not self.config.optimize_proof or root_pid == NO_PROOF or self._timed_out():
            return
        var cone = self.proof.extract_cone(root_pid)
        for ci in range(len(cone)):
            if self._timed_out():
                break
            ref st = cone[ci]
            if st.rule == INF_DECISION and st.note == "rcf_contradiction" and len(st.parents) > 1:
                var premises = List[List[Literal]](capacity=len(st.parents))
                for pi in range(len(st.parents)):
                    premises.append(self.proof.steps[Int(st.parents[pi])].conclusion.copy())
                var core_idx = self.rcf.minimize_unsat_premises(arena, premises)
                if len(core_idx) > 0 and len(core_idx) < len(st.parents):
                    var new_parents = List[ProofId](capacity=len(core_idx))
                    for k in range(len(core_idx)):
                        new_parents.append(st.parents[core_idx[k]])
                    self.proof.steps[Int(st.id)].parents = new_parents^
            elif (st.rule == INF_DECISION and st.note == "alg_lit_del"
                    and len(st.conclusion) == 0 and len(st.parents) > 2):
                var base_idx = len(st.parents) - 1
                var base_pid = st.parents[base_idx]
                var base_lits = self.proof.steps[Int(base_pid)].conclusion.copy()
                if len(base_lits) == 1:
                    var premises = List[List[Literal]](capacity=len(st.parents))
                    for pi in range(len(st.parents)):
                        premises.append(self.proof.steps[Int(st.parents[pi])].conclusion.copy())
                    var core_idx = self.rcf.minimize_unsat_premises(arena, premises)
                    if len(core_idx) > 0 and len(core_idx) < len(st.parents):
                        var new_parents = List[ProofId](capacity=len(core_idx) + 1)
                        for k in range(len(core_idx)):
                            if core_idx[k] != base_idx:
                                new_parents.append(st.parents[core_idx[k]])
                        # Keep `base_pid` as the final parent required by `alg_lit_del`.
                        new_parents.append(base_pid)
                        self.proof.steps[Int(st.id)].parents = new_parents^

    def _make_result(self, var outcome: Choice[ProveOutcome]) -> ProveResult:
        return ProveResult(
            outcome^,
            self.given_steps,
            self.clauses_generated,
            self.splits.total_splits,
            self.splits.total_backtracks,
            self.rcf.stats,
        )

    def _finish_proved(mut self, mut arena: TermArena, root_pid: ProofId) raises -> ProveResult:
        self._optimize_proof_cone(arena, root_pid)
        var outcome: Choice[ProveOutcome] = ProofSucceeded(root_pid, self.proof.copy())
        return self._make_result(outcome^)

    def _strip_label(self, labels: List[Int32], skip: Int32) -> List[Int32]:
        var out = List[Int32](capacity=len(labels))
        for i in range(len(labels)):
            if labels[i] != skip:
                out.append(labels[i])
        return out^

    def _prepare_split_left_direct(
        mut self,
        mut arena: TermArena,
        left_lit: Literal,
        var left_labels: List[Int32],
        is_sos: Bool,
        distance: Float64,
        parent_proof_id: ProofId,
        new_lvl: Int32 = 0,
    ) raises -> Result[_SplitLeft, KBOFailure]:
        """Prepare `clLeft` directly for immediate `active` processing in the same given-clause step
        (`Resolution.sml:393-431`).

        Returns `(status, opt_clause, opt_empty, blocking_labels)`:
          - `status == 0`: empty clause derived (`opt_empty` is Some)
          - `status == 1`: tautology or subsumed; `blocking_labels` carries any outer split
            labels (excluding `new_lvl`) responsible for subsuming/tainting `clLeft` so the caller
            can save the original parent clause `G` before popping the orphan split frame
          - `status == 2`: ready to process straight into `active` (`opt_clause` is Some)
        """
        self.clauses_generated += 1
        var raw_lits: List[Literal] = [left_lit]
        var simp_opt = simplify_clause_arith_checked(arena, raw_lits, ground_only=self._arith_ground_only())
        if simp_opt.is_err():
            return Err(simp_opt.get[1]().value.copy())
        var lits: List[Literal]
        if case .Some(simplified) = simp_opt.get[0]().value:
            lits = simplified.copy()
        else:
            return Ok(_split_drop(List[Int32]()))
        var parents: List[ProofId] = [parent_proof_id]
        var pid = self.proof.record(INF_CASE_SPLIT, lits, parents^, "split_left")
        if len(lits) == 0:
            return Ok(_split_empty(pid, left_labels^))

        if len(self.rewrites.rules) > 0:
            var demod = demodulate_clause_checked(arena, self.rewrites, self.proof, lits, left_labels, pid, pid, self._arith_ground_only())
            if demod.is_err():
                return Err(demod.get[1]().value.copy())
            if not demod.get[0]().value:
                return Ok(_split_drop(self._strip_label(left_labels, new_lvl)))
            if len(lits) == 0:
                return Ok(_split_empty(pid, left_labels^))

        if len(self.units.entries) > 0:
            var ui = 0
            while ui < len(lits):
                var chk = self.units.check_literal(arena, lits[ui], left_labels)
                if chk[0] == 1:
                    return Ok(_split_drop(self._strip_label(left_labels, new_lvl)))
                if chk[0] == 2:
                    _ = lits.pop(ui)
                    var rp: List[ProofId] = [pid, chk[1]]
                    pid = self.proof.record(INF_RESOLVE, lits, rp^, "unit_del")
                    if len(lits) == 0:
                        return Ok(_split_empty(pid, left_labels^))
                else:
                    ui += 1
            if self.splits.depth() > 0:
                var cui = 0
                while cui < len(lits):
                    var cchk = self.units.check_literal_cross_level(arena, lits[cui], left_labels, self.splits)
                    if cchk[0] == 1:
                        var block_lbls = self._strip_label(merge_labels(left_labels, cchk[2]), new_lvl)
                        return Ok(_split_drop(block_lbls^))
                    if cchk[0] == 2:
                        var new_lbls = merge_labels(left_labels, cchk[2])
                        self.splits.save_deleted_clause(
                            new_lbls,
                            RestoredClause(lits.copy(), left_labels.copy(), pid, distance, is_sos, "split_left"),
                        )
                        _ = lits.pop(cui)
                        left_labels = new_lbls^
                        var rp: List[ProofId] = [pid, cchk[1]]
                        pid = self.proof.record(INF_RESOLVE, lits, rp^, "unit_del")
                        if len(lits) == 0:
                            return Ok(_split_empty(pid, left_labels^))
                    else:
                        cui += 1

        if len(self.alg_clauses) > 0:
            # Phase A: subset-label `alg_clauses` first (zero tainting -> preserves `branchCondense`!).
            var sub_alg = List[List[Literal]]()
            var sub_pids = List[ProofId]()
            var has_deeper_alg = False
            for k in range(len(self.alg_clauses)):
                if labels_subset(self.alg_labels[k], left_labels):
                    sub_alg.append(self.alg_clauses[k].copy())
                    sub_pids.append(self.alg_proof_ids[k])
                else:
                    has_deeper_alg = True

            if len(sub_alg) > 0:
                var del_a = self.rcf.algebraic_literal_deletion(
                    arena, lits, sub_alg, quick=self.config.quick_alg_simp, ground_only=self.ground_only
                )
                lits = sort_and_dedup_lits(del_a[0].copy())[0].copy()
                if del_a[1]:
                    var dp = sub_pids.copy()
                    dp.append(pid)
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return Ok(_split_empty(pid, left_labels^))

            # Phase B: deeper `alg_clauses` (merges labels and saves un-tainted clause for backtrack!).
            if has_deeper_alg and len(lits) > 0 and not self._timed_out():
                var pre_lits = lits.copy()
                var pre_lbls = left_labels.copy()
                var pre_pid = pid
                var del_b = self.rcf.algebraic_literal_deletion(
                    arena, lits, self.alg_clauses, quick=self.config.quick_alg_simp, ground_only=self.ground_only
                )
                lits = sort_and_dedup_lits(del_b[0].copy())[0].copy()
                if del_b[1]:
                    var dp = self.alg_proof_ids.copy()
                    dp.append(pid)
                    var merged_lbls = merge_labels(left_labels, self._union_alg_labels())
                    self.splits.save_deleted_clause(
                        merged_lbls,
                        RestoredClause(pre_lits^, pre_lbls^, pre_pid, distance, is_sos, "split_left"),
                    )
                    left_labels = merged_lbls^
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return Ok(_split_empty(pid, left_labels^))

        var cid = self.next_clause_id
        self.next_clause_id += 1
        var cl = Clause(cid, lits^, left_labels^, is_sos, distance, pid, "split_left")

        # Forward syntactic subsumption against `active` (with cross-level restoration),
        # matching `_admit_single_clause` (`Active.sml`).
        var cl_len = len(cl.lits)
        var cross_sub_lbls = List[Int32]()
        var found_cross_sub = False
        for i in range(len(self.active)):
            ref act = self.active[i]
            if len(act.lits) > cl_len:
                continue
            if self.splits.is_deleted(act.labels):
                continue
            if labels_subset(act.labels, cl.labels):
                if clause_subsumes(arena, act, cl):
                    return Ok(_split_drop(self._strip_label(cl.labels, new_lvl)))
            elif self.splits.depth() > 0 and not found_cross_sub:
                if clause_subsumes(arena, act, cl):
                    found_cross_sub = True
                    cross_sub_lbls = act.labels.copy()
        if found_cross_sub:
            var block_lbls = self._strip_label(merge_labels(cl.labels, cross_sub_lbls), new_lvl)
            return Ok(_split_drop(block_lbls^))

        var skey = cl.canonical_key()
        if (skey not in self.seen_labels
                or self.splits.is_deleted(self.seen_labels[skey])
                or not labels_subset(self.seen_labels[skey], cl.labels)):
            self.seen_labels[skey] = cl.labels.copy()

        if len(cl.lits) == 1:
            self.units.add(arena, cl.lits[0], pid, cl.labels)

        if cl.is_algebraic(arena):
            if cl.symbol_count(arena) <= self.eff_max_alg_syms:
                self.alg_clauses.append(cl.lits.copy())
                self.alg_proof_ids.append(pid)
                self.alg_labels.append(cl.labels.copy())
                var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, cl.labels)
                if ref_res:
                    return Ok(_split_refutation(ref_res^))
            else:
                # Even if large, check immediate consistency of `clLeft` against `alg_clauses`!
                var ref_res = self._check_alg_refutation(arena, cl.lits.copy(), pid, cl.labels)
                if ref_res:
                    return Ok(_split_refutation(ref_res^))
                self.skipped_by_alg_or_weight = True

        return Ok(_split_ready(cl^))

    def _admit_step_derived(
        mut self,
        mut arena: TermArena,
        mut derived: List[_DerivedClause],
        given_distance: Float64,
        given_labels: List[Int32],
    ) raises -> Result[Optional[ProofId], KBOFailure]:
        """Sort a step's derived batch by utility (`Active.sml:1325`), assign one uniform distance
        `given_distance + Float64((len(derived) + 1) // 2)` (`Resolution.sml:463`), and admit all.
        """
        if len(derived) == 0:
            return Ok(Optional[ProofId]())
        var uniform_dist = given_distance + Float64((len(derived) + 1) // 2)

        # Insertion sort by utility (`0-lit -> unit eq -> unit -> multi-lit`).
        for i in range(1, len(derived)):
            var key = derived[i].copy()
            var key_u = _clause_utility(arena, key.lits)
            var j = i - 1
            while j >= 0 and _clause_utility(arena, derived[j].lits) > key_u:
                derived[j + 1] = derived[j].copy()
                j -= 1
            derived[j + 1] = key^

        var best_empty: Optional[Tuple[ProofId, List[Int32]]] = None
        for i in range(len(derived)):
            if self.clauses_generated >= self.config.max_clauses or self._timed_out():
                break
            ref dc = derived[i]
            if self.splits.is_deleted(dc.labels):
                continue
            # Once a split-level empty clause `best_empty` is found, skip multi-literal clauses
            # that will be invalidated by backtracking on `best_empty`'s labels, while still
            # admitting level-0 / surviving multi-literal consequences AND scanning 0-lit/unit
            # candidates for a shorter-label empty clause (`Waiting.sml:241-266`).
            if best_empty and len(dc.lits) > 1 and labels_subset(best_empty.value()[1], dc.labels):
                continue
            var emp = self._admit_clause(
                arena,
                dc.lits.copy(),
                dc.labels.copy(),
                dc.is_sos,
                uniform_dist,
                dc.rule,
                dc.parents.copy(),
                dc.note,
                skip_rewrite_pid=dc.skip_rewrite_pid,
            )
            if emp.is_err():
                return Err(emp.get[1]().value.copy())
            if case .Some(ep) = emp.get[0]().value:
                if len(ep[1]) == 0:
                    # Level-0 global contradiction: cannot have a shorter label!
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if proved.get[0]().value:
                        return proved^
                    if self.splits.is_deleted(given_labels):
                        return Ok(Optional[ProofId]())
                else:
                    if not best_empty or empty_labels_better(ep[1], best_empty.value()[1]):
                        best_empty = (ep[0], ep[1].copy())
        if best_empty:
            var ep = best_empty.take()
            var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
            if proved.is_err():
                return Err(proved.get[1]().value.copy())
            if proved.get[0]().value:
                return proved^
        return Ok(Optional[ProofId]())

    def _seed_initial_clauses(
        mut self,
        mut arena: TermArena,
        negated_goal_clauses: List[List[Literal]],
        use_auto_axioms: Bool,
        extra_axioms: List[AxiomDef],
    ) raises -> Result[Optional[ProveResult], KBOFailure]:
        """Run preflight counterexample check and admit negated goal + bound/division axioms."""
        self.start_ns = perf_counter_ns()
        self.limit_ns = self.config.time_limit_ms * 1_000_000 if self.config.time_limit_ms > 0 else 0
        self.eff_max_alg_syms = self.config.max_alg_clause_syms
        self.skipped_by_alg_or_weight = False
        # MetiTarski `Resolution.sml:135`: `Poly.ground_only` is True iff all negated conjecture
        # clauses are ground (universal conjecture); only non-ground conjectures invoke quantified NRA.
        self.ground_only = True
        for i in range(len(negated_goal_clauses)):
            ref gcl = negated_goal_clauses[i]
            for j in range(len(gcl)):
                if not arena.is_ground(gcl[j].atom):
                    self.ground_only = False
                    break
            if not self.ground_only:
                break

        if self.config.use_preflight_refute and len(extra_axioms) == 0:
            var cex = preflight_refute(arena, negated_goal_clauses)
            if cex:
                var outcome: Choice[ProveOutcome] = ProofCounterexample()
                return Ok(Optional[ProveResult](self._make_result(outcome^)))

        # 1. Admit negated conjecture clauses (SOS = True, initial distance = 2.5 per `Thm.sml:49`).
        for i in range(len(negated_goal_clauses)):
            var empty_p = List[ProofId]()
            var empty_l = List[Int32]()
            var emp = self._admit_clause(
                arena, negated_goal_clauses[i].copy(), empty_l^, True, 2.5, INF_ASSUME, empty_p^, String("goal_", i)
            )
            if emp.is_err():
                return Err(emp.get[1]().value.copy())
            if case .Some(ep) = emp.get[0]().value:
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok(Optional[ProveResult](self._finish_proved(arena, pid)))

        # 2. Admit bound & division axioms (SOS = False, initial distance = 2.5 per `Thm.sml:49`).
        var axioms = auto_include_axioms(arena, negated_goal_clauses, tier=self.config.axiom_tier) if use_auto_axioms else List[AxiomDef]()
        for i in range(len(extra_axioms)):
            axioms.append(extra_axioms[i].copy())
        for i in range(len(axioms)):
            var empty_p = List[ProofId]()
            var empty_l = List[Int32]()
            var emp = self._admit_clause(
                arena, axioms[i].lits.copy(), empty_l^, False, 2.5, INF_AXIOM, empty_p^, axioms[i].name
            )
            if emp.is_err():
                return Err(emp.get[1]().value.copy())
            if case .Some(ep) = emp.get[0]().value:
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok(Optional[ProveResult](self._finish_proved(arena, pid)))
        return Ok(Optional[ProveResult]())

    def _try_waiting_empty_recovery(
        mut self,
        mut arena: TermArena,
        outside_limit_hit: Bool,
        mut last_retry_unknowns: Int,
        mut outside_sos_count: Int,
    ) raises -> Result[Tuple[Bool, Optional[ProveResult]], KBOFailure]:
        """Handle empty `waiting` / `outside_sos_count` exhaustion:
        (a) full-budget Z3 retry, (b) `unforced_backtrack`, (c) in-place `maxalg=1001` retry.

        Returns `(should_continue, opt_proved_result)`.
        """
        if outside_limit_hit:
            self.skipped_by_alg_or_weight = True

        # (a) Full-budget RCF retry if prior Z3 timeouts occurred.
        if (len(self.alg_clauses) > 0
                and self.rcf.stats.smt_unknowns > last_retry_unknowns
                and not self._timed_out()):
            var rem_ms = (
                (self.limit_ns - Int(perf_counter_ns() - self.start_ns)) // 1_000_000
                if self.limit_ns > 0 else self.config.rcf_tlimit_ms * 4
            )
            if rem_ms > self.config.rcf_tlimit_ms:
                var capped_ms = rem_ms - 300 if rem_ms > 600 else rem_ms
                if capped_ms > 2000:
                    capped_ms = 2000
                last_retry_unknowns = self.rcf.stats.smt_unknowns
                var saved_tlim = self.rcf.tlimit_ms
                self.rcf.tlimit_ms = capped_ms
                self.rcf.clear_unknown_cache()
                var retry_res = self.rcf.check_sat(arena, self.alg_clauses)
                self.rcf.tlimit_ms = saved_tlim
                if retry_res == RCF_UNSAT:
                    var empty = List[Literal]()
                    var used_pids = self.alg_proof_ids.copy()
                    var used_lbls = self._union_alg_labels()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                    var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                    if not self.waiting.is_empty():
                        outside_sos_count = 0
                        return Ok((True, Optional[ProveResult]()))

        # (b) `unforcedBacktrack` on exhausted split branch (`SplitStack.sml:1110-1134`, `Resolution.sml:252-298`):
        # only when `waiting` actually emptied (NOT when `outside_limit_hit` fired!).
        if not outside_limit_hit and self.splits.depth() > 0:
            var ubt = self.splits.unforced_backtrack()
            if ubt.did_backtrack:
                if ubt.popped_parent_proof_id != NO_PROOF:
                    self.no_split_pids[ubt.popped_parent_proof_id] = True
                var purged = self._purge_deleted_clauses(arena)
                if purged.is_err():
                    return Err(purged.get[1]().value.copy())
                var r_emp = self._restore_clauses_list(arena, ubt.restored_clauses)
                if r_emp.is_err():
                    return Err(r_emp.get[1]().value.copy())
                if case .Some(ep) = r_emp.get[0]().value:
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                outside_sos_count = 0
                return Ok((True, Optional[ProveResult]()))

        # (c) In-place `maxalg = 1001` retry preserving level-0 clauses (`Resolution.sml:270-298`)!
        # Preserves `self.waiting.max_weight` (matching `Resolution.sml:278`).
        if (self.config.rerun_high_max_alg and self.eff_max_alg_syms < 1000
                and self.skipped_by_alg_or_weight and not self._timed_out()):
            self.eff_max_alg_syms = 1001
            outside_sos_count = 0

            var lvl0_clauses = List[Clause]()
            var lvl0_pids = Dict[ProofId, Bool]()
            for ai in range(len(self.active)):
                if len(self.active[ai].labels) == 0:
                    lvl0_pids[self.active[ai].proof_id] = True
                    lvl0_clauses.append(self.active[ai].copy())
            # Preserve level-0 algebraic clauses (including algebraic `split_learn` clauses
            # stored directly in `self.alg_clauses` rather than `waiting`/`active`).
            for ki in range(len(self.alg_clauses)):
                if len(self.alg_labels[ki]) == 0:
                    var acid = self.next_clause_id
                    self.next_clause_id += 1
                    lvl0_pids[self.alg_proof_ids[ki]] = True
                    lvl0_clauses.append(
                        Clause(acid, self.alg_clauses[ki].copy(), List[Int32](), True, 1.0, self.alg_proof_ids[ki], "lvl0_alg")
                    )
            for ui in range(len(self.univ_alg_clauses)):
                if len(self.univ_alg_labels[ui]) == 0:
                    var ucid = self.next_clause_id
                    self.next_clause_id += 1
                    lvl0_pids[self.univ_alg_pids[ui]] = True
                    lvl0_clauses.append(
                        Clause(ucid, self.univ_alg_clauses[ui].copy(), List[Int32](), True, 1.0, self.univ_alg_pids[ui], "lvl0_ualg")
                    )
            var saved_lvl0 = self.splits.collect_level0_restored()
            for si in range(len(saved_lvl0)):
                ref sc = saved_lvl0[si]
                var rcid = self.next_clause_id
                self.next_clause_id += 1
                var sc_origin = sc.origin_name if sc.origin_name != "" else "lvl0_retry"
                lvl0_pids[sc.proof_id] = True
                lvl0_clauses.append(
                    Clause(rcid, sc.lits.copy(), List[Int32](), sc.is_sos, sc.distance, sc.proof_id, sc_origin)
                )
            while not self.waiting.is_empty():
                var wopt = self.waiting.pop()
                if wopt:
                    var wcl = wopt.take()
                    if len(wcl.labels) == 0:
                        lvl0_pids[wcl.proof_id] = True
                        lvl0_clauses.append(wcl^)
            # Preserve level-0 units stored only in `self.units` (e.g. oversized level-0 algebraic
            # `split_learn` units from `_admit_negated_left_split`), deduplicated by `ProofId`
            # so symmetric `r = l` unit copies are not duplicated.
            for ui in range(len(self.units.entries)):
                if len(self.units.entries[ui].labels) == 0:
                    var u_pid = self.units.entries[ui].pid
                    if u_pid not in lvl0_pids:
                        lvl0_pids[u_pid] = True
                        var ucid = self.next_clause_id
                        self.next_clause_id += 1
                        var ulits: List[Literal] = [self.units.entries[ui].lit]
                        lvl0_clauses.append(
                            Clause(ucid, ulits^, List[Int32](), True, 1.0, u_pid, "lvl0_unit")
                        )

            self.active.clear()
            self.lit_net.clear()
            self.eq_active.clear()
            self.alg_clauses.clear()
            self.alg_proof_ids.clear()
            self.alg_labels.clear()
            self.univ_alg_clauses.clear()
            self.univ_alg_pids.clear()
            self.univ_alg_labels.clear()
            self.seen_labels.clear()
            self.no_split_pids.clear()
            self.speculative_split_lits.clear()
            self.units.entries.clear()
            self.units.by_key.clear()
            self.rewrites = RewriteSet()
            self.splits = SplitStack(max_depth=self.config.max_split_depth)

            var alg_added = False
            var univ_added = False
            for li in range(len(lvl0_clauses)):
                var lcl = lvl0_clauses[li].copy()
                var lkey = lcl.canonical_key()
                if lkey in self.seen_labels:
                    continue
                self.seen_labels[lkey] = List[Int32]()
                if len(lcl.lits) == 1:
                    self.units.add(arena, lcl.lits[0], lcl.proof_id, lcl.labels)
                    var added = self.rewrites.add_unit_eq_checked(arena, lcl.lits[0], lcl.proof_id, lcl.labels)
                    if added.is_err():
                        return Err(added.get[1]().value.copy())
                if (lcl.is_algebraic(arena) and lcl.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_alg_pid(lcl.proof_id)):
                    self.alg_clauses.append(lcl.lits.copy())
                    self.alg_proof_ids.append(lcl.proof_id)
                    self.alg_labels.append(List[Int32]())
                    alg_added = True
                elif (not self.ground_only and (not self.config.use_sos or lcl.is_sos)
                        and not lcl.is_ground(arena) and len(self.univ_alg_clauses) < 32
                        and lcl.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_univ_alg_pid(lcl.proof_id)
                        and self.rcf.is_univ_poly_clause(arena, lcl.lits)):
                    self.univ_alg_clauses.append(lcl.lits.copy())
                    self.univ_alg_pids.append(lcl.proof_id)
                    self.univ_alg_labels.append(List[Int32]())
                    univ_added = True
                self.waiting.push(arena, lcl^, bypass_max_weight=True)
            var reduced = self.rewrites.reduce_rules_with_labels_checked(
                arena, self.proof, ground_only=self._arith_ground_only()
            )
            if reduced.is_err():
                return Err(reduced.get[1]().value.copy())
            ref red_eqs = reduced.get[0]().value
            for ri in range(len(red_eqs)):
                var r_pid = red_eqs[ri][0]
                var r_lits = self.proof.steps[Int(r_pid)].conclusion.copy()
                if len(r_lits) == 0:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, r_pid))))
                var r_cid = self.next_clause_id
                self.next_clause_id += 1
                var rcl = Clause(r_cid, r_lits.copy(), List[Int32](), True, 1.0, r_pid, "rw_reduce")
                var rkey = rcl.canonical_key()
                if rkey in self.seen_labels:
                    continue
                self.seen_labels[rkey] = List[Int32]()
                if len(rcl.lits) == 1:
                    self.units.add(arena, rcl.lits[0], r_pid, rcl.labels)
                if (rcl.is_algebraic(arena) and rcl.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_alg_pid(r_pid)):
                    self.alg_clauses.append(rcl.lits.copy())
                    self.alg_proof_ids.append(r_pid)
                    self.alg_labels.append(List[Int32]())
                    alg_added = True
                self.waiting.push(arena, rcl^, bypass_max_weight=True)
            if alg_added:
                var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, List[Int32]())
                if case .Some(rr) = ref_res:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, rr[0]))))
            if (alg_added or univ_added) and not self.ground_only and len(self.univ_alg_clauses) > 0:
                if alg_added:
                    for uk in range(len(self.univ_alg_clauses)):
                        var ulits = self.univ_alg_clauses[uk].copy()
                        var upid = self.univ_alg_pids[uk]
                        var ulbls = self.univ_alg_labels[uk].copy()
                        var uref = self._check_univ_single_refutation(arena, ulits, upid, ulbls)
                        if case .Some(rr) = uref:
                            return Ok((False, Optional[ProveResult](self._finish_proved(arena, rr[0]))))
                var mref = self._check_univ_multi_refutation(arena, List[Int32]())
                if case .Some(rr) = mref:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, rr[0]))))
            if not self.waiting.is_empty():
                return Ok((True, Optional[ProveResult]()))

        return Ok((False, Optional[ProveResult]()))

    def _process_popped_algebraic(
        mut self,
        mut arena: TermArena,
        mut given: Clause,
    ) raises -> Result[Tuple[Bool, Optional[ProveResult]], KBOFailure]:
        """Run popped-clause `checkAlgebraicClause`, lazy algebraic subsumption,
        demodulation/neq_conv/unit simplification, and post-simplification `alg_clauses` registration.

        Returns `(keep_given, opt_proved_result)`.
        """
        # MetiTarski `Resolution.sml:221-235, 305` `checkAlgebraicClause`:
        # Test EVERY popped ground algebraic clause (even if `symbol_count > eff_max_alg_syms`!)
        # against `self.alg_clauses` for immediate RCF refutation without bloating `self.alg_clauses`!
        if (given.is_algebraic(arena) and not self._has_alg_pid(given.proof_id)
                and not self._timed_out()):
            var ref_res = self._check_alg_refutation(arena, given.lits.copy(), given.proof_id, given.labels)
            if case .Some(rr) = ref_res:
                var ref_pid = rr[0]
                var used_lbls = rr[1].copy()
                if not labels_subset(used_lbls, given.labels):
                    self.splits.save_deleted_clause(
                        used_lbls,
                        RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                    )
                var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))
        elif (not self.ground_only and (not self.config.use_sos or given.is_sos)
                and not given.is_ground(arena) and self.rcf.is_univ_poly_clause(arena, given.lits)
                and not self._timed_out()):
            var uref = self._check_univ_single_refutation(arena, given.lits, given.proof_id, given.labels)
            if case .Some(rr) = uref:
                var ref_pid = rr[0]
                var used_lbls = rr[1].copy()
                if not labels_subset(used_lbls, given.labels):
                    self.splits.save_deleted_clause(
                        used_lbls,
                        RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                    )
                var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))
            if (len(self.univ_alg_clauses) < 32
                    and given.symbol_count(arena) <= self.eff_max_alg_syms
                    and not self._has_univ_alg_pid(given.proof_id)):
                self.univ_alg_clauses.append(given.lits.copy())
                self.univ_alg_pids.append(given.proof_id)
                self.univ_alg_labels.append(given.labels.copy())
                var mref = self._check_univ_multi_refutation(arena, given.labels)
                if case .Some(rr) = mref:
                    var ref_pid = rr[0]
                    var used_lbls = rr[1].copy()
                    if not labels_subset(used_lbls, given.labels):
                        self.splits.save_deleted_clause(
                            used_lbls,
                            RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                        )
                    var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                    return Ok((False, Optional[ProveResult]()))
            elif given.symbol_count(arena) > self.eff_max_alg_syms:
                self.skipped_by_alg_or_weight = True

        # Lazy algebraic subsumption on popped `given` (`Resolution.sml:354` `clause_is_new`):
        if (self.config.use_algebraic_subsumption
                and (not self.config.use_sos or given.is_sos)
                and not given.origin_name.startswith("goal_")
                and len(self.alg_clauses) > 0 and not self._timed_out()):
            var sub_alg_g = List[List[Literal]]()
            var has_deeper_g = False
            for ak in range(len(self.alg_clauses)):
                if self.alg_proof_ids[ak] == given.proof_id:
                    continue
                if labels_subset(self.alg_labels[ak], given.labels):
                    sub_alg_g.append(self.alg_clauses[ak].copy())
                else:
                    has_deeper_g = True
            if len(sub_alg_g) > 0 and self.rcf.algebraic_subsumption(
                arena, given.lits, sub_alg_g, quick=self.config.quick_alg_simp, ground_only=self.ground_only
            ):
                return Ok((False, Optional[ProveResult]()))
            if has_deeper_g and self.splits.depth() > 0:
                var all_alg_g = List[List[Literal]]()
                for ak in range(len(self.alg_clauses)):
                    if self.alg_proof_ids[ak] != given.proof_id:
                        all_alg_g.append(self.alg_clauses[ak].copy())
                if len(all_alg_g) > 0 and self.rcf.algebraic_subsumption(
                    arena, given.lits, all_alg_g, quick=self.config.quick_alg_simp, ground_only=self.ground_only
                ):
                    var alg_lbl = merge_labels(given.labels, self._union_alg_labels())
                    self.splits.save_deleted_clause(
                        alg_lbl,
                        RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                    )
                    return Ok((False, Optional[ProveResult]()))

        # Simplify popped `given` BEFORE `caseSplitClause` (`Resolution.sml:411`):
        # demodulation (NOT hard-gated on `given.is_sos` when `use_sos=False`), `mkNeqConvs`,
        # and unit reduction against rules/units added after `given` was enqueued!
        var pre_pid = given.proof_id
        if ((not self.config.use_sos or given.is_sos)
                and given.origin_name != "equals_split"
                and len(self.rewrites.rules) > 0):
            var demod = demodulate_clause_checked(arena, self.rewrites, self.proof, given.lits, given.labels, given.proof_id, given.proof_id, self._arith_ground_only())
            if demod.is_err():
                return Err(demod.get[1]().value.copy())
            if not demod.get[0]().value:
                return Ok((False, Optional[ProveResult]()))
            if given.is_empty():
                var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))

        if len(given.lits) >= 2:
            var neq = apply_neq_convs_checked(arena, self.proof, given.lits, given.proof_id, self._arith_ground_only())
            if neq.is_err():
                return Err(neq.get[1]().value.copy())
            if not neq.get[0]().value:
                return Ok((False, Optional[ProveResult]()))
            if given.is_empty():
                var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))

        if len(given.lits) >= 1:
            var expanded = expand_abbrevs_checked(arena, self.proof, given.lits, given.proof_id, self._arith_ground_only())
            if expanded.is_err():
                return Err(expanded.get[1]().value.copy())
            if not expanded.get[0]().value:
                return Ok((False, Optional[ProveResult]()))
            if given.is_empty():
                var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))

        # Unit reduction on popped `given` against units added after `given` was enqueued
        # (`Active.sml:790-817, 1509-1529`, `Resolution.sml:411`): Phase 1 (subset-label) +
        # Phase 2 (cross-level with SplitStack restoration).
        if len(self.units.entries) > 0 and len(given.lits) > 0:
            var unit_dropped = False
            var ui = 0
            while ui < len(given.lits):
                var chk = self.units.check_literal(arena, given.lits[ui], given.labels, skip_pid=given.proof_id)
                if chk[0] == 1:
                    unit_dropped = True
                    break
                if chk[0] == 2:
                    _ = given.lits.pop(ui)
                    var rp: List[ProofId] = [given.proof_id, chk[1]]
                    given.proof_id = self.proof.record(INF_RESOLVE, given.lits, rp^, "unit_del")
                    if given.is_empty():
                        break
                else:
                    ui += 1
            if unit_dropped:
                return Ok((False, Optional[ProveResult]()))
            if given.is_empty():
                var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))

            # Avoid tainting stale root-level clauses with unrelated branch-local units.
            if self.splits.depth() > 0 and len(given.labels) > 0:
                var cui = 0
                while cui < len(given.lits):
                    var cchk = self.units.check_literal_cross_level(
                        arena, given.lits[cui], given.labels, self.splits, skip_pid=given.proof_id
                    )
                    if cchk[0] == 1:
                        self.splits.save_deleted_clause(
                            cchk[2],
                            RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                        )
                        return Ok((False, Optional[ProveResult]()))
                    if cchk[0] == 2:
                        var new_lbls = merge_labels(given.labels, cchk[2])
                        self.splits.save_deleted_clause(
                            new_lbls,
                            RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                        )
                        _ = given.lits.pop(cui)
                        given.labels = new_lbls^
                        var rp: List[ProofId] = [given.proof_id, cchk[1]]
                        given.proof_id = self.proof.record(INF_RESOLVE, given.lits, rp^, "unit_del")
                        if given.is_empty():
                            break
                    else:
                        cui += 1
                if given.is_empty():
                    var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                    return Ok((False, Optional[ProveResult]()))

        # Forward syntactic subsumption of popped `given` against ALL active clauses added since enqueueing
        # (`Active.sml:790-817, 1509-1529`, `Resolution.sml:411`), with cross-level SplitStack restoration!
        var g_len = len(given.lits)
        var cross_sub_lbls = List[Int32]()
        var found_cross_sub = False
        for ai in range(len(self.active)):
            ref act = self.active[ai]
            if act.proof_id == given.proof_id or len(act.lits) > g_len:
                continue
            if self.splits.is_deleted(act.labels):
                continue
            if labels_subset(act.labels, given.labels):
                if clause_subsumes(arena, act, given):
                    return Ok((False, Optional[ProveResult]()))
            elif self.splits.depth() > 0 and len(given.labels) > 0 and not found_cross_sub:
                if clause_subsumes(arena, act, given):
                    found_cross_sub = True
                    cross_sub_lbls = act.labels.copy()
        if found_cross_sub:
            self.splits.save_deleted_clause(
                cross_sub_lbls,
                RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
            )
            return Ok((False, Optional[ProveResult]()))

        if given.proof_id != pre_pid:
            var dkey = given.canonical_key()
            if dkey in self.seen_labels:
                ref prev_lbls = self.seen_labels[dkey]
                if not self.splits.is_deleted(prev_lbls) and labels_subset(prev_lbls, given.labels):
                    return Ok((False, Optional[ProveResult]()))
            self.seen_labels[dkey] = given.labels.copy()
            var pending_bd_emp: Optional[Tuple[ProofId, List[Int32]]] = None
            if len(given.lits) == 1:
                self.units.add(arena, given.lits[0], given.proof_id, given.labels)
                if len(given.labels) == 0:
                    var bd_emp = self._register_unit_rewrite_and_back_demod(
                        arena, given.lits[0], given.proof_id, given.labels
                    )
                    if bd_emp.is_err():
                        return Err(bd_emp.get[1]().value.copy())
                    if case .Some(ep) = bd_emp.get[0]().value:
                        if len(ep[1]) == 0:
                            var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                            if proved.is_err():
                                return Err(proved.get[1]().value.copy())
                            if case .Some(pid) = proved.get[0]().value:
                                return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                            return Ok((False, Optional[ProveResult]()))
                        pending_bd_emp = (ep[0], ep[1].copy())
            if given.is_algebraic(arena):
                if given.symbol_count(arena) <= self.eff_max_alg_syms:
                    if not self._has_alg_pid(given.proof_id):
                        self.alg_clauses.append(given.lits.copy())
                        self.alg_proof_ids.append(given.proof_id)
                        self.alg_labels.append(given.labels.copy())
                        var ref_res = self._check_alg_refutation(arena, None, NO_PROOF, given.labels)
                        if case .Some(rr) = ref_res:
                            var ref_pid = rr[0]
                            var used_lbls = rr[1].copy()
                            if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                                ref_pid = pending_bd_emp.value()[0]
                                used_lbls = pending_bd_emp.value()[1].copy()
                            if not labels_subset(used_lbls, given.labels):
                                self.splits.save_deleted_clause(
                                    used_lbls,
                                    RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                                )
                            var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                            if proved.is_err():
                                return Err(proved.get[1]().value.copy())
                            if case .Some(pid) = proved.get[0]().value:
                                return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                            return Ok((False, Optional[ProveResult]()))
                else:
                    self.skipped_by_alg_or_weight = True
            elif (not self.ground_only and (not self.config.use_sos or given.is_sos)
                    and not given.is_ground(arena) and self.rcf.is_univ_poly_clause(arena, given.lits)):
                var uref = self._check_univ_single_refutation(arena, given.lits, given.proof_id, given.labels)
                if case .Some(rr) = uref:
                    var ref_pid = rr[0]
                    var used_lbls = rr[1].copy()
                    if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                        ref_pid = pending_bd_emp.value()[0]
                        used_lbls = pending_bd_emp.value()[1].copy()
                    if not labels_subset(used_lbls, given.labels):
                        self.splits.save_deleted_clause(
                            used_lbls,
                            RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                        )
                    var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                    return Ok((False, Optional[ProveResult]()))
                if (len(self.univ_alg_clauses) < 32
                        and given.symbol_count(arena) <= self.eff_max_alg_syms
                        and not self._has_univ_alg_pid(given.proof_id)):
                    self.univ_alg_clauses.append(given.lits.copy())
                    self.univ_alg_pids.append(given.proof_id)
                    self.univ_alg_labels.append(given.labels.copy())
                    var mref = self._check_univ_multi_refutation(arena, given.labels)
                    if case .Some(rr) = mref:
                        var ref_pid = rr[0]
                        var used_lbls = rr[1].copy()
                        if pending_bd_emp and empty_labels_better(pending_bd_emp.value()[1], used_lbls):
                            ref_pid = pending_bd_emp.value()[0]
                            used_lbls = pending_bd_emp.value()[1].copy()
                        if not labels_subset(used_lbls, given.labels):
                            self.splits.save_deleted_clause(
                                used_lbls,
                                RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos, given.origin_name),
                            )
                        var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                        if proved.is_err():
                            return Err(proved.get[1]().value.copy())
                        if case .Some(pid) = proved.get[0]().value:
                            return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                        return Ok((False, Optional[ProveResult]()))
                elif given.symbol_count(arena) > self.eff_max_alg_syms:
                    self.skipped_by_alg_or_weight = True
            # MetiTarski `Resolution.sml:411-431`: when popped `given` was actually simplified,
            # run `Active.factorOnly` (factor & re-enqueue into `waiting` with updated weight)
            # instead of immediately activating and deducing from it in the same step!
            var req_cid = self.next_clause_id
            self.next_clause_id += 1
            var req_cl = Clause(
                req_cid, given.lits.copy(), given.labels.copy(),
                given.is_sos, given.distance, given.proof_id, given.origin_name,
            )
            self.waiting.push(arena, req_cl^, bypass_max_weight=True)
            if case .Some(ep) = pending_bd_emp:
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
                return Ok((False, Optional[ProveResult]()))
            if len(given.lits) >= 2 and not self._timed_out():
                var f_emp = self._eager_factor_clause(
                    arena, given.lits.copy(), given.labels.copy(),
                    given.is_sos, given.distance, given.proof_id,
                )
                if f_emp.is_err():
                    return Err(f_emp.get[1]().value.copy())
                if case .Some(ep) = f_emp.get[0]().value:
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if proved.is_err():
                        return Err(proved.get[1]().value.copy())
                    if case .Some(pid) = proved.get[0]().value:
                        return Ok((False, Optional[ProveResult](self._finish_proved(arena, pid))))
            return Ok((False, Optional[ProveResult]()))

        return Ok((True, Optional[ProveResult]()))

    def _collect_given_inferences(
        self,
        mut arena: TermArena,
        given: Clause,
        given_has_eq: Bool,
        mut step_derived: List[_DerivedClause],
    ) raises -> Result[Bool, KBOFailure]:
        """Collect all deductions of `given` (`Active.deduce`): splits, reflexivity, Sturm bounds,
        indexed binary resolution, and paramodulation. Returns `False` if timed out.
        """
        var case_splits = collect_case_split_inferences_checked(arena, given, self.config, self.ground_only, step_derived)
        if case_splits.is_err():
            return Err(case_splits.get[1]().value.copy())

        # 5. Reflexivity resolution (`Clause.sml`).
        var reflexive = collect_reflexivity_resolve_checked(arena, given, self.ground_only, step_derived)
        if reflexive.is_err():
            return Err(reflexive.get[1]().value.copy())

        # 6. Exact Sturm nonlinear special-function bound deduction (guarded by config toggle).
        collect_sturm_inferences(arena, given, self.config, step_derived)

        # 7. Indexed binary resolution via `LiteralNet`.
        var given_is_lgen_or_gen = (
            not given.is_sos
            and (
                given.origin_name.endswith("_le")
                or given.origin_name.endswith("_lt")
                or given.origin_name.startswith("leq_")
            )
        )
        var candidates = self.lit_net.query_complementary_checked(arena, given, self.ground_only)
        if candidates.is_err():
            return Err(candidates.get[1]().value.copy())
        ref cand_indices = candidates.get[0]().value
        for ci in range(len(cand_indices)):
            if self._timed_out():
                return Ok(False)
            var ai = cand_indices[ci]
            if ai >= len(self.active):
                continue
            var partner = self.active[ai].copy()
            if self.splits.is_deleted(partner.labels):
                continue
            if self.config.use_sos and not given.is_sos and not partner.is_sos:
                continue
            # In Original MetiTarski 2.4, `lgen` bound axioms all have positive `lgen` heads
            # and `general.ax` uses `<=` (distinct predicate from `lgen`), so expanded `_le`/`_lt`
            # bound axioms and `leq_*` division axioms never cross-resolve outside SOS.
            if given_is_lgen_or_gen and not partner.is_sos:
                var p_is_lgen_or_gen = (
                    partner.origin_name.endswith("_le")
                    or partner.origin_name.endswith("_lt")
                    or partner.origin_name.startswith("leq_")
                )
                if p_is_lgen_or_gen:
                    continue
            var resolved = collect_resolve_pair_checked(arena, given, partner, self.ground_only, self.splits, step_derived)
            if resolved.is_err():
                return Err(resolved.get[1]().value.copy())

        # 8. Paramodulation: active positive equations into `given`.
        for ei in range(len(self.eq_active)):
            if self._timed_out():
                return Ok(False)
            var ai = self.eq_active[ei]
            if ai >= len(self.active):
                continue
            var eq_cl = self.active[ai].copy()
            if self.splits.is_deleted(eq_cl.labels):
                continue
            if self.config.use_sos and not given.is_sos and not eq_cl.is_sos:
                continue
            var paramod = collect_paramodulate_checked(arena, eq_cl, given, self.ground_only, self.splits, step_derived)
            if paramod.is_err():
                return Err(paramod.get[1]().value.copy())

        # 9. Paramodulation: `given` (if positive equation) into active clauses.
        if given_has_eq:
            for ai in range(len(self.active)):
                if self._timed_out():
                    return Ok(False)
                var target = self.active[ai].copy()
                if self.splits.is_deleted(target.labels):
                    continue
                if self.config.use_sos and not given.is_sos and not target.is_sos:
                    continue
                var paramod = collect_paramodulate_checked(arena, given, target, self.ground_only, self.splits, step_derived)
                if paramod.is_err():
                    return Err(paramod.get[1]().value.copy())

        return Ok(True)

    def prove_checked(
        mut self,
        mut arena: TermArena,
        negated_goal_clauses: List[List[Literal]],
        use_auto_axioms: Bool = True,
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> Result[ProveResult, KBOFailure]:
        """Refute `negated_goal_clauses` together with auto-included special-function bound axioms."""
        var seeded = self._seed_initial_clauses(arena, negated_goal_clauses, use_auto_axioms, extra_axioms)
        if seeded.is_err():
            return Err(seeded.get[1]().value.copy())
        if case .Some(result) = seeded.get[0]().value:
            return Ok(result.copy())

        # Main iterative given-clause loop with `LiteralNet`, `SplitStack`, `outside_sos_count`,
        # `unforced_backtrack`, and in-place `maxalg = 1001` retry.
        var last_retry_unknowns = 0
        var outside_sos_count = 0

        while True:
            if self.given_steps >= self.config.max_given or self.clauses_generated >= self.config.max_clauses:
                var outcome: Choice[ProveOutcome] = ProofLimit()
                return Ok(self._make_result(outcome^))
            if self._timed_out():
                var outcome: Choice[ProveOutcome] = ProofLimit()
                return Ok(self._make_result(outcome^))

            var outside_limit_hit = (
                self.config.max_run_outside_sos > 0
                and outside_sos_count > self.config.max_run_outside_sos
            )
            if self.waiting.is_empty() or outside_limit_hit:
                var rec = self._try_waiting_empty_recovery(
                    arena, outside_limit_hit, last_retry_unknowns, outside_sos_count
                )
                if rec.is_err():
                    return Err(rec.get[1]().value.copy())
                ref recovery = rec.get[0]().value
                if case .Some(res) = recovery[1]:
                    return Ok(res.copy())
                if recovery[0]:
                    continue
                break

            var given_opt = self.waiting.pop()
            if not given_opt:
                continue
            var given = given_opt.take()
            # Lazy deleted-split filtering!
            if self.splits.is_deleted(given.labels):
                continue

            if given.is_sos:
                outside_sos_count = 0
            else:
                outside_sos_count += 1

            self.given_steps += 1
            if self.config.trace and self.given_steps <= 40:
                var el_ms = Int(perf_counter_ns() - self.start_ns) // 1_000_000
                var s_fmt = given.format(arena)
                if s_fmt.byte_length() > 160:
                    var pref = String(s_fmt[byte=:160])
                    s_fmt = String(pref, "...")
                print(
                    "[G", self.given_steps, " t=", el_ms, "ms d=", Int(given.distance),
                    " sos=", given.is_sos, " syms=", given.symbol_count(arena),
                    " alg=", len(self.alg_clauses), " spl=", self.splits.depth(),
                    " ", given.origin_name, "] ", s_fmt,
                    sep="",
                )

            if given.is_empty():
                var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                if proved.is_err():
                    return Err(proved.get[1]().value.copy())
                if case .Some(pid) = proved.get[0]().value:
                    return Ok(self._finish_proved(arena, pid))
                continue

            var pop_res = self._process_popped_algebraic(arena, given)
            if pop_res.is_err():
                return Err(pop_res.get[1]().value.copy())
            ref popped = pop_res.get[0]().value
            if case .Some(res) = popped[1]:
                return Ok(res.copy())
            if not popped[0]:
                continue

            # MetiTarski `Resolution.sml:393-431` & `Active.sml:361-369` ground case-splitting (`SplitStack`):
            # 1) Normal split on ground clause with >= 2 special `<=` literals, OR
            # 2) Speculative split fallback when algebraic literal deletion returned `RCF_UNKNOWN`.
            # Process `clLeft` straight into `active` in the SAME iteration (not via `waiting`)!
            if (self.config.use_splitting and self.splits.can_split()
                    and len(given.lits) >= 2 and given.is_ground(arena)
                    and given.proof_id not in self.no_split_pids):
                var pick = -1
                if self._count_non_alg_lits(arena, given.lits) >= 2:
                    var picked = self._pick_split_literal(arena, given.lits)
                    if picked.is_err():
                        return Err(picked.get[1]().value.copy())
                    pick = picked.get[0]().value
                elif given.proof_id in self.speculative_split_lits:
                    var unk_lit = self.speculative_split_lits[given.proof_id]
                    for li in range(len(given.lits)):
                        if given.lits[li] == unk_lit:
                            pick = li
                            break

                if pick >= 0:
                    var left_lit = given.lits[pick]
                    if not self.splits.has_active_left_lit(left_lit):
                        var right_lits = List[Literal](capacity=len(given.lits) - 1)
                        for k in range(len(given.lits)):
                            if k != pick:
                                right_lits.append(given.lits[k])
                        var pushed = self.splits.push_split(
                            left_lit,
                            right_lits^,
                            given.lits,
                            given.labels,
                            given.proof_id,
                            given.distance,
                            given.is_sos,
                            given.origin_name,
                        )
                        var prep_result = self._prepare_split_left_direct(
                            arena,
                            left_lit,
                            pushed[1].copy(),
                            given.is_sos,
                            given.distance,
                            given.proof_id,
                            pushed[0],
                        )
                        if prep_result.is_err():
                            return Err(prep_result.get[1]().value.copy())
                        ref prep = prep_result.get[0]().value
                        if prep[0] == 0:
                            if case .Some(ep) = prep[2]:
                                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                                if proved.is_err():
                                    return Err(proved.get[1]().value.copy())
                                if case .Some(pid) = proved.get[0]().value:
                                    return Ok(self._finish_proved(arena, pid))
                            continue
                        if prep[0] == 1:
                            if (len(self.splits.frames) > 0
                                    and self.splits.frames[len(self.splits.frames) - 1].level == pushed[0]):
                                var orphan = self.splits.frames.pop()
                                self.splits.deleted[orphan.level] = True
                                if len(prep[3]) > 0:
                                    self.splits.save_deleted_clause(
                                        prep[3],
                                        RestoredClause(
                                            orphan.parent_lits.copy(),
                                            orphan.parent_labels.copy(),
                                            orphan.parent_proof_id,
                                            orphan.parent_distance,
                                            orphan.parent_is_sos,
                                            orphan.parent_origin_name,
                                        ),
                                    )
                            continue
                        # Fall straight through with `given = clLeft` into `active` in this same iteration!
                        if case .Some(left_clause) = prep[1]:
                            given = left_clause.copy()
                        else:
                            continue

            # Move `given` into `active` and index in `lit_net` / `eq_active`.
            var act_idx = len(self.active)
            self.active.append(given.copy())
            var has_eq = self._index_clause(arena, act_idx, given)
            if has_eq.is_err():
                return Err(has_eq.get[1]().value.copy())
            var given_has_eq = has_eq.get[0]().value
            if given_has_eq:
                self.eq_active.append(act_idx)

            # Collect all consequences of `given` in one batch (`Active.deduce`), then admit with
            # utility sorting and uniform step distance `given.distance + ((k + 1) // 2)`!
            var step_derived = List[_DerivedClause]()
            var collected = self._collect_given_inferences(arena, given, given_has_eq, step_derived)
            if collected.is_err():
                return Err(collected.get[1]().value.copy())
            if not collected.get[0]().value:
                var outcome: Choice[ProveOutcome] = ProofLimit()
                return Ok(self._make_result(outcome^))

            var proved = self._admit_step_derived(arena, step_derived, given.distance, given.labels)
            if proved.is_err():
                return Err(proved.get[1]().value.copy())
            if case .Some(pid) = proved.get[0]().value:
                return Ok(self._finish_proved(arena, pid))

        var outcome: Choice[ProveOutcome] = ProofExhausted()
        return Ok(self._make_result(outcome^))

    def prove(
        mut self,
        mut arena: TermArena,
        negated_goal_clauses: List[List[Literal]],
        use_auto_axioms: Bool = True,
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> ProveResult:
        """Temporary raising adapter; use `prove_checked`."""
        var result = self.prove_checked(arena, negated_goal_clauses, use_auto_axioms, extra_axioms)
        if result.is_err():
            raise Error(kbo_error_message(result.get[1]().value))
        return result.get[0]().value.copy()


def prove_staged(
    mut arena: TermArena,
    negated_goal_clauses: List[List[Literal]],
    stage0_given: Int = 80,
    stage1_given: Int = 250,
    rcf_tlimit_ms: Int = 250,
    time_limit_ms: Int = 0,
) raises -> ProveResult:
    """Two-stage MetiTarski search: fast Tier-0 pass followed by extended Tier-1 + SplitStack pass."""
    var t0_ns = perf_counter_ns()
    var stage0_time = (time_limit_ms // 3) if time_limit_ms > 0 else 0
    if time_limit_ms > 0 and stage0_time < 500:
        stage0_time = time_limit_ms
    var p0 = Prover(
        ProverConfig(
            max_given=stage0_given,
            max_clauses=2000,
            rcf_rlimit=80_000,
            rcf_tlimit_ms=rcf_tlimit_ms,
            time_limit_ms=stage0_time,
            axiom_tier=0,
            max_split_depth=100,
            use_splitting=True,
            use_preflight_refute=True,
        )
    )
    var r0 = p0.prove(arena, negated_goal_clauses)
    if r0.is_proved() or r0.is_counterexample():
        return r0^

    var rem_time = 0
    if time_limit_ms > 0:
        var elapsed_ms = Int(perf_counter_ns() - t0_ns) // 1_000_000
        rem_time = time_limit_ms - elapsed_ms
        if rem_time <= 100:
            return r0^

    var p1 = Prover(
        ProverConfig(
            max_given=stage1_given,
            max_clauses=4500,
            rcf_rlimit=150_000,
            rcf_tlimit_ms=rcf_tlimit_ms * 2,
            time_limit_ms=rem_time,
            axiom_tier=1,
            max_split_depth=100,
            use_splitting=True,
            use_preflight_refute=False,  # already checked in stage 0
        )
    )
    return p1.prove(arena, negated_goal_clauses)
