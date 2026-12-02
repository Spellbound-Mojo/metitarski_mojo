"""Iterative MetiTarski given-clause resolution + paramodulation + SplitStack + RCF prover loop."""

from std.collections import Dict
from std.time import perf_counter_ns
from .term import (
    TermArena, TermId, SymId, Subst,
    KIND_APP, SYM_EQ, SYM_LE,
)
from .clause import (
    Literal, Clause, ClauseId, ProofId, NO_PROOF, MTProof,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION, INF_SPLIT, INF_CASE_SPLIT,
    INF_SUBST, INF_RESOLVE, INF_REFL, INF_EQUALITY,
    sort_and_dedup_lits, merge_labels, rename_clause_apart, clause_subsumes,
)
from .kbo import kbo_compare, KBO_GREATER, select_maximal_literals
from .arith import (
    simplify_clause_arith, product_split_clause, equals_split_clause,
    square_split_clause, quotient_zero_split_clause,
)
from .rcf import RCFEngine, RCFStats, RCF_UNSAT, sturm_deduce_sf_bounds
from .waiting import WaitingQueue, clause_priority_weight
from .net import LiteralNet
from .rewrite import RewriteSet, UnitStore, is_def_expansion
from .split_stack import SplitStack, RestoredClause, labels_subset, labels_contains
from .refute import preflight_refute
from .axioms import AxiomDef, auto_include_axioms


comptime STATUS_PROVED: UInt8 = 0
comptime STATUS_EXHAUSTED: UInt8 = 1
comptime STATUS_LIMIT: UInt8 = 2
comptime STATUS_COUNTEREXAMPLE: UInt8 = 3


struct ProverConfig(Copyable, Movable):
    var max_given: Int
    var max_clauses: Int
    var max_alg_clause_syms: Int
    var rcf_rlimit: Int
    var rcf_tlimit_ms: Int
    var time_limit_ms: Int
    var axiom_tier: Int
    var max_split_depth: Int
    var use_splitting: Bool
    var use_algebraic_subsumption: Bool
    var use_preflight_refute: Bool
    var optimize_proof: Bool
    var trace: Bool

    def __init__(
        out self,
        max_given: Int = 500,
        max_clauses: Int = 4000,
        max_alg_clause_syms: Int = 120,
        rcf_rlimit: Int = 100_000,
        rcf_tlimit_ms: Int = 250,
        time_limit_ms: Int = 0,
        axiom_tier: Int = 0,
        max_split_depth: Int = 10,
        use_splitting: Bool = True,
        use_algebraic_subsumption: Bool = True,
        use_preflight_refute: Bool = True,
        optimize_proof: Bool = True,
        trace: Bool = False,
    ):
        self.max_given = max_given
        self.max_clauses = max_clauses
        self.max_alg_clause_syms = max_alg_clause_syms
        self.rcf_rlimit = rcf_rlimit
        self.rcf_tlimit_ms = rcf_tlimit_ms
        self.time_limit_ms = time_limit_ms
        self.axiom_tier = axiom_tier
        self.max_split_depth = max_split_depth
        self.use_splitting = use_splitting
        self.use_algebraic_subsumption = use_algebraic_subsumption
        self.use_preflight_refute = use_preflight_refute
        self.optimize_proof = optimize_proof
        self.trace = trace


struct ProveResult(Copyable, Movable):
    var status: UInt8
    var given_steps: Int
    var clauses_generated: Int
    var total_splits: Int
    var total_backtracks: Int
    var proof_root: ProofId
    var proof: MTProof
    var rcf_stats: RCFStats

    def __init__(
        out self,
        status: UInt8,
        given_steps: Int,
        clauses_generated: Int,
        total_splits: Int,
        total_backtracks: Int,
        proof_root: ProofId,
        var proof: MTProof,
        rcf_stats: RCFStats,
    ):
        self.status = status
        self.given_steps = given_steps
        self.clauses_generated = clauses_generated
        self.total_splits = total_splits
        self.total_backtracks = total_backtracks
        self.proof_root = proof_root
        self.proof = proof^
        self.rcf_stats = rcf_stats.copy()

    def __init__(out self, *, copy: Self):
        self.status = copy.status
        self.given_steps = copy.given_steps
        self.clauses_generated = copy.clauses_generated
        self.total_splits = copy.total_splits
        self.total_backtracks = copy.total_backtracks
        self.proof_root = copy.proof_root
        self.proof = copy.proof.copy()
        self.rcf_stats = copy.rcf_stats.copy()

    def is_proved(self) -> Bool:
        return self.status == STATUS_PROVED

    def is_counterexample(self) -> Bool:
        return self.status == STATUS_COUNTEREXAMPLE


def _replace_subterm(mut arena: TermArena, root: TermId, target: TermId, repl: TermId) -> TermId:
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


def _collect_nonvar_subterms(arena: TermArena, root: TermId) -> List[TermId]:
    """Iterative collection of all distinct non-variable subterms of `root`."""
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
            for i in range(Int(arena.nodes[Int(cur)].arity)):
                stack.append(arena.arg_pool[start + i])
    return out^


def _has_positive_max_eq(arena: TermArena, cl: Clause) -> Bool:
    var sel = select_maximal_literals(arena, cl.lits)
    for i in range(len(sel)):
        ref lit = cl.lits[sel[i]]
        if not lit.negated and arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_EQ:
            return True
    return False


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
    var next_clause_id: ClauseId
    var clauses_generated: Int
    var given_steps: Int
    var _step_emitted: Int
    var start_ns: Int
    var limit_ns: Int

    def __init__(out self, config: ProverConfig = ProverConfig()):
        self.config = config.copy()
        self.rcf = RCFEngine(rlimit=config.rcf_rlimit, tlimit_ms=config.rcf_tlimit_ms)
        self.proof = MTProof()
        self.splits = SplitStack(max_depth=config.max_split_depth)
        self.active = List[Clause]()
        self.lit_net = LiteralNet()
        self.eq_active = List[Int]()
        self.rewrites = RewriteSet()
        self.units = UnitStore()
        var mw = 0.0 if config.max_alg_clause_syms >= 500 else 5000.0
        self.waiting = WaitingQueue(max_weight=mw)
        self.alg_clauses = List[List[Literal]]()
        self.alg_proof_ids = List[ProofId]()
        self.alg_labels = List[List[Int32]]()
        self.univ_alg_clauses = List[List[Literal]]()
        self.univ_alg_pids = List[ProofId]()
        self.univ_alg_labels = List[List[Int32]]()
        self.seen_labels = Dict[String, List[Int32]]()
        self.next_clause_id = 0
        self.clauses_generated = 0
        self.given_steps = 0
        self._step_emitted = 0
        self.start_ns = 0
        self.limit_ns = config.time_limit_ms * 1_000_000 if config.time_limit_ms > 0 else 0

    def _next_step_dist(mut self, base_dist: Float64) -> Float64:
        """MetiTarski 2.4 `Resolution.sml:463`: `currentClauseDistance + ((k + 1) div 2)`."""
        self._step_emitted += 1
        return base_dist + Float64((self._step_emitted + 1) // 2)

    def _timed_out(self) -> Bool:
        if self.limit_ns <= 0:
            return False
        return Int(perf_counter_ns() - self.start_ns) >= self.limit_ns

    def _refutation_tlimit_ms(self) -> Int:
        """Timeout for full `alg_clauses` refutation: generous up to 2.5s (clamped to remaining budget)."""
        var target = self.config.rcf_tlimit_ms if self.config.rcf_tlimit_ms > 2500 else 2500
        if self.limit_ns > 0:
            var rem_ms = (self.limit_ns - Int(perf_counter_ns() - self.start_ns)) // 1_000_000
            if rem_ms < 50:
                return 50
            if rem_ms < target:
                return rem_ms
        return target

    def _union_alg_labels(self) -> List[Int32]:
        var out = List[Int32]()
        for i in range(len(self.alg_labels)):
            if len(self.alg_labels[i]) > 0:
                out = merge_labels(out, self.alg_labels[i])
        return out^

    def _purge_deleted_clauses(mut self, arena: TermArena) raises:
        """Remove all clauses carrying deleted split levels from `active`, `alg_*`, `rewrites`, `units`."""
        var new_active = List[Clause](capacity=len(self.active))
        self.lit_net.clear()
        self.eq_active.clear()
        for i in range(len(self.active)):
            if not self.splits.is_deleted(self.active[i].labels):
                var idx = len(new_active)
                var cl = self.active[i].copy()
                self.lit_net.insert_clause(arena, idx, cl)
                if _has_positive_max_eq(arena, cl):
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

    def _demodulate_clause(
        mut self,
        mut arena: TermArena,
        mut lits: List[Literal],
        labels: List[Int32],
        mut pid: ProofId,
        skip_pid: ProofId,
        poly_def_only: Bool = False,
    ) raises -> Bool:
        """Eager ordered unit rewriting (`Rewrite.sml`): returns `False` if simplified to tautology."""
        if len(self.rewrites.rules) == 0 or len(lits) == 0:
            return True
        for _ in range(24):
            var step = self.rewrites.rewrite_one_step(arena, lits, labels, skip_pid, poly_def_only=poly_def_only)
            if not step:
                break
            var st = step.take()
            if poly_def_only:
                var cleaned = sort_and_dedup_lits(st[0].copy())
                if cleaned[1]:
                    return False
                lits = cleaned[0].copy()
            else:
                var simp = simplify_clause_arith(arena, st[0])
                if not simp:
                    return False
                lits = simp.take()
            var rp: List[ProofId] = [st[1], pid]
            pid = self.proof.record(INF_EQUALITY, lits, rp^, "demod")
            if len(lits) == 0:
                break
        return True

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
    ) raises -> Optional[Tuple[ProofId, List[Int32]]]:
        """Simplify, demodulate, unit-reduce, RCF-delete, deduplicate, and enqueue a derived clause.

        Returns `Some((proof_id, labels))` if the empty clause is derived (caller handles
        `SplitStack` backtracking iteratively!).
        """
        if self.splits.is_deleted(labels):
            return None
        if rule != INF_AXIOM and rule != INF_ASSUME and self._timed_out():
            return None
        self.clauses_generated += 1
        var lits: List[Literal]
        if rule == INF_AXIOM:
            var cleaned = sort_and_dedup_lits(raw_lits^)
            if cleaned[1]:
                return None
            lits = cleaned[0].copy()
        else:
            var simp_opt = simplify_clause_arith(arena, raw_lits)
            if not simp_opt:
                return None
            lits = simp_opt.take()
        var pid = self.proof.record(rule, lits, parents^, note)

        if len(lits) == 0:
            return (pid, labels^)

        # Eager ordered unit rewriting / demodulation (`Rewrite.sml`), subset-label hygienic!
        # On `INF_AXIOM`, expand polynomial helper definitions (`j_14_*`, `j_15_*`) so KBO selects
        # the target special function (`j1(X)`) as maximal (`Bessel.ax`).
        if len(self.rewrites.rules) > 0:
            var rw_skip = skip_rewrite_pid if skip_rewrite_pid != NO_PROOF else pid
            if not self._demodulate_clause(arena, lits, labels, pid, rw_skip, poly_def_only=(rule == INF_AXIOM)):
                return None
            if len(lits) == 0:
                return (pid, labels^)

        # Ground & non-ground unit subsumption and unit literal deletion (`Units.sml`), subset-label hygienic!
        if rule != INF_AXIOM and len(self.units.entries) > 0:
            var ui = 0
            while ui < len(lits):
                var chk = self.units.check_literal(arena, lits[ui], labels)
                if chk[0] == 1:
                    return None
                if chk[0] == 2:
                    _ = lits.pop(ui)
                    var rp: List[ProofId] = [chk[1], pid]
                    pid = self.proof.record(INF_RESOLVE, lits, rp^, "unit_del")
                    if len(lits) == 0:
                        return (pid, labels^)
                else:
                    ui += 1

        # Algebraic literal deletion: Phase A uses ONLY subset-label `alg_clauses` (zero tainting!).
        if rule != INF_AXIOM and len(self.alg_clauses) > 0:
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
                var del_a = self.rcf.algebraic_literal_deletion(arena, lits, sub_alg)
                lits = del_a[0].copy()
                if del_a[1]:
                    var dp = sub_pids.copy()
                    dp.append(pid)
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return (pid, labels^)

            # Phase B: if inside a SplitStack branch, also simplify with deeper `alg_clauses`,
            # saving the un-tainted lower-level clause so backtracking restores it!
            if has_deeper_alg and self.splits.depth() > 0 and not self._timed_out():
                var pre_lits = lits.copy()
                var pre_lbls = labels.copy()
                var pre_pid = pid
                var del_b = self.rcf.algebraic_literal_deletion(arena, lits, self.alg_clauses)
                if del_b[1]:
                    var alg_lbl = self._union_alg_labels()
                    var new_lbls = merge_labels(labels, alg_lbl)
                    var max_added: Int32 = 0
                    for li in range(len(new_lbls)):
                        if not labels_contains(pre_lbls, new_lbls[li]) and new_lbls[li] > max_added:
                            max_added = new_lbls[li]
                    if max_added > 0:
                        self.splits.save_clause_for_level(
                            max_added,
                            RestoredClause(pre_lits^, pre_lbls^, pre_pid, distance, is_sos),
                        )
                    lits = del_b[0].copy()
                    labels = new_lbls^
                    var dp = self.alg_proof_ids.copy()
                    dp.append(pid)
                    pid = self.proof.record(INF_DECISION, lits, dp^, "alg_lit_del")
                    if len(lits) == 0:
                        return (pid, labels^)

        var cid = self.next_clause_id
        self.next_clause_id += 1
        var cl = Clause(cid, lits^, labels^, is_sos, distance, pid, note)
        var key = cl.canonical_key()
        if key in self.seen_labels:
            ref prev_lbls = self.seen_labels[key]
            if not self.splits.is_deleted(prev_lbls) and labels_subset(prev_lbls, cl.labels):
                return None

        # Forward syntactic subsumption against active clauses (label-subset hygienic + fast length filter!).
        var cl_len = len(cl.lits)
        for i in range(len(self.active)):
            ref act = self.active[i]
            if len(act.lits) > cl_len:
                continue
            if not act.is_sos and len(act.lits) > 1:
                continue
            if labels_subset(act.labels, cl.labels) and clause_subsumes(arena, act, cl):
                return None

        # Respect `Waiting.maxweight` BEFORE marking seen or polluting `alg_clauses`!
        var bypass_mw = push_front or (rule == INF_AXIOM) or (rule == INF_ASSUME)
        if not bypass_mw and self.waiting.max_weight > 0.0 and clause_priority_weight(arena, cl) > self.waiting.max_weight:
            return None

        self.seen_labels[key] = cl.labels.copy()

        # Record unit clauses into `UnitStore` (ground & non-ground) and level-0 orientable
        # unit equalities into `RewriteSet` (matching `Active.sml:882`: never add split-level
        # equalities to `RewriteSet` so `equals_split` children are not self-demodulated!).
        if len(cl.lits) == 1:
            self.units.add(arena, cl.lits[0], pid, cl.labels)
            if len(cl.labels) == 0:
                _ = self.rewrites.add_unit_eq(arena, cl.lits[0], pid, cl.labels)

        # Record small ground algebraic clauses in `alg_clauses` and test immediate RCF refutation!
        if cl.is_algebraic(arena) and cl.symbol_count(arena) <= self.config.max_alg_clause_syms:
            self.alg_clauses.append(cl.lits.copy())
            self.alg_proof_ids.append(pid)
            self.alg_labels.append(cl.labels.copy())
            if self.rcf.check_sat(arena, self.alg_clauses, quick=False, tlimit_override_ms=self._refutation_tlimit_ms()) == RCF_UNSAT:
                var used_pids = List[ProofId]()
                var used_lbls = List[Int32]()
                if self.config.optimize_proof or self.splits.depth() > 0:
                    var core_idx = self.rcf.minimize_unsat_premises(arena, self.alg_clauses)
                    for k in range(len(core_idx)):
                        var ci = core_idx[k]
                        used_pids.append(self.alg_proof_ids[ci])
                        used_lbls = merge_labels(used_lbls, self.alg_labels[ci])
                else:
                    used_pids = self.alg_proof_ids.copy()
                    used_lbls = self._union_alg_labels()
                # If `cl` itself is at a lower split level than the contradiction, save it for restoration!
                var max_added: Int32 = 0
                for li in range(len(used_lbls)):
                    if not labels_contains(cl.labels, used_lbls[li]) and used_lbls[li] > max_added:
                        max_added = used_lbls[li]
                if max_added > 0:
                    self.splits.save_clause_for_level(
                        max_added,
                        RestoredClause(cl.lits.copy(), cl.labels.copy(), pid, distance, is_sos),
                    )
                var empty = List[Literal]()
                var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                return (ref_pid, used_lbls^)
        elif rule != INF_AXIOM and cl.is_sos and not cl.is_ground(arena):
            # Existential conjecture (`? [X] : F` or `! [Y] : ? [X] : F`): single + multi-clause quantified `NRA`!
            if self.rcf.is_univ_poly_clause(arena, cl.lits):
                if self.rcf.check_univ_clause_false(arena, cl.lits, self.alg_clauses):
                    var used_pids = self.alg_proof_ids.copy()
                    used_pids.append(pid)
                    var used_lbls = merge_labels(cl.labels, self._union_alg_labels())
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
                    return (ref_pid, used_lbls^)
                if len(self.univ_alg_clauses) < 12 and cl.symbol_count(arena) <= self.config.max_alg_clause_syms:
                    self.univ_alg_clauses.append(cl.lits.copy())
                    self.univ_alg_pids.append(pid)
                    self.univ_alg_labels.append(cl.labels.copy())
                    if len(self.univ_alg_clauses) >= 2 and self.rcf.check_univ_clauses_false(arena, self.univ_alg_clauses, self.alg_clauses):
                        var used_pids = self.alg_proof_ids.copy()
                        var used_lbls = self._union_alg_labels()
                        for uk in range(len(self.univ_alg_pids)):
                            used_pids.append(self.univ_alg_pids[uk])
                            used_lbls = merge_labels(used_lbls, self.univ_alg_labels[uk])
                        var empty = List[Literal]()
                        var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_univ_contradiction")
                        return (ref_pid, used_lbls^)

        if push_front:
            self.waiting.push_front(cl^)
        else:
            self.waiting.push(arena, cl^, bypass_max_weight=(rule == INF_AXIOM or rule == INF_ASSUME))
        return None

    def _has_alg_pid(self, pid: ProofId) -> Bool:
        for i in range(len(self.alg_proof_ids)):
            if self.alg_proof_ids[i] == pid:
                return True
        return False

    def _resolve_contradiction_loop(
        mut self,
        mut arena: TermArena,
        empty_pid: ProofId,
        var empty_labels: List[Int32],
    ) raises -> Optional[ProofId]:
        """Iteratively unwind `SplitStack` on contradiction; returns `Some(root_pid)` iff globally proved."""
        var pending: Optional[Tuple[ProofId, List[Int32]]] = (empty_pid, empty_labels^)
        while pending:
            var cur = pending.take()
            var cur_pid = cur[0]
            var cur_lbls = cur[1].copy()
            var bt = self.splits.handle_empty_clause(cur_lbls)
            if bt.globally_proved:
                return cur_pid
            self._purge_deleted_clauses(arena)
            # Re-enqueue still-valid parent/saved clauses AND re-register restored algebraic/unit clauses!
            var restored_alg = False
            for ri in range(len(bt.restored_parents)):
                ref rp = bt.restored_parents[ri]
                if not self.splits.is_deleted(rp.labels):
                    var rcid = self.next_clause_id
                    self.next_clause_id += 1
                    var rcl = Clause(rcid, rp.lits.copy(), rp.labels.copy(), rp.is_sos, rp.distance, rp.proof_id, "restored")
                    if len(rcl.lits) == 1:
                        self.units.add(arena, rcl.lits[0], rcl.proof_id, rcl.labels)
                        if len(rcl.labels) == 0:
                            _ = self.rewrites.add_unit_eq(arena, rcl.lits[0], rcl.proof_id, rcl.labels)
                    if (rcl.is_algebraic(arena) and rcl.symbol_count(arena) <= self.config.max_alg_clause_syms
                            and not self._has_alg_pid(rcl.proof_id)):
                        self.alg_clauses.append(rcl.lits.copy())
                        self.alg_proof_ids.append(rcl.proof_id)
                        self.alg_labels.append(rcl.labels.copy())
                        restored_alg = True
                    self.waiting.push(arena, rcl^, bypass_max_weight=True)
            if restored_alg and self.rcf.check_sat(arena, self.alg_clauses, quick=False, tlimit_override_ms=self._refutation_tlimit_ms()) == RCF_UNSAT:
                var core_idx = self.rcf.minimize_unsat_premises(arena, self.alg_clauses)
                var used_pids = List[ProofId]()
                var used_lbls = List[Int32]()
                for k in range(len(core_idx)):
                    var ci = core_idx[k]
                    used_pids.append(self.alg_proof_ids[ci])
                    used_lbls = merge_labels(used_lbls, self.alg_labels[ci])
                var empty = List[Literal]()
                var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                pending = (ref_pid, used_lbls^)
                continue
            var parents: List[ProofId] = [bt.parent_proof_id, cur_pid]
            if case .Some(neg_left) = bt.learned_neg_left:
                var learn_lits: List[Literal] = [neg_left]
                var e1 = self._admit_clause(
                    arena, learn_lits^, bt.new_labels.copy(), bt.is_sos,
                    bt.distance, INF_CASE_SPLIT, parents.copy(), "split_learn", push_front=True,
                )
                if e1:
                    pending = e1.take()
                    continue
            var e2 = self._admit_clause(
                arena, bt.new_right_lits.copy(), bt.new_labels.copy(), bt.is_sos,
                bt.distance, INF_CASE_SPLIT, parents^, "split_right", push_front=True,
            )
            if e2:
                pending = e2.take()
                continue
        return None

    def _resolve_pair(
        mut self,
        mut arena: TermArena,
        given: Clause,
        partner: Clause,
    ) raises -> Optional[ProofId]:
        """Binary resolution on unsigned KBO-maximal literals of `given` and `partner`."""
        var g_lits = given.lits.copy()
        var p_lits = rename_clause_apart(arena, partner)
        var g_sel = select_maximal_literals(arena, g_lits)
        var p_sel = select_maximal_literals(arena, p_lits)
        var base_dist = given.distance if given.distance > partner.distance else partner.distance
        var sos = given.is_sos or partner.is_sos
        var lbls = merge_labels(given.labels, partner.labels)
        if self.splits.is_deleted(lbls):
            return None

        for gi in range(len(g_sel)):
            var idx_g = g_sel[gi]
            ref lg = g_lits[idx_g]
            for pi in range(len(p_sel)):
                var idx_p = p_sel[pi]
                ref lp = p_lits[idx_p]
                if lg.negated == lp.negated:
                    continue
                if arena.nodes[Int(lg.atom)].sym != arena.nodes[Int(lp.atom)].sym:
                    continue
                var subst = Subst()
                if not arena.unify(lg.atom, lp.atom, subst):
                    continue
                # MetiTarski `Clause.sml:180-183,379,384`: post-substitution KBO maximality check!
                # Ignore ground algebraic siblings unless the resolved literal itself is ground algebraic.
                var resolved_atom = arena.apply_subst(lg.atom, subst)
                var resolved_is_alg = Literal(False, resolved_atom).is_algebraic(arena)
                var order_ok = True
                if len(g_lits) > 1:
                    for k in range(len(g_lits)):
                        if k != idx_g:
                            var gk = arena.apply_subst(g_lits[k].atom, subst)
                            if not resolved_is_alg and Literal(False, gk).is_algebraic(arena):
                                continue
                            if kbo_compare(arena, gk, resolved_atom) == KBO_GREATER:
                                order_ok = False
                                break
                if order_ok and len(p_lits) > 1:
                    for k in range(len(p_lits)):
                        if k != idx_p:
                            var pk = arena.apply_subst(p_lits[k].atom, subst)
                            if not resolved_is_alg and Literal(False, pk).is_algebraic(arena):
                                continue
                            if kbo_compare(arena, pk, resolved_atom) == KBO_GREATER:
                                order_ok = False
                                break
                if not order_ok:
                    continue
                var resolvent = List[Literal](capacity=len(g_lits) + len(p_lits) - 2)
                for k in range(len(g_lits)):
                    if k != idx_g:
                        resolvent.append(Literal(g_lits[k].negated, arena.apply_subst(g_lits[k].atom, subst)))
                for k in range(len(p_lits)):
                    if k != idx_p:
                        resolvent.append(Literal(p_lits[k].negated, arena.apply_subst(p_lits[k].atom, subst)))
                var parents: List[ProofId] = [given.proof_id, partner.proof_id]
                var next_dist = self._next_step_dist(base_dist)
                var emp = self._admit_clause(
                    arena, resolvent^, lbls.copy(), sos, next_dist, INF_RESOLVE, parents^, "resolve"
                )
                if emp:
                    var ep = emp.take()
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if proved:
                        return proved
                    # Backtracking invalidated current `given` if its labels were deleted!
                    if self.splits.is_deleted(given.labels):
                        return None
        return None

    def _paramodulate_from_into(
        mut self,
        mut arena: TermArena,
        eq_cl: Clause,
        target_cl: Clause,
    ) raises -> Optional[ProofId]:
        """Paramodulate positive maximal equalities `s = t` from `eq_cl` into `target_cl`."""
        var lbls = merge_labels(eq_cl.labels, target_cl.labels)
        if self.splits.is_deleted(lbls):
            return None
        var e_lits = rename_clause_apart(arena, eq_cl)
        var e_sel = select_maximal_literals(arena, e_lits)
        var t_lits = target_cl.lits.copy()
        var t_sel = select_maximal_literals(arena, t_lits)
        var base_dist = eq_cl.distance if eq_cl.distance > target_cl.distance else target_cl.distance
        var sos = eq_cl.is_sos or target_cl.is_sos

        for ei in range(len(e_sel)):
            var idx_e = e_sel[ei]
            ref le = e_lits[idx_e]
            if le.negated or not arena.is_app(le.atom) or arena.nodes[Int(le.atom)].sym != SYM_EQ:
                continue
            var lhs = arena.arg(le.atom, 0)
            var rhs = arena.arg(le.atom, 1)
            var dirs = List[Tuple[TermId, TermId]]()
            if is_def_expansion(arena, lhs, rhs):
                dirs.append((lhs, rhs))
            elif is_def_expansion(arena, rhs, lhs):
                dirs.append((rhs, lhs))
            else:
                var cmp = kbo_compare(arena, lhs, rhs)
                if cmp == KBO_GREATER:
                    dirs.append((lhs, rhs))
                elif cmp == -1:
                    dirs.append((rhs, lhs))
                else:
                    dirs.append((lhs, rhs))
                    dirs.append((rhs, lhs))

            for d_idx in range(len(dirs)):
                var from_t = dirs[d_idx][0]
                var to_t = dirs[d_idx][1]
                if arena.is_var(from_t):
                    continue
                for ti in range(len(t_sel)):
                    var idx_t = t_sel[ti]
                    var subterms = _collect_nonvar_subterms(arena, t_lits[idx_t].atom)
                    for si in range(len(subterms)):
                        var sub = subterms[si]
                        if arena.nodes[Int(sub)].sym != arena.nodes[Int(from_t)].sym:
                            continue
                        var subst = Subst()
                        if not arena.unify(from_t, sub, subst):
                            continue
                        var replaced_atom = _replace_subterm(
                            arena,
                            arena.apply_subst(t_lits[idx_t].atom, subst),
                            arena.apply_subst(sub, subst),
                            arena.apply_subst(to_t, subst),
                        )
                        var out = List[Literal](capacity=len(e_lits) + len(t_lits) - 1)
                        out.append(Literal(t_lits[idx_t].negated, replaced_atom))
                        for k in range(len(t_lits)):
                            if k != idx_t:
                                out.append(Literal(t_lits[k].negated, arena.apply_subst(t_lits[k].atom, subst)))
                        for k in range(len(e_lits)):
                            if k != idx_e:
                                out.append(Literal(e_lits[k].negated, arena.apply_subst(e_lits[k].atom, subst)))
                        var parents: List[ProofId] = [eq_cl.proof_id, target_cl.proof_id]
                        var next_dist = self._next_step_dist(base_dist)
                        var emp = self._admit_clause(
                            arena, out^, lbls.copy(), sos, next_dist, INF_EQUALITY, parents^, "paramod"
                        )
                        if emp:
                            var ep = emp.take()
                            var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                            if proved:
                                return proved
                            if self.splits.is_deleted(eq_cl.labels) or self.splits.is_deleted(target_cl.labels):
                                return None
        return None

    def _factor_clause(
        mut self,
        mut arena: TermArena,
        given: Clause,
    ) raises -> Optional[ProofId]:
        """Ordered binary factoring (`Clause.sml:factor`): unify pairs of same-sign maximal literals."""
        if len(given.lits) < 2:
            return None
        var sel = select_maximal_literals(arena, given.lits)
        for si in range(len(sel)):
            var i = sel[si]
            ref li = given.lits[i]
            if not arena.is_app(li.atom):
                continue
            for j in range(len(given.lits)):
                if j == i:
                    continue
                ref lj = given.lits[j]
                if li.negated != lj.negated or not arena.is_app(lj.atom):
                    continue
                if arena.nodes[Int(li.atom)].sym != arena.nodes[Int(lj.atom)].sym:
                    continue
                var subst = Subst()
                if not arena.unify(li.atom, lj.atom, subst):
                    continue
                if subst.is_empty():
                    continue
                var out = List[Literal](capacity=len(given.lits) - 1)
                for k in range(len(given.lits)):
                    if k != j:
                        out.append(Literal(given.lits[k].negated, arena.apply_subst(given.lits[k].atom, subst)))
                var parents: List[ProofId] = [given.proof_id]
                var emp = self._admit_clause(
                    arena, out^, given.labels.copy(), given.is_sos,
                    given.distance + 1.0, INF_SUBST, parents^, "factor"
                )
                if emp:
                    var ep = emp.take()
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if proved:
                        return proved
                    if self.splits.is_deleted(given.labels):
                        return None
        return None

    def _reflexivity_resolve(
        mut self,
        mut arena: TermArena,
        given: Clause,
    ) raises -> Optional[ProofId]:
        """Reflexivity resolution: eliminate `~(t = u)` when `t` and `u` unify (`Clause.sml`)."""
        var sel = select_maximal_literals(arena, given.lits)
        for si in range(len(sel)):
            var idx = sel[si]
            ref lit = given.lits[idx]
            if not lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
                continue
            var lhs = arena.arg(lit.atom, 0)
            var rhs = arena.arg(lit.atom, 1)
            var subst = Subst()
            if not arena.unify(lhs, rhs, subst):
                continue
            var out = List[Literal](capacity=len(given.lits) - 1)
            for k in range(len(given.lits)):
                if k != idx:
                    out.append(Literal(given.lits[k].negated, arena.apply_subst(given.lits[k].atom, subst)))
            var parents: List[ProofId] = [given.proof_id]
            var emp = self._admit_clause(
                arena, out^, given.labels.copy(), given.is_sos,
                given.distance + 1.0, INF_REFL, parents^, "refl_resolve"
            )
            if emp:
                var ep = emp.take()
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if proved:
                    return proved
                if self.splits.is_deleted(given.labels):
                    return None
        return None

    def _is_special_split_lit(self, arena: TermArena, lit: Literal) -> Bool:
        """MetiTarski 2.4 `Active.sml:330` `isSpecialLit` + MT-G5 special-function `=` guard."""
        if not arena.is_app(lit.atom):
            return False
        var sym = arena.nodes[Int(lit.atom)].sym
        return (sym == SYM_LE or sym == SYM_EQ) and arena.has_special(lit.atom)

    def _count_non_alg_lits(self, arena: TermArena, lits: List[Literal]) -> Int:
        var c = 0
        for i in range(len(lits)):
            if self._is_special_split_lit(arena, lits[i]):
                c += 1
        return c

    def _pick_split_literal(self, arena: TermArena, lits: List[Literal]) -> Int:
        """MetiTarski `Active.sml:356` split selection: pick the KBO-smallest special-function `<=` literal."""
        var best = -1
        for i in range(len(lits)):
            if not self._is_special_split_lit(arena, lits[i]):
                continue
            if best < 0:
                best = i
            else:
                var cmp = kbo_compare(arena, lits[best].atom, lits[i].atom)
                if cmp == KBO_GREATER:
                    best = i
                elif cmp != -1 and Int(arena.nodes[Int(lits[i].atom)].size) < Int(arena.nodes[Int(lits[best].atom)].size):
                    best = i
        return best if best >= 0 else 0

    def _make_result(self, status: UInt8, root: ProofId) -> ProveResult:
        return ProveResult(
            status,
            self.given_steps,
            self.clauses_generated,
            self.splits.total_splits,
            self.splits.total_backtracks,
            root,
            self.proof.copy(),
            self.rcf.stats,
        )

    def prove(
        mut self,
        mut arena: TermArena,
        negated_goal_clauses: List[List[Literal]],
        use_auto_axioms: Bool = True,
        extra_axioms: List[AxiomDef] = List[AxiomDef](),
    ) raises -> ProveResult:
        """Refute `negated_goal_clauses` together with auto-included special-function bound axioms."""
        # 0. Pre-flight counterexample refutation (Gate MT-G4).
        self.start_ns = perf_counter_ns()
        self.limit_ns = self.config.time_limit_ms * 1_000_000 if self.config.time_limit_ms > 0 else 0
        if self.config.use_preflight_refute:
            var cex = preflight_refute(arena, negated_goal_clauses)
            if cex:
                return self._make_result(STATUS_COUNTEREXAMPLE, NO_PROOF)

        # 1. Admit negated conjecture clauses (SOS = True, initial distance = 2.5 per `Thm.sml:49`).
        for i in range(len(negated_goal_clauses)):
            var empty_p = List[ProofId]()
            var empty_l = List[Int32]()
            var emp = self._admit_clause(
                arena, negated_goal_clauses[i].copy(), empty_l^, True, 2.5, INF_ASSUME, empty_p^, String("goal_", i)
            )
            if emp:
                var ep = emp.take()
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if case .Some(pid) = proved:
                    return self._make_result(STATUS_PROVED, pid)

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
            if emp:
                var ep = emp.take()
                var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                if case .Some(pid) = proved:
                    return self._make_result(STATUS_PROVED, pid)

        # 3. Main iterative given-clause loop with `LiteralNet` + `SplitStack`.
        var last_retry_unknowns = 0
        while not self.waiting.is_empty():
            if self.given_steps >= self.config.max_given or self.clauses_generated >= self.config.max_clauses:
                return self._make_result(STATUS_LIMIT, NO_PROOF)
            if self._timed_out():
                return self._make_result(STATUS_LIMIT, NO_PROOF)

            var given_opt = self.waiting.pop()
            if not given_opt:
                break
            var given = given_opt.take()
            # Lazy deleted-split filtering!
            if self.splits.is_deleted(given.labels):
                continue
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
                if case .Some(pid) = proved:
                    return self._make_result(STATUS_PROVED, pid)
                continue

            self._step_emitted = 0

            # MetiTarski `Resolution.sml:221-235, 305` `checkAlgebraicClause`:
            # Test EVERY popped ground algebraic clause (even if `symbol_count > max_alg_clause_syms`!)
            # against `self.alg_clauses` for immediate RCF refutation without bloating `self.alg_clauses`!
            if (given.is_algebraic(arena) and not self._has_alg_pid(given.proof_id)
                    and not self._timed_out()):
                var chk_cls = self.alg_clauses.copy()
                chk_cls.append(given.lits.copy())
                if self.rcf.check_sat(arena, chk_cls, quick=False, tlimit_override_ms=self._refutation_tlimit_ms()) == RCF_UNSAT:
                    var chk_pids = self.alg_proof_ids.copy()
                    chk_pids.append(given.proof_id)
                    var chk_lbls = self.alg_labels.copy()
                    chk_lbls.append(given.labels.copy())
                    var used_pids = List[ProofId]()
                    var used_lbls = List[Int32]()
                    if self.config.optimize_proof or self.splits.depth() > 0:
                        var core_idx = self.rcf.minimize_unsat_premises(arena, chk_cls)
                        for k in range(len(core_idx)):
                            var ci = core_idx[k]
                            used_pids.append(chk_pids[ci])
                            used_lbls = merge_labels(used_lbls, chk_lbls[ci])
                    else:
                        used_pids = chk_pids^
                        used_lbls = merge_labels(given.labels, self._union_alg_labels())
                    var max_added: Int32 = 0
                    for li in range(len(used_lbls)):
                        if not labels_contains(given.labels, used_lbls[li]) and used_lbls[li] > max_added:
                            max_added = used_lbls[li]
                    if max_added > 0:
                        self.splits.save_clause_for_level(
                            max_added,
                            RestoredClause(given.lits.copy(), given.labels.copy(), given.proof_id, given.distance, given.is_sos),
                        )
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                    var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                    if case .Some(pid) = proved:
                        return self._make_result(STATUS_PROVED, pid)
                    continue

            # Lazy algebraic subsumption on popped `given` (`Resolution.sml:354` `clause_is_new`):
            # avoids wasteful Z3 calls on generated clauses that are never popped!
            if (self.config.use_algebraic_subsumption and given.is_sos
                    and not given.origin_name.startswith("goal_")
                    and len(self.alg_clauses) > 0 and not self._timed_out()):
                var sub_alg_g = List[List[Literal]]()
                for ak in range(len(self.alg_clauses)):
                    if self.alg_proof_ids[ak] != given.proof_id and labels_subset(self.alg_labels[ak], given.labels):
                        sub_alg_g.append(self.alg_clauses[ak].copy())
                if len(sub_alg_g) > 0 and self.rcf.algebraic_subsumption(arena, given.lits, sub_alg_g):
                    continue

            # Eager in-place demodulation of popped `given` against rules added after `given` was enqueued!
            if given.is_sos and given.origin_name != "equals_split" and len(self.rewrites.rules) > 0:
                var pre_pid = given.proof_id
                if not self._demodulate_clause(arena, given.lits, given.labels, given.proof_id, given.proof_id):
                    continue
                if given.is_empty():
                    var proved = self._resolve_contradiction_loop(arena, given.proof_id, given.labels.copy())
                    if case .Some(pid) = proved:
                        return self._make_result(STATUS_PROVED, pid)
                    continue
                if given.proof_id != pre_pid:
                    var dkey = given.canonical_key()
                    if dkey in self.seen_labels:
                        ref prev_lbls = self.seen_labels[dkey]
                        if not self.splits.is_deleted(prev_lbls) and labels_subset(prev_lbls, given.labels):
                            continue
                    self.seen_labels[dkey] = given.labels.copy()
                    if len(given.lits) == 1:
                        self.units.add(arena, given.lits[0], given.proof_id, given.labels)
                        if len(given.labels) == 0:
                            _ = self.rewrites.add_unit_eq(arena, given.lits[0], given.proof_id, given.labels)
                    if (given.is_algebraic(arena) and given.symbol_count(arena) <= self.config.max_alg_clause_syms
                            and not self._has_alg_pid(given.proof_id)):
                        self.alg_clauses.append(given.lits.copy())
                        self.alg_proof_ids.append(given.proof_id)
                        self.alg_labels.append(given.labels.copy())
                        if self.rcf.check_sat(arena, self.alg_clauses, quick=False, tlimit_override_ms=self._refutation_tlimit_ms()) == RCF_UNSAT:
                            var core_idx = self.rcf.minimize_unsat_premises(arena, self.alg_clauses)
                            var used_pids = List[ProofId]()
                            var used_lbls = List[Int32]()
                            for k in range(len(core_idx)):
                                var ci = core_idx[k]
                                used_pids.append(self.alg_proof_ids[ci])
                                used_lbls = merge_labels(used_lbls, self.alg_labels[ci])
                            var empty = List[Literal]()
                            var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                            var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                            if case .Some(pid) = proved:
                                return self._make_result(STATUS_PROVED, pid)
                            continue

            # MetiTarski `Active.sml:365` ground case-splitting (`SplitStack`):
            # only split ground clauses containing >= 2 non-algebraic literals!
            if (self.config.use_splitting and self.splits.can_split()
                    and len(given.lits) >= 2 and given.is_ground(arena)
                    and self._count_non_alg_lits(arena, given.lits) >= 2):
                var pick = self._pick_split_literal(arena, given.lits)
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
                    )
                    var left_unit: List[Literal] = [left_lit]
                    var parents: List[ProofId] = [given.proof_id]
                    var emp = self._admit_clause(
                        arena, left_unit^, pushed[1].copy(), given.is_sos,
                        given.distance, INF_CASE_SPLIT, parents^, "split_left", push_front=True,
                    )
                    if emp:
                        var ep = emp.take()
                        var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)
                    continue

            # Move `given` into `active` and index in `lit_net` / `eq_active`.
            var act_idx = len(self.active)
            self.active.append(given.copy())
            self.lit_net.insert_clause(arena, act_idx, given)
            var given_has_eq = _has_positive_max_eq(arena, given)
            if given_has_eq:
                self.eq_active.append(act_idx)

            # Product sign-splitting on `given` if applicable.
            var splits = product_split_clause(arena, given.lits)
            for si in range(len(splits)):
                var parents: List[ProofId] = [given.proof_id]
                var s_dist = self._next_step_dist(given.distance)
                var emp = self._admit_clause(
                    arena, splits[si].copy(), given.labels.copy(), given.is_sos,
                    s_dist, INF_SPLIT, parents^, "product_split"
                )
                if emp:
                    var ep = emp.take()
                    var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                    if case .Some(pid) = proved:
                        return self._make_result(STATUS_PROVED, pid)
                    if self.splits.is_deleted(given.labels):
                        break
            if self.splits.is_deleted(given.labels):
                continue

            # Ground pure-polynomial quotient sign-splitting (`num/den <= 0` -> `num<=0|den<=0`, `0<=num|0<=den`).
            if given.is_sos:
                var q_splits = quotient_zero_split_clause(arena, given.lits)
                for si in range(len(q_splits)):
                    var parents: List[ProofId] = [given.proof_id]
                    var q_dist = self._next_step_dist(given.distance)
                    var emp = self._admit_clause(
                        arena, q_splits[si].copy(), given.labels.copy(), given.is_sos,
                        q_dist, INF_SPLIT, parents^, "quotient_split",
                    )
                    if emp:
                        var ep = emp.take()
                        var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)
                        if self.splits.is_deleted(given.labels):
                            break
                if self.splits.is_deleted(given.labels):
                    continue

            # Equality splitting (`t = u | C` -> `t <= u | C`, `u <= t | C`) from MetiTarski `Active.sml`.
            if given.is_sos:
                var eq_splits = equals_split_clause(arena, given.lits)
                for si in range(len(eq_splits)):
                    var parents: List[ProofId] = [given.proof_id]
                    var e_dist = self._next_step_dist(given.distance)
                    var emp = self._admit_clause(
                        arena, eq_splits[si].copy(), given.labels.copy(), given.is_sos,
                        e_dist, INF_SPLIT, parents^, "equals_split",
                        skip_rewrite_pid=given.proof_id,
                    )
                    if emp:
                        var ep = emp.take()
                        var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)
                        if self.splits.is_deleted(given.labels):
                            break
                if self.splits.is_deleted(given.labels):
                    continue

                # Square/product-zero splitting (`t^2 = 0`, `t^2 * u <= 0`, `t * u = 0`) from MetiTarski `Active.sml`.
                var sq_splits = square_split_clause(arena, given.lits)
                for si in range(len(sq_splits)):
                    var parents: List[ProofId] = [given.proof_id]
                    var sq_dist = self._next_step_dist(given.distance)
                    var emp = self._admit_clause(
                        arena, sq_splits[si].copy(), given.labels.copy(), given.is_sos,
                        sq_dist, INF_SPLIT, parents^, "square_split"
                    )
                    if emp:
                        var ep = emp.take()
                        var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)
                        if self.splits.is_deleted(given.labels):
                            break
                if self.splits.is_deleted(given.labels):
                    continue

            # Ordered binary factoring and reflexivity resolution (`Clause.sml`).
            var pf = self._factor_clause(arena, given)
            if case .Some(pid) = pf:
                return self._make_result(STATUS_PROVED, pid)
            if self.splits.is_deleted(given.labels):
                continue

            var pr = self._reflexivity_resolve(arena, given)
            if case .Some(pid) = pr:
                return self._make_result(STATUS_PROVED, pid)
            if self.splits.is_deleted(given.labels):
                continue

            # Exact Sturm nonlinear special-function bound deduction (e.g., nested `ln(2.79 + ln(X))`).
            if given.is_sos:
                var sf_bounds = sturm_deduce_sf_bounds(arena, given.lits)
                for bi in range(len(sf_bounds)):
                    var parents: List[ProofId] = [given.proof_id]
                    var emp = self._admit_clause(
                        arena, sf_bounds[bi].copy(), given.labels.copy(), given.is_sos,
                        given.distance + 0.5, INF_DECISION, parents^, "sturm_sf_bound",
                    )
                    if emp:
                        var ep = emp.take()
                        var proved = self._resolve_contradiction_loop(arena, ep[0], ep[1].copy())
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)
                        if self.splits.is_deleted(given.labels):
                            break
                if self.splits.is_deleted(given.labels):
                    continue

            # Indexed binary resolution via `LiteralNet` (snapshot partners so SplitStack backtracks never shift indices!).
            var cand_indices = self.lit_net.query_complementary(arena, given)
            var partners = List[Clause](capacity=len(cand_indices))
            for ci in range(len(cand_indices)):
                var ai = cand_indices[ci]
                if ai < len(self.active) and not self.splits.is_deleted(self.active[ai].labels):
                    partners.append(self.active[ai].copy())
            for ci in range(len(partners)):
                if self.clauses_generated >= self.config.max_clauses or self._timed_out():
                    return self._make_result(STATUS_LIMIT, NO_PROOF)
                var partner = partners[ci].copy()
                if self.splits.is_deleted(partner.labels):
                    continue
                if not given.is_sos and not partner.is_sos:
                    continue
                var proved = self._resolve_pair(arena, given, partner)
                if case .Some(pid) = proved:
                    return self._make_result(STATUS_PROVED, pid)
                if self.splits.is_deleted(given.labels):
                    break
            if self.splits.is_deleted(given.labels):
                continue

            # Paramodulation: active positive equations into `given` (snapshot equations!).
            var eq_partners = List[Clause](capacity=len(self.eq_active))
            for ei in range(len(self.eq_active)):
                var ai = self.eq_active[ei]
                if ai < len(self.active) and not self.splits.is_deleted(self.active[ai].labels):
                    eq_partners.append(self.active[ai].copy())
            for ei in range(len(eq_partners)):
                if self.clauses_generated >= self.config.max_clauses or self._timed_out():
                    return self._make_result(STATUS_LIMIT, NO_PROOF)
                var eq_cl = eq_partners[ei].copy()
                if self.splits.is_deleted(eq_cl.labels):
                    continue
                if not given.is_sos and not eq_cl.is_sos:
                    continue
                var p2 = self._paramodulate_from_into(arena, eq_cl, given)
                if case .Some(pid) = p2:
                    return self._make_result(STATUS_PROVED, pid)
                if self.splits.is_deleted(given.labels):
                    break
            if self.splits.is_deleted(given.labels):
                continue

            # Paramodulation: `given` (if positive equation) into active clauses (snapshot targets!).
            if given_has_eq:
                var targets = List[Clause](capacity=len(self.active))
                for ai in range(len(self.active)):
                    if not self.splits.is_deleted(self.active[ai].labels):
                        targets.append(self.active[ai].copy())
                for ai in range(len(targets)):
                    if self.clauses_generated >= self.config.max_clauses or self._timed_out():
                        return self._make_result(STATUS_LIMIT, NO_PROOF)
                    var target = targets[ai].copy()
                    if self.splits.is_deleted(target.labels):
                        continue
                    if not given.is_sos and not target.is_sos:
                        continue
                    var p1 = self._paramodulate_from_into(arena, given, target)
                    if case .Some(pid) = p1:
                        return self._make_result(STATUS_PROVED, pid)
                    if self.splits.is_deleted(given.labels):
                        break

            # If waiting queue emptied after prior Z3 timeouts (`smt_unknowns`), retry
            # `self.alg_clauses` once with remaining wall-clock budget (Original MetiTarski 2.4
            # runs Z3 without a short per-query cap).
            if (self.waiting.is_empty() and len(self.alg_clauses) > 0
                    and self.rcf.stats.smt_unknowns > last_retry_unknowns
                    and not self._timed_out()):
                var rem_ms = (
                    (self.limit_ns - Int(perf_counter_ns() - self.start_ns)) // 1_000_000
                    if self.limit_ns > 0 else self.config.rcf_tlimit_ms * 4
                )
                if rem_ms > self.config.rcf_tlimit_ms:
                    last_retry_unknowns = self.rcf.stats.smt_unknowns
                    var saved_tlim = self.rcf.tlimit_ms
                    self.rcf.tlimit_ms = rem_ms
                    self.rcf.clear_unknown_cache()
                    var retry_res = self.rcf.check_sat(arena, self.alg_clauses)
                    self.rcf.tlimit_ms = saved_tlim
                    if retry_res == RCF_UNSAT:
                        var core_idx = self.rcf.minimize_unsat_premises(arena, self.alg_clauses)
                        var used_pids = List[ProofId]()
                        var used_lbls = List[Int32]()
                        for k in range(len(core_idx)):
                            var ci = core_idx[k]
                            used_pids.append(self.alg_proof_ids[ci])
                            used_lbls = merge_labels(used_lbls, self.alg_labels[ci])
                        var empty = List[Literal]()
                        var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                        var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                        if case .Some(pid) = proved:
                            return self._make_result(STATUS_PROVED, pid)

        if (len(self.alg_clauses) > 0 and self.rcf.stats.smt_unknowns > last_retry_unknowns
                and not self._timed_out()):
            var rem_ms = (
                (self.limit_ns - Int(perf_counter_ns() - self.start_ns)) // 1_000_000
                if self.limit_ns > 0 else self.config.rcf_tlimit_ms * 4
            )
            if rem_ms > self.config.rcf_tlimit_ms:
                var saved_tlim = self.rcf.tlimit_ms
                self.rcf.tlimit_ms = rem_ms
                self.rcf.clear_unknown_cache()
                var retry_res = self.rcf.check_sat(arena, self.alg_clauses)
                self.rcf.tlimit_ms = saved_tlim
                if retry_res == RCF_UNSAT:
                    var core_idx = self.rcf.minimize_unsat_premises(arena, self.alg_clauses)
                    var used_pids = List[ProofId]()
                    var used_lbls = List[Int32]()
                    for k in range(len(core_idx)):
                        var ci = core_idx[k]
                        used_pids.append(self.alg_proof_ids[ci])
                        used_lbls = merge_labels(used_lbls, self.alg_labels[ci])
                    var empty = List[Literal]()
                    var ref_pid = self.proof.record(INF_DECISION, empty, used_pids^, "rcf_contradiction")
                    var proved = self._resolve_contradiction_loop(arena, ref_pid, used_lbls^)
                    if case .Some(pid) = proved:
                        return self._make_result(STATUS_PROVED, pid)

        return self._make_result(STATUS_EXHAUSTED, NO_PROOF)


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
            max_split_depth=6,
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
            max_split_depth=12,
            use_splitting=True,
            use_preflight_refute=False,  # already checked in stage 0
        )
    )
    return p1.prove(arena, negated_goal_clauses)
