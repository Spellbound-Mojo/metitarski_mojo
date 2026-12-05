"""Iterative backtracking case-splitting (`SplitStack`, ported from MetiTarski 2.4 `SplitStack.sml`).

Supports:
- Odd/even left/right split frames (`2k-1` left, `2k` right with `leaf_marker`)
- `enterRight`, `branchCondense` (pruning non-contributing left frames above nearest right frame),
  and `rightCollapse`
- Non-chronological backjumping when a refutation does not depend on the top split level
- `unforced_backtrack` when `waiting` empties inside an active split branch (`SplitStack.sml:1110`)
- Cross-level subsumption/simplification restoration via `(deleting_labels, RestoredClause)` tracking
- Right-branch strengthening (learning `~L1` when `L1` is refuted)
- Full `INF_CASE_SPLIT` provenance in `MTProof`
"""

from std.collections import Dict
from .clause import Literal, ProofId, NO_PROOF, MTProof, INF_CASE_SPLIT, merge_labels


def labels_contains(labels: List[Int32], lvl: Int32) -> Bool:
    for i in range(len(labels)):
        if labels[i] == lvl:
            return True
    return False


def labels_remove(labels: List[Int32], lvl: Int32) -> List[Int32]:
    var out = List[Int32](capacity=len(labels))
    for i in range(len(labels)):
        if labels[i] != lvl:
            out.append(labels[i])
    return out^


def labels_subset(sub: List[Int32], sup: List[Int32]) -> Bool:
    """True iff every split label in `sub` also appears in `sup` (both sorted ascending)."""
    var i = 0
    var j = 0
    while i < len(sub) and j < len(sup):
        if sub[i] == sup[j]:
            i += 1
            j += 1
        elif sub[i] > sup[j]:
            j += 1
        else:
            return False
    return i == len(sub)


def labels_has_deleted(labels: List[Int32], deleted: Dict[Int32, Bool]) -> Bool:
    for i in range(len(labels)):
        if labels[i] in deleted:
            return True
    return False


def empty_labels_better(cand: List[Int32], best: List[Int32]) -> Bool:
    """True iff empty-clause label list `cand` is strictly preferred over `best`.

    Compares maximum split level first (smaller max backjumps higher and avoids losing live
    shallow branches like `[1, 3]` to a deeper `[5]`), breaking ties by shorter length.
    Both lists are sorted ascending.
    """
    var mc: Int32 = cand[len(cand) - 1] if len(cand) > 0 else Int32(0)
    var mb: Int32 = best[len(best) - 1] if len(best) > 0 else Int32(0)
    if mc != mb:
        return mc < mb
    return len(cand) < len(best)


def is_left_level(lvl: Int32) -> Bool:
    """MetiTarski `SplitStack.sml:897`: left split levels are positive odd integers."""
    return lvl > 0 and (lvl % 2) == 1


def is_right_level(lvl: Int32) -> Bool:
    """MetiTarski `SplitStack.sml:898`: right split levels are positive even integers."""
    return lvl > 0 and (lvl % 2) == 0


struct RestoredClause(Copyable, Movable):
    """A valid clause popped during backjumping or deleted by a deeper split level to restore to `waiting`."""

    var lits: List[Literal]
    var labels: List[Int32]
    var proof_id: ProofId
    var distance: Float64
    var is_sos: Bool
    var origin_name: String

    def __init__(
        out self,
        var lits: List[Literal],
        var labels: List[Int32],
        proof_id: ProofId,
        distance: Float64,
        is_sos: Bool,
        origin_name: String = "",
    ):
        self.lits = lits^
        self.labels = labels^
        self.proof_id = proof_id
        self.distance = distance
        self.is_sos = is_sos
        self.origin_name = origin_name

    def __init__(out self, *, copy: Self):
        self.lits = copy.lits.copy()
        self.labels = copy.labels.copy()
        self.proof_id = copy.proof_id
        self.distance = copy.distance
        self.is_sos = copy.is_sos
        self.origin_name = copy.origin_name


struct DeletedClauseEntry(Copyable, Movable):
    """A lower-level clause deleted/simplified by a clause carrying `deleting_labels` (`SplitStack.sml:647`)."""

    var deleting_labels: List[Int32]
    var clause: RestoredClause

    def __init__(out self, var deleting_labels: List[Int32], var clause: RestoredClause):
        self.deleting_labels = deleting_labels^
        self.clause = clause^

    def __init__(out self, *, copy: Self):
        self.deleting_labels = copy.deleting_labels.copy()
        self.clause = copy.clause.copy()


struct SplitFrame(Copyable, Movable):
    """One active case-split frame on `SplitStack` (odd = left branch, even = right branch)."""

    var level: Int32
    var is_right: Bool
    var left_lit: Literal
    var right_lits: List[Literal]
    var parent_lits: List[Literal]
    var parent_labels: List[Int32]
    var parent_proof_id: ProofId
    var parent_distance: Float64
    var parent_is_sos: Bool
    var parent_origin_name: String
    var leaf_marker_proof_id: ProofId
    var leaf_marker_labels: List[Int32]

    def __init__(
        out self,
        level: Int32,
        left_lit: Literal,
        var right_lits: List[Literal],
        var parent_lits: List[Literal],
        var parent_labels: List[Int32],
        parent_proof_id: ProofId,
        parent_distance: Float64,
        parent_is_sos: Bool,
        is_right: Bool = False,
        leaf_marker_proof_id: ProofId = NO_PROOF,
        var leaf_marker_labels: List[Int32] = List[Int32](),
        parent_origin_name: String = "",
    ):
        self.level = level
        self.is_right = is_right
        self.left_lit = left_lit
        self.right_lits = right_lits^
        self.parent_lits = parent_lits^
        self.parent_labels = parent_labels^
        self.parent_proof_id = parent_proof_id
        self.parent_distance = parent_distance
        self.parent_is_sos = parent_is_sos
        self.parent_origin_name = parent_origin_name
        self.leaf_marker_proof_id = leaf_marker_proof_id
        self.leaf_marker_labels = leaf_marker_labels^

    def __init__(out self, *, copy: Self):
        self.level = copy.level
        self.is_right = copy.is_right
        self.left_lit = copy.left_lit
        self.right_lits = copy.right_lits.copy()
        self.parent_lits = copy.parent_lits.copy()
        self.parent_labels = copy.parent_labels.copy()
        self.parent_proof_id = copy.parent_proof_id
        self.parent_distance = copy.parent_distance
        self.parent_is_sos = copy.parent_is_sos
        self.parent_origin_name = copy.parent_origin_name
        self.leaf_marker_proof_id = copy.leaf_marker_proof_id
        self.leaf_marker_labels = copy.leaf_marker_labels.copy()


struct BacktrackResult(Copyable, Movable):
    """Result of handling a derived empty clause against `SplitStack`."""

    var globally_proved: Bool
    var new_right_lits: List[Literal]
    var learned_neg_left: Optional[Literal]
    var new_labels: List[Int32]
    var learn_labels: List[Int32]
    var parent_proof_id: ProofId
    var distance: Float64
    var is_sos: Bool
    var deleted_levels: List[Int32]
    var restored_parents: List[RestoredClause]
    var merged_empty_pid: ProofId

    def __init__(
        out self,
        globally_proved: Bool,
        var new_right_lits: List[Literal],
        learned_neg_left: Optional[Literal],
        var new_labels: List[Int32],
        parent_proof_id: ProofId,
        distance: Float64,
        is_sos: Bool,
        var deleted_levels: List[Int32],
        var restored_parents: List[RestoredClause],
        var learn_labels: List[Int32] = List[Int32](),
        merged_empty_pid: ProofId = NO_PROOF,
    ):
        self.globally_proved = globally_proved
        self.new_right_lits = new_right_lits^
        self.learned_neg_left = learned_neg_left
        self.new_labels = new_labels^
        self.learn_labels = learn_labels^
        self.parent_proof_id = parent_proof_id
        self.distance = distance
        self.is_sos = is_sos
        self.deleted_levels = deleted_levels^
        self.restored_parents = restored_parents^
        self.merged_empty_pid = merged_empty_pid

    def __init__(out self, *, copy: Self):
        self.globally_proved = copy.globally_proved
        self.new_right_lits = copy.new_right_lits.copy()
        self.learned_neg_left = copy.learned_neg_left
        self.new_labels = copy.new_labels.copy()
        self.learn_labels = copy.learn_labels.copy()
        self.parent_proof_id = copy.parent_proof_id
        self.distance = copy.distance
        self.is_sos = copy.is_sos
        self.deleted_levels = copy.deleted_levels.copy()
        self.restored_parents = copy.restored_parents.copy()
        self.merged_empty_pid = copy.merged_empty_pid


struct UnforcedBacktrackResult(Copyable, Movable):
    """Result of `SplitStack.unforced_backtrack()` when `waiting` empties inside an active split."""

    var did_backtrack: Bool
    var popped_levels: List[Int32]
    var popped_parent_proof_id: ProofId
    var restored_clauses: List[RestoredClause]

    def __init__(
        out self,
        did_backtrack: Bool,
        var popped_levels: List[Int32],
        popped_parent_proof_id: ProofId,
        var restored_clauses: List[RestoredClause],
    ):
        self.did_backtrack = did_backtrack
        self.popped_levels = popped_levels^
        self.popped_parent_proof_id = popped_parent_proof_id
        self.restored_clauses = restored_clauses^

    def __init__(out self, *, copy: Self):
        self.did_backtrack = copy.did_backtrack
        self.popped_levels = copy.popped_levels.copy()
        self.popped_parent_proof_id = copy.popped_parent_proof_id
        self.restored_clauses = copy.restored_clauses.copy()


struct SplitStack(Movable):
    """Iterative case-splitting & backjumping stack mirroring MetiTarski 2.4 `SplitStack.sml`."""

    var frames: List[SplitFrame]
    var deleted_clauses: List[DeletedClauseEntry]
    var deleted: Dict[Int32, Bool]
    var next_level: Int32
    var max_depth: Int
    var total_splits: Int
    var total_backtracks: Int
    var total_backjumps: Int
    var total_condenses: Int
    var total_right_collapses: Int
    var total_unforced_backtracks: Int

    def __init__(out self, max_depth: Int = 100):
        self.frames = List[SplitFrame]()
        self.deleted_clauses = List[DeletedClauseEntry]()
        self.deleted = Dict[Int32, Bool]()
        self.next_level = 1
        self.max_depth = max_depth
        self.total_splits = 0
        self.total_backtracks = 0
        self.total_backjumps = 0
        self.total_condenses = 0
        self.total_right_collapses = 0
        self.total_unforced_backtracks = 0

    def depth(self) -> Int:
        return len(self.frames)

    def can_split(self) -> Bool:
        return len(self.frames) < self.max_depth

    def is_deleted(self, labels: List[Int32]) -> Bool:
        return labels_has_deleted(labels, self.deleted)

    def has_active_left_lit(self, lit: Literal) -> Bool:
        for i in range(len(self.frames)):
            if not self.frames[i].is_right and self.frames[i].left_lit == lit:
                return True
        return False

    def save_deleted_clause(
        mut self,
        deleting_labels: List[Int32],
        var cl: RestoredClause,
    ):
        """Record a lower-level clause deleted/simplified by a clause with `deleting_labels`
        (`SplitStack.sml:647-698`), so backtracking restores it if any level in `deleting_labels` is popped.
        """
        if len(deleting_labels) == 0 or labels_subset(deleting_labels, cl.labels):
            return
        self.deleted_clauses.append(DeletedClauseEntry(deleting_labels.copy(), cl^))

    def save_clause_for_level(mut self, lvl: Int32, var cl: RestoredClause):
        """Register a lower-level clause to be restored into `waiting` when split `lvl` is popped."""
        var lbls: List[Int32] = [lvl]
        self.save_deleted_clause(lbls, cl^)

    def _drain_deleted_clauses(mut self, mut restored: List[RestoredClause]):
        """Execute `deleteKeptDeletedClauses` + `restoreKeptDeletedClauses` (`SplitStack.sml:797-825`)."""
        var remaining = List[DeletedClauseEntry](capacity=len(self.deleted_clauses))
        for si in range(len(self.deleted_clauses)):
            ref entry = self.deleted_clauses[si]
            # Permanently discard clauses whose own labels were deleted.
            if self.is_deleted(entry.clause.labels):
                continue
            # Restore clauses whose deleting context was popped!
            if self.is_deleted(entry.deleting_labels):
                restored.append(entry.clause.copy())
            else:
                remaining.append(entry.copy())
        self.deleted_clauses = remaining^

    def _branch_condense(
        mut self,
        ref_labels: List[Int32],
        mut popped_levels: List[Int32],
        mut restored: List[RestoredClause],
    ):
        """MetiTarski `SplitStack.sml:887-938` `branchCondense`:
        prune non-contributing left frames above the nearest right frame, restoring their parent clauses.
        """
        var saved_left = List[SplitFrame]()
        while len(self.frames) > 0:
            if self.frames[len(self.frames) - 1].is_right:
                break
            var top = self.frames.pop()
            if labels_contains(ref_labels, top.level):
                saved_left.append(top^)
            else:
                self.deleted[top.level] = True
                popped_levels.append(top.level)
                self.total_condenses += 1
                restored.append(
                    RestoredClause(
                        top.parent_lits.copy(),
                        top.parent_labels.copy(),
                        top.parent_proof_id,
                        top.parent_distance,
                        top.parent_is_sos,
                        top.parent_origin_name,
                    )
                )
        while len(saved_left) > 0:
            self.frames.append(saved_left.pop())

    def push_split(
        mut self,
        left_lit: Literal,
        var right_lits: List[Literal],
        parent_lits: List[Literal],
        parent_labels: List[Int32],
        parent_proof_id: ProofId,
        parent_distance: Float64,
        parent_is_sos: Bool,
        parent_origin_name: String = "",
    ) -> Tuple[Int32, List[Int32]]:
        """Push a new odd-level left split frame (`SplitStack.sml:714`) and return `(level, left_labels)`."""
        var lvl = self.next_level
        self.next_level += 2  # odd levels: 1, 3, 5, ...; corresponding right levels: 2, 4, 6, ...
        self.total_splits += 1
        self.frames.append(
            SplitFrame(
                lvl,
                left_lit,
                right_lits^,
                parent_lits.copy(),
                parent_labels.copy(),
                parent_proof_id,
                parent_distance,
                parent_is_sos,
                is_right=False,
                parent_origin_name=parent_origin_name,
            )
        )
        var lvl_list: List[Int32] = [lvl]
        var left_labels = merge_labels(parent_labels, lvl_list)
        return (lvl, left_labels^)

    def handle_empty_clause(
        mut self,
        empty_labels: List[Int32],
        empty_proof_id: ProofId = NO_PROOF,
    ) -> BacktrackResult:
        """Process a derived empty clause without recording `right_collapse` nodes in an `MTProof`."""
        var dummy_proof = MTProof()
        return self._handle_empty_clause_impl(empty_labels, empty_proof_id, dummy_proof, record_merges=False)

    def handle_empty_clause(
        mut self,
        empty_labels: List[Int32],
        empty_proof_id: ProofId,
        mut proof: MTProof,
    ) -> BacktrackResult:
        """Process a derived empty clause via `backJump`, `rightCollapse` (recording explicit
        two-parent `INF_CASE_SPLIT` `"right_collapse"` merge nodes in `proof` so `extract_cone`
        captures both left and right branch refutations), `enterRight`, and `branchCondense`
        (`SplitStack.sml:859-1104`).
        """
        return self._handle_empty_clause_impl(empty_labels, empty_proof_id, proof, record_merges=True)

    def _handle_empty_clause_impl(
        mut self,
        empty_labels: List[Int32],
        empty_proof_id: ProofId,
        mut proof: MTProof,
        record_merges: Bool,
    ) -> BacktrackResult:
        var popped_levels = List[Int32]()
        var restored = List[RestoredClause]()
        var cur_labels = empty_labels.copy()
        var cur_pid = empty_proof_id

        while True:
            # Find highest active frame level appearing in `cur_labels`.
            var target_level: Int32 = -1
            for fi in range(len(self.frames)):
                var fl = self.frames[fi].level
                if labels_contains(cur_labels, fl) and fl > target_level:
                    target_level = fl

            if target_level < 0 or len(self.frames) == 0:
                while len(self.frames) > 0:
                    var f = self.frames.pop()
                    self.deleted[f.level] = True
                    popped_levels.append(f.level)
                self._drain_deleted_clauses(restored)
                return BacktrackResult(
                    True,
                    List[Literal](),
                    None,
                    List[Int32](),
                    0,
                    0.0,
                    True,
                    popped_levels^,
                    List[RestoredClause](),
                    List[Int32](),
                    cur_pid,
                )

            # `backJump` (`SplitStack.sml:859-879`): delete all frames above `target_level`, restoring parents.
            while len(self.frames) > 0 and self.frames[len(self.frames) - 1].level > target_level:
                var top = self.frames.pop()
                self.deleted[top.level] = True
                popped_levels.append(top.level)
                self.total_backjumps += 1
                restored.append(
                    RestoredClause(
                        top.parent_lits.copy(),
                        top.parent_labels.copy(),
                        top.parent_proof_id,
                        top.parent_distance,
                        top.parent_is_sos,
                        top.parent_origin_name,
                    )
                )

            if len(self.frames) == 0:
                return BacktrackResult(
                    True,
                    List[Literal](),
                    None,
                    List[Int32](),
                    0,
                    0.0,
                    True,
                    popped_levels^,
                    List[RestoredClause](),
                    List[Int32](),
                    cur_pid,
                )

            var top = self.frames.pop()
            self.deleted[top.level] = True
            popped_levels.append(top.level)
            self.total_backtracks += 1

            if top.is_right:
                # `rightCollapse` (`SplitStack.sml:951-963`): both left & right branches closed!
                # Record an explicit 2-parent merge node so the proof cone contains BOTH branches.
                self.total_right_collapses += 1
                if record_merges and top.leaf_marker_proof_id != NO_PROOF and cur_pid != NO_PROOF:
                    var mp: List[ProofId] = [top.leaf_marker_proof_id, cur_pid]
                    var emp = List[Literal]()
                    cur_pid = proof.record(INF_CASE_SPLIT, emp, mp^, "right_collapse")
                restored.append(
                    RestoredClause(
                        top.parent_lits.copy(),
                        top.parent_labels.copy(),
                        top.parent_proof_id,
                        top.parent_distance,
                        top.parent_is_sos,
                        top.parent_origin_name,
                    )
                )
                var red_cur = labels_remove(cur_labels, top.level)
                var red_lm = labels_remove(top.leaf_marker_labels, top.level - 1)
                cur_labels = merge_labels(merge_labels(red_cur, red_lm), top.parent_labels)
                continue

            # `enterRight` (`SplitStack.sml:972-1040`): left branch closed -> enter even right frame!
            var right_level = top.level + 1
            var reduced_left = labels_remove(cur_labels, top.level)
            var learn_labels = merge_labels(reduced_left, top.parent_labels)
            var right_lvl_list: List[Int32] = [right_level]
            var right_labels = merge_labels(learn_labels, right_lvl_list)

            # `branchCondense`: prune non-contributing left frames above nearest right frame.
            var keep_ref = merge_labels(cur_labels, top.parent_labels)
            self._branch_condense(keep_ref, popped_levels, restored)

            # Push right frame storing left-branch leaf marker (`cur_pid` includes any collapsed sub-splits).
            self.frames.append(
                SplitFrame(
                    right_level,
                    top.left_lit,
                    List[Literal](),
                    top.parent_lits.copy(),
                    top.parent_labels.copy(),
                    top.parent_proof_id,
                    top.parent_distance,
                    top.parent_is_sos,
                    is_right=True,
                    leaf_marker_proof_id=cur_pid,
                    leaf_marker_labels=cur_labels.copy(),
                    parent_origin_name=top.parent_origin_name,
                )
            )

            # Drain kept deleted clauses whose deleting context was popped.
            self._drain_deleted_clauses(restored)

            # Filter restored clauses to keep only those whose own labels survived the unwind.
            var valid_restored = List[RestoredClause](capacity=len(restored))
            for i in range(len(restored)):
                if not self.is_deleted(restored[i].labels):
                    valid_restored.append(restored[i].copy())

            return BacktrackResult(
                False,
                top.right_lits.copy(),
                top.left_lit.negate(),
                right_labels^,
                top.parent_proof_id,
                top.parent_distance,
                top.parent_is_sos,
                popped_levels^,
                valid_restored^,
                learn_labels^,
                cur_pid,
            )

    def unforced_backtrack(mut self) -> UnforcedBacktrackResult:
        """MetiTarski `SplitStack.sml:1110-1134` `unforcedBacktrack`:
        when `waiting` empties while inside an active split branch, pop the top split frame,
        restore its parent and any deleted clauses unlocked by popping it, and keep searching.

        Note: Always pops exactly one frame (even on a right frame, since `enterRight` already
        removed its paired left frame — avoiding Original `SplitStack.sml:1121`'s extra pop).
        """
        var popped_levels = List[Int32]()
        var restored = List[RestoredClause]()
        if len(self.frames) == 0:
            return UnforcedBacktrackResult(False, popped_levels^, NO_PROOF, restored^)

        var top = self.frames.pop()
        self.deleted[top.level] = True
        popped_levels.append(top.level)
        self.total_unforced_backtracks += 1
        self.total_backtracks += 1

        restored.append(
            RestoredClause(
                top.parent_lits.copy(),
                top.parent_labels.copy(),
                top.parent_proof_id,
                top.parent_distance,
                top.parent_is_sos,
                top.parent_origin_name,
            )
        )
        self._drain_deleted_clauses(restored)

        var valid_restored = List[RestoredClause](capacity=len(restored))
        for i in range(len(restored)):
            if not self.is_deleted(restored[i].labels):
                valid_restored.append(restored[i].copy())

        return UnforcedBacktrackResult(True, popped_levels^, top.parent_proof_id, valid_restored^)

    def collect_level0_restored(self) -> List[RestoredClause]:
        """Collect all level-0 clauses preserved in active frame parents or `deleted_clauses`
        for in-place `maxalg = 1001` retry (`Resolution.sml:282-289`).
        """
        var out = List[RestoredClause]()
        for i in range(len(self.frames)):
            ref f = self.frames[i]
            if len(f.parent_labels) == 0:
                out.append(
                    RestoredClause(
                        f.parent_lits.copy(),
                        List[Int32](),
                        f.parent_proof_id,
                        f.parent_distance,
                        f.parent_is_sos,
                        f.parent_origin_name,
                    )
                )
        for i in range(len(self.deleted_clauses)):
            ref dc = self.deleted_clauses[i].clause
            if len(dc.labels) == 0:
                out.append(dc.copy())
        return out^
