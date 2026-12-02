"""Iterative backtracking case-splitting (`SplitStack`, ported from MetiTarski 2.4 `SplitStack.sml`).

Supports:
- Ground literal case-splitting on non-unit clauses `L1 | L2 | ... | Lk`
- Non-chronological backjumping when a refutation does not depend on the top split level
- Restoration of still-valid parent clauses popped during backjumping (Bridge `SplitStack.sml`)
- Right-branch strengthening (learning `~L1` when `L1` is refuted)
- Label-subset hygiene (`labels_subset`) and deleted-split tracking so backtracking never leaks clauses
- Full `INF_CASE_SPLIT` provenance in `MTProof`
"""

from std.collections import Dict
from .clause import Literal, ProofId, merge_labels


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


struct RestoredClause(Copyable, Movable):
    """A valid parent clause popped during backjumping that must be restored to `waiting`."""

    var lits: List[Literal]
    var labels: List[Int32]
    var proof_id: ProofId
    var distance: Float64
    var is_sos: Bool

    def __init__(
        out self,
        var lits: List[Literal],
        var labels: List[Int32],
        proof_id: ProofId,
        distance: Float64,
        is_sos: Bool,
    ):
        self.lits = lits^
        self.labels = labels^
        self.proof_id = proof_id
        self.distance = distance
        self.is_sos = is_sos

    def __init__(out self, *, copy: Self):
        self.lits = copy.lits.copy()
        self.labels = copy.labels.copy()
        self.proof_id = copy.proof_id
        self.distance = copy.distance
        self.is_sos = copy.is_sos


struct SplitFrame(Copyable, Movable):
    """One active case-split frame on `SplitStack`."""

    var level: Int32
    var left_lit: Literal
    var right_lits: List[Literal]
    var parent_lits: List[Literal]
    var parent_labels: List[Int32]
    var parent_proof_id: ProofId
    var parent_distance: Float64
    var parent_is_sos: Bool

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
    ):
        self.level = level
        self.left_lit = left_lit
        self.right_lits = right_lits^
        self.parent_lits = parent_lits^
        self.parent_labels = parent_labels^
        self.parent_proof_id = parent_proof_id
        self.parent_distance = parent_distance
        self.parent_is_sos = parent_is_sos

    def __init__(out self, *, copy: Self):
        self.level = copy.level
        self.left_lit = copy.left_lit
        self.right_lits = copy.right_lits.copy()
        self.parent_lits = copy.parent_lits.copy()
        self.parent_labels = copy.parent_labels.copy()
        self.parent_proof_id = copy.parent_proof_id
        self.parent_distance = copy.parent_distance
        self.parent_is_sos = copy.parent_is_sos


struct BacktrackResult(Copyable, Movable):
    """Result of handling a derived empty clause against `SplitStack`."""

    var globally_proved: Bool
    var new_right_lits: List[Literal]
    var learned_neg_left: Optional[Literal]
    var new_labels: List[Int32]
    var parent_proof_id: ProofId
    var distance: Float64
    var is_sos: Bool
    var deleted_levels: List[Int32]
    var restored_parents: List[RestoredClause]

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
    ):
        self.globally_proved = globally_proved
        self.new_right_lits = new_right_lits^
        self.learned_neg_left = learned_neg_left
        self.new_labels = new_labels^
        self.parent_proof_id = parent_proof_id
        self.distance = distance
        self.is_sos = is_sos
        self.deleted_levels = deleted_levels^
        self.restored_parents = restored_parents^

    def __init__(out self, *, copy: Self):
        self.globally_proved = copy.globally_proved
        self.new_right_lits = copy.new_right_lits.copy()
        self.learned_neg_left = copy.learned_neg_left
        self.new_labels = copy.new_labels.copy()
        self.parent_proof_id = copy.parent_proof_id
        self.distance = copy.distance
        self.is_sos = copy.is_sos
        self.deleted_levels = copy.deleted_levels.copy()
        self.restored_parents = copy.restored_parents.copy()


struct SplitStack(Movable):
    """Iterative case-splitting & backjumping stack with Bridge's `saved_parents` restoration."""

    var frames: List[SplitFrame]
    var saved_parents: List[Tuple[Int32, RestoredClause]]
    var deleted: Dict[Int32, Bool]
    var next_level: Int32
    var max_depth: Int
    var total_splits: Int
    var total_backtracks: Int
    var total_backjumps: Int

    def __init__(out self, max_depth: Int = 16):
        self.frames = List[SplitFrame]()
        self.saved_parents = List[Tuple[Int32, RestoredClause]]()
        self.deleted = Dict[Int32, Bool]()
        self.next_level = 1
        self.max_depth = max_depth
        self.total_splits = 0
        self.total_backtracks = 0
        self.total_backjumps = 0

    def depth(self) -> Int:
        return len(self.frames)

    def can_split(self) -> Bool:
        return len(self.frames) < self.max_depth

    def is_deleted(self, labels: List[Int32]) -> Bool:
        return labels_has_deleted(labels, self.deleted)

    def has_active_left_lit(self, lit: Literal) -> Bool:
        for i in range(len(self.frames)):
            if self.frames[i].left_lit == lit:
                return True
        return False

    def save_clause_for_level(mut self, lvl: Int32, var cl: RestoredClause):
        """Register a lower-level clause to be restored into `waiting` when split `lvl` is popped."""
        self.saved_parents.append((lvl, cl^))

    def push_split(
        mut self,
        left_lit: Literal,
        var right_lits: List[Literal],
        parent_lits: List[Literal],
        parent_labels: List[Int32],
        parent_proof_id: ProofId,
        parent_distance: Float64,
        parent_is_sos: Bool,
    ) -> Tuple[Int32, List[Int32]]:
        """Push a new split frame and return `(level, left_branch_labels)`."""
        var lvl = self.next_level
        self.next_level += 1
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
            )
        )
        var lvl_list: List[Int32] = [lvl]
        var left_labels = merge_labels(parent_labels, lvl_list)
        return (lvl, left_labels^)

    def handle_empty_clause(mut self, empty_labels: List[Int32]) -> BacktrackResult:
        """Process a derived empty clause with `empty_labels` via iterative backjumping.

        - If `empty_labels` has no active levels (or stack unwinds completely), returns
          `globally_proved = True`.
        - Otherwise pops frames until finding the topmost split level `lvl` occurring in
          `empty_labels`, marks all popped levels deleted, collects still-valid parent clauses
          from backjumped frames to restore into `waiting`, and returns the right branch
          `right_lits` + learned unit `~left_lit` carrying `(empty_labels \\ {lvl}) U parent_labels`.
        """
        var popped_levels = List[Int32]()
        var restored = List[RestoredClause]()
        if len(empty_labels) == 0 or len(self.frames) == 0:
            while len(self.frames) > 0:
                var f = self.frames.pop()
                self.deleted[f.level] = True
                popped_levels.append(f.level)
            return BacktrackResult(
                True,
                List[Literal](),
                None,
                List[Int32](),
                0,
                0.0,
                True,
                popped_levels^,
                restored^,
            )

        while len(self.frames) > 0:
            var top = self.frames.pop()
            self.deleted[top.level] = True
            popped_levels.append(top.level)
            if labels_contains(empty_labels, top.level):
                self.total_backtracks += 1
                var reduced = labels_remove(empty_labels, top.level)
                var merged = merge_labels(reduced, top.parent_labels)
                # If `merged` depends on an ancestor split level not in `top.parent_labels`,
                # save `top.parent` to be restored if that ancestor split is later popped!
                var max_extra_lvl: Int32 = -1
                for mi in range(len(merged)):
                    var ml = merged[mi]
                    if not labels_contains(top.parent_labels, ml) and ml > max_extra_lvl:
                        max_extra_lvl = ml
                if max_extra_lvl >= 0:
                    self.saved_parents.append(
                        (
                            max_extra_lvl,
                            RestoredClause(
                                top.parent_lits.copy(),
                                top.parent_labels.copy(),
                                top.parent_proof_id,
                                top.parent_distance,
                                top.parent_is_sos,
                            ),
                        )
                    )
                # Drain any `saved_parents` whose trigger level was just deleted!
                var remaining_saved = List[Tuple[Int32, RestoredClause]](capacity=len(self.saved_parents))
                for si in range(len(self.saved_parents)):
                    var trig = self.saved_parents[si][0]
                    if trig in self.deleted:
                        if not self.is_deleted(self.saved_parents[si][1].labels):
                            restored.append(self.saved_parents[si][1].copy())
                    else:
                        remaining_saved.append((trig, self.saved_parents[si][1].copy()))
                self.saved_parents = remaining_saved^

                # Filter `restored` to keep only parents whose labels survived the full unwind!
                var valid_restored = List[RestoredClause](capacity=len(restored))
                for i in range(len(restored)):
                    if not self.is_deleted(restored[i].labels):
                        valid_restored.append(restored[i].copy())
                return BacktrackResult(
                    False,
                    top.right_lits.copy(),
                    top.left_lit.negate(),
                    merged^,
                    top.parent_proof_id,
                    top.parent_distance,
                    top.parent_is_sos,
                    popped_levels^,
                    valid_restored^,
                )
            else:
                self.total_backjumps += 1
                restored.append(
                    RestoredClause(
                        top.parent_lits.copy(),
                        top.parent_labels.copy(),
                        top.parent_proof_id,
                        top.parent_distance,
                        top.parent_is_sos,
                    )
                )

        # Unwound the entire stack without hitting any level in `empty_labels`: global UNSAT!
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
        )
