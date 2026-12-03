"""Clauses, literals, split labels, subsumption, and compact MetiTarski proof DAGs (`MTProof`)."""

from std.collections import Dict
from .term import (
    TermArena, TermId, VarId, SymId, Subst,
    KIND_VAR, KIND_RAT,
    SYM_LE, SYM_EQ, SYM_LGEN,
)


comptime ProofId = UInt32
comptime ClauseId = UInt32
comptime NO_PROOF: ProofId = UInt32(0xFFFFFFFF)

# Shared top-symbol discrimination tags for `LiteralNet` and `UnitStore`.
comptime HEAD_ANY: Int = -1
comptime HEAD_RAT: Int = -2


def term_head_tag(arena: TermArena, tid: TermId) -> Int:
    """Return top-symbol discrimination tag (`HEAD_ANY` for var, `HEAD_RAT` for rat, else `SymId`)."""
    ref nd = arena.nodes[Int(tid)]
    if nd.kind == KIND_VAR:
        return HEAD_ANY
    if nd.kind == KIND_RAT:
        return HEAD_RAT
    return Int(nd.sym)


def lit_bucket_key(negated: Bool, pred_sym: Int, h0: Int, h1: Int) -> String:
    """Discrimination bucket key `(polarity, predicate_sym, lhs_head, rhs_head)`."""
    return String("1:" if negated else "0:", pred_sym, ":", h0, ":", h1)


# MetiTarski proof inference tags (mirroring Proof.sml).
comptime INF_AXIOM: UInt8 = 0
comptime INF_ASSUME: UInt8 = 1
comptime INF_ARITH: UInt8 = 2
comptime INF_DECISION: UInt8 = 3
comptime INF_SPLIT: UInt8 = 4
comptime INF_CASE_SPLIT: UInt8 = 5
comptime INF_SUBST: UInt8 = 6
comptime INF_RESOLVE: UInt8 = 7
comptime INF_REFL: UInt8 = 8
comptime INF_EQUALITY: UInt8 = 9


def inf_rule_name(rule: UInt8) -> String:
    """Human-readable and TSTP-compatible name for an `INF_*` proof rule tag."""
    if rule == INF_AXIOM:
        return "axiom"
    if rule == INF_ASSUME:
        return "assume"
    if rule == INF_ARITH:
        return "arith"
    if rule == INF_DECISION:
        return "decision"
    if rule == INF_SPLIT:
        return "split"
    if rule == INF_CASE_SPLIT:
        return "case_split"
    if rule == INF_SUBST:
        return "factor"
    if rule == INF_RESOLVE:
        return "resolve"
    if rule == INF_REFL:
        return "refl"
    if rule == INF_EQUALITY:
        return "paramod"
    return "step"


@fieldwise_init
struct Literal(Copyable, Movable, ImplicitlyCopyable, Equatable):
    """A signed atomic formula (`atom` is an APP with predicate `<=`, `=`, or `lgen`)."""

    var negated: Bool
    var atom: TermId

    def negate(self) -> Self:
        return Literal(not self.negated, self.atom)

    def __eq__(self, other: Self) -> Bool:
        return self.negated == other.negated and self.atom == other.atom

    def __ne__(self, other: Self) -> Bool:
        return not (self == other)

    def key_lt(self, other: Self) -> Bool:
        if self.atom != other.atom:
            return self.atom < other.atom
        return (not self.negated) and other.negated

    def is_ground(self, arena: TermArena) -> Bool:
        return arena.is_ground(self.atom)

    def is_algebraic(self, arena: TermArena, ground_only: Bool = True) -> Bool:
        """True if the literal is a polynomial inequality/equality (no special fns, no division, no lgen).

        When `ground_only=True` (default, matching MetiTarski's ground problem mode), requires the
        literal to be ground; when `ground_only=False` (quantified/existential mode), non-ground
        pure-polynomial literals are also algebraic (`Clause.sml` / `RCF.sml`).
        """
        if ground_only and not arena.is_ground(self.atom):
            return False
        var sym = arena.nodes[Int(self.atom)].sym
        if sym != SYM_LE and sym != SYM_EQ:
            return False
        return arena.is_pure_poly_term(self.atom)


def sort_and_dedup_lits(var lits: List[Literal]) -> Tuple[List[Literal], Bool]:
    """Sort literals canonically, deduplicate, and return `(lits, is_propositional_tautology)`."""
    # Insertion sort (clauses typically have 1..12 literals).
    for i in range(1, len(lits)):
        var key = lits[i].copy()
        var j = i - 1
        while j >= 0 and key.key_lt(lits[j]):
            lits[j + 1] = lits[j].copy()
            j -= 1
        lits[j + 1] = key^
    var out = List[Literal](capacity=len(lits))
    var taut = False
    for i in range(len(lits)):
        if len(out) > 0:
            ref prev = out[len(out) - 1]
            if prev.atom == lits[i].atom:
                if prev.negated == lits[i].negated:
                    continue
                taut = True
                break
        out.append(lits[i].copy())
    return (out^, taut)


def simplify_clause_eq_rules(arena: TermArena, var lits: List[Literal]) -> Tuple[List[Literal], Bool]:
    """MetiTarski `Rule.sml:498-528, 560-569` `isTautology` + `removeIrrefl` + `removeSym`:
    - Detects reflexive tautology `t = t | C` and symmetric tautology `x = y | ~(y = x) | C`.
    - Removes irreflexive literals `~(t = t)`.
    - Deterministically collapses symmetric equality duplicates `x = y | y = x` and
      `~(x = y) | ~(y = x)` regardless of input literal order (canonical sort first).
    - Returns `(sorted_deduped_lits, is_tautology)`.
    """
    var pre = sort_and_dedup_lits(lits^)
    if pre[1]:
        return (List[Literal](), True)
    ref sorted_lits = pre[0]
    var filtered = List[Literal](capacity=len(sorted_lits))
    var seen_pos_eq = Dict[String, Bool]()
    var seen_neg_eq = Dict[String, Bool]()
    for i in range(len(sorted_lits)):
        var lit = sorted_lits[i]
        if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_EQ and Int(arena.nodes[Int(lit.atom)].arity) == 2:
            var l = arena.arg(lit.atom, 0)
            var r = arena.arg(lit.atom, 1)
            if l == r:
                if not lit.negated:
                    # Positive `t = t`: reflexive tautology!
                    return (List[Literal](), True)
                # Negative `~(t = t)`: irreflexive literal, delete (`removeIrrefl`)!
                continue
            var lo = l if l < r else r
            var hi = r if l < r else l
            var pair_key = String(Int(lo), ":", Int(hi))
            if not lit.negated:
                if pair_key in seen_neg_eq:
                    # `x = y | ~(y = x)`: symmetric tautology!
                    return (List[Literal](), True)
                if pair_key in seen_pos_eq:
                    # Duplicate `y = x` when canonical `x = y` already present (`removeSym`)!
                    continue
                seen_pos_eq[pair_key] = True
            else:
                if pair_key in seen_pos_eq:
                    # `~(x = y) | y = x`: symmetric tautology!
                    return (List[Literal](), True)
                if pair_key in seen_neg_eq:
                    # Duplicate `~(y = x)` when canonical `~(x = y)` already present (`removeSym`)!
                    continue
                seen_neg_eq[pair_key] = True
        filtered.append(lit)
    return sort_and_dedup_lits(filtered^)


def expand_abbrevs_one_step(
    mut arena: TermArena,
    lits: List[Literal],
) -> Optional[List[Literal]]:
    """MetiTarski `Rule.sml:531-554` `expandAbbrevs`:
    if `lits` contains `~(V = t)` or `~(t = V)` where `V` is a variable not occurring in `t`,
    substitute `V -> t` across the clause and drop `~(V = t)`.
    """
    for i in range(len(lits)):
        ref lit = lits[i]
        if not lit.negated or not arena.is_app(lit.atom):
            continue
        if arena.nodes[Int(lit.atom)].sym != SYM_EQ or Int(arena.nodes[Int(lit.atom)].arity) != 2:
            continue
        var x = arena.arg(lit.atom, 0)
        var y = arena.arg(lit.atom, 1)
        if x == y:
            continue
        if not arena.is_var(x) and not arena.is_var(y):
            continue
        var subst = Subst()
        if not arena.unify(x, y, subst):
            continue
        var out = List[Literal](capacity=len(lits) - 1)
        for k in range(len(lits)):
            if k != i:
                out.append(Literal(lits[k].negated, arena.apply_subst(lits[k].atom, subst)))
        return out^
    return None


struct Clause(Copyable, Movable):
    """A disjunction of literals with split labels, SOS flag, and proof reference."""

    var id: ClauseId
    var lits: List[Literal]
    var labels: List[Int32]
    """Active SplitStack branch labels (empty at root level)."""
    var is_sos: Bool
    var distance: Float64
    var proof_id: ProofId
    var origin_name: String

    def __init__(
        out self,
        id: ClauseId,
        var lits: List[Literal],
        var labels: List[Int32] = List[Int32](),
        is_sos: Bool = True,
        distance: Float64 = 0.0,
        proof_id: ProofId = NO_PROOF,
        origin_name: String = "",
    ):
        self.id = id
        self.lits = lits^
        self.labels = labels^
        self.is_sos = is_sos
        self.distance = distance
        self.proof_id = proof_id
        self.origin_name = origin_name

    def __init__(out self, *, copy: Self):
        self.id = copy.id
        self.lits = copy.lits.copy()
        self.labels = copy.labels.copy()
        self.is_sos = copy.is_sos
        self.distance = copy.distance
        self.proof_id = copy.proof_id
        self.origin_name = copy.origin_name

    def is_empty(self) -> Bool:
        return len(self.lits) == 0

    def is_unit(self) -> Bool:
        return len(self.lits) == 1

    def is_ground(self, arena: TermArena) -> Bool:
        for i in range(len(self.lits)):
            if not self.lits[i].is_ground(arena):
                return False
        return True

    def is_algebraic(self, arena: TermArena, ground_only: Bool = True) -> Bool:
        if len(self.lits) == 0:
            return False
        for i in range(len(self.lits)):
            if not self.lits[i].is_algebraic(arena, ground_only):
                return False
        return True

    def symbol_count(self, arena: TermArena) -> Int:
        var total = 0
        for i in range(len(self.lits)):
            total += Int(arena.nodes[Int(self.lits[i].atom)].size)
        return total

    def canonical_key(self) -> String:
        var key = String("")
        for i in range(len(self.lits)):
            if i > 0:
                key += "|"
            if self.lits[i].negated:
                key += "~"
            key += String(self.lits[i].atom)
        return key^

    def format(self, arena: TermArena) -> String:
        if len(self.lits) == 0:
            return "$false"
        var out = String("")
        for i in range(len(self.lits)):
            if i > 0:
                out += " | "
            if self.lits[i].negated:
                out += "~"
            out += arena.format_term(self.lits[i].atom)
        return out^


def merge_labels(a: List[Int32], b: List[Int32]) -> List[Int32]:
    """Return sorted deduplicated union of two split-label lists."""
    var out = List[Int32](capacity=len(a) + len(b))
    var i = 0
    var j = 0
    while i < len(a) and j < len(b):
        if a[i] < b[j]:
            out.append(a[i])
            i += 1
        elif b[j] < a[i]:
            out.append(b[j])
            j += 1
        else:
            out.append(a[i])
            i += 1
            j += 1
    while i < len(a):
        out.append(a[i])
        i += 1
    while j < len(b):
        out.append(b[j])
        j += 1
    return out^


def rename_clause_apart(mut arena: TermArena, c: Clause) -> List[Literal]:
    """Rename all variables in `c` to fresh variables for safe resolution/paramodulation."""
    var vars = Dict[VarId, Bool]()
    for i in range(len(c.lits)):
        arena.collect_vars(c.lits[i].atom, vars)
    if len(vars) == 0:
        return c.lits.copy()
    var subst = Subst()
    for v in vars:
        var fv = arena.fresh_var()
        subst.bind(v, arena.mk_var(fv))
    var out = List[Literal](capacity=len(c.lits))
    for i in range(len(c.lits)):
        out.append(Literal(c.lits[i].negated, arena.apply_subst(c.lits[i].atom, subst)))
    return out^


def _match_lit_direct_or_sym(
    arena: TermArena,
    sl: Literal,
    tl: Literal,
    swapped: Bool,
    mut subst: Subst,
) -> Bool:
    if sl.negated != tl.negated:
        return False
    if not swapped:
        return arena.match_term(sl.atom, tl.atom, subst)
    if (not arena.is_app(sl.atom) or not arena.is_app(tl.atom)
            or arena.nodes[Int(sl.atom)].sym != SYM_EQ
            or arena.nodes[Int(tl.atom)].sym != SYM_EQ
            or Int(arena.nodes[Int(sl.atom)].arity) != 2
            or Int(arena.nodes[Int(tl.atom)].arity) != 2):
        return False
    var l1 = arena.arg(sl.atom, 0)
    var r1 = arena.arg(sl.atom, 1)
    var l2 = arena.arg(tl.atom, 0)
    var r2 = arena.arg(tl.atom, 1)
    if l2 == r2:
        return False
    return arena.match_term(l1, r2, subst) and arena.match_term(r1, l2, subst)


def clause_subsumes(arena: TermArena, subsumer: Clause, target: Clause) -> Bool:
    """Iterative syntactic subsumption with equality symmetry (`Subsume.sml:28-35` `clauseSym`):
    does `subsumer` subsume `target` (ignoring labels)?
    """
    if len(subsumer.lits) > len(target.lits):
        return False
    if len(subsumer.lits) == 0:
        return True
    # Explicit backtracking stack: (sub_idx, target_start_idx, start_swapped, subst_snapshot)
    var stack: List[Tuple[Int, Int, Bool, Subst]] = [(0, 0, False, Subst())]
    var steps = 0
    while len(stack) > 0 and steps < 4096:
        steps += 1
        var top = stack.pop()
        var si = top[0]
        var start_ti = top[1]
        var start_sw = top[2]
        var base_subst = top[3].copy()
        if si == len(subsumer.lits):
            return True
        var sl = subsumer.lits[si].copy()
        var sl_is_eq = (
            arena.is_app(sl.atom)
            and arena.nodes[Int(sl.atom)].sym == SYM_EQ
            and Int(arena.nodes[Int(sl.atom)].arity) == 2
        )
        var matched = False
        for ti in range(start_ti, len(target.lits)):
            if target.lits[ti].negated != sl.negated:
                continue
            var sw_lo = 1 if (ti == start_ti and start_sw) else 0
            var sw_hi = 2 if sl_is_eq else 1
            for sw_i in range(sw_lo, sw_hi):
                var is_sw = (sw_i == 1)
                var next_subst = base_subst.copy()
                if _match_lit_direct_or_sym(arena, sl, target.lits[ti], is_sw, next_subst):
                    if not is_sw and sl_is_eq:
                        stack.append((si, ti, True, base_subst.copy()))
                    elif ti + 1 < len(target.lits):
                        stack.append((si, ti + 1, False, base_subst.copy()))
                    stack.append((si + 1, 0, False, next_subst^))
                    matched = True
                    break
            if matched:
                break
    return False


struct ProofStep(Copyable, Movable):
    """One recorded step in a compact `MTProof` refutation DAG."""

    var id: ProofId
    var rule: UInt8
    var conclusion: List[Literal]
    var parents: List[ProofId]
    var note: String

    def __init__(
        out self,
        id: ProofId,
        rule: UInt8,
        var conclusion: List[Literal],
        var parents: List[ProofId],
        note: String = "",
    ):
        self.id = id
        self.rule = rule
        self.conclusion = conclusion^
        self.parents = parents^
        self.note = note

    def __init__(out self, *, copy: Self):
        self.id = copy.id
        self.rule = copy.rule
        self.conclusion = copy.conclusion.copy()
        self.parents = copy.parents.copy()
        self.note = copy.note


struct MTProof(Copyable, Movable):
    """Append-only proof DAG recording all steps; extract minimal cone upon refutation."""

    var steps: List[ProofStep]

    def __init__(out self):
        self.steps = List[ProofStep]()

    def __init__(out self, *, copy: Self):
        self.steps = copy.steps.copy()

    def record(
        mut self,
        rule: UInt8,
        lits: List[Literal],
        var parents: List[ProofId],
        note: String = "",
    ) -> ProofId:
        var pid = ProofId(len(self.steps))
        self.steps.append(ProofStep(pid, rule, lits.copy(), parents^, note))
        return pid

    def extract_cone(self, root: ProofId) -> List[ProofStep]:
        """Extract only the reachable proof steps in topological order (parents before children),
        using 3-color cycle detection so cyclic proof DAGs never infinite-loop.
        """
        if root == NO_PROOF or Int(root) >= len(self.steps):
            return List[ProofStep]()
        # 0 = unvisited, 1 = gray (visiting on stack), 2 = black (emitted)
        var state = Dict[ProofId, UInt8]()
        var order = List[ProofId]()
        var stack: List[Tuple[ProofId, Bool]] = [(root, False)]
        while len(stack) > 0:
            var item = stack.pop()
            var pid = item[0]
            var done = item[1]
            if pid == NO_PROOF or Int(pid) >= len(self.steps):
                continue
            if done:
                if state.get(pid).or_else(UInt8(0)) != 2:
                    state[pid] = 2
                    order.append(pid)
                continue
            if state.get(pid).or_else(UInt8(0)) != 0:
                continue
            state[pid] = 1
            stack.append((pid, True))
            ref ps = self.steps[Int(pid)].parents
            for i in range(len(ps) - 1, -1, -1):
                if state.get(ps[i]).or_else(UInt8(0)) == 0:
                    stack.append((ps[i], False))
        var out = List[ProofStep](capacity=len(order))
        for i in range(len(order)):
            out.append(self.steps[Int(order[i])].copy())
        return out^
