"""Gates MT-G6 & MT-G8: Independent `MTProof` cone verifier and `judgment_shell`-compatible Recipe compiler.

This module sits strictly outside the trusted kernel (`judgment_core`) and imports ZERO private `_`
kernel/termbank APIs. It walks the topological cone of a `MTProof` refutation DAG from leaves to
root, independently re-checking every single inference step (`ASSUME`, `AXIOM`, `RESOLVE`,
`EQUALITY`, `SPLIT`, `CASE_SPLIT`, `DECISION`) and classifying exact `DependencyClass` and
`EvidenceLevel` labels matching `judgment_shell.dependency_class`.
"""

from std.collections import Dict
from metitarski.term import TermArena, TermId, VarId, Subst, KIND_VAR, KIND_RAT, KIND_APP, SYM_EQ
from metitarski.clause import (
    Literal, Clause, ProofId, ProofStep, MTProof,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION, INF_SPLIT, INF_CASE_SPLIT,
    INF_SUBST, INF_RESOLVE, INF_REFL, INF_EQUALITY,
    sort_and_dedup_lits, simplify_clause_eq_rules, rename_clause_apart,
)
from metitarski.arith import (
    simplify_clause_arith, product_split_clause, equals_split_clause,
    square_split_clause, quotient_zero_split_clause,
)
from metitarski.rcf import RCFEngine, RCF_UNSAT, sturm_deduce_sf_bounds
from metitarski.axioms import AxiomDef, auto_include_axioms


# Exact `judgment_shell.DependencyClass` codes (matching `judgment_shell/dependency_class.mojo`).
comptime DEP_CORE: UInt8 = 0
comptime DEP_PROFILE_AXIOM: UInt8 = 1
comptime DEP_THEOREM: UInt8 = 5
comptime DEP_IMPORTED_STATEMENT: UInt8 = 7
comptime DEP_EXTERNAL: UInt8 = 8

# Exact `judgment_shell.EvidenceLevel` codes.
comptime EVIDENCE_CHECKED: UInt8 = 0
comptime EVIDENCE_UNCHECKED: UInt8 = 1

# Replayable recipe operation tags (matching `judgment_shell.Recipe` architecture).
comptime OP_ASSUME: UInt8 = 0
comptime OP_THEOREM: UInt8 = 1
comptime OP_AUDITED_BOUND: UInt8 = 2
comptime OP_RESOLVE: UInt8 = 3
comptime OP_PARAMOD: UInt8 = 4
comptime OP_PRODUCT_SPLIT: UInt8 = 5
comptime OP_CASE_SPLIT: UInt8 = 6
comptime OP_RCF_NATIVE: UInt8 = 7          # Verified by exact ICP/Sturm (zero EXTERNAL dep!)
comptime OP_RCF_EXTERNAL_CLAIM: UInt8 = 8  # Verified by z3_mojo QF_NRA / NRA (flagged EXTERNAL!)


@fieldwise_init
struct ExternalClaimRecord(Copyable, Movable):
    """Explicit record of an external nonlinear RCF obligation (`DependencyClass.EXTERNAL`)."""

    var decider: String
    var step_id: ProofId
    var formula_summary: String


@fieldwise_init
struct RecipeOp(Copyable, Movable):
    """One verified replay operation inside a reconstructed `JudgmentRecipe`."""

    var op: UInt8
    var step_id: ProofId
    var parent_ids: List[ProofId]
    var conclusion: List[Literal]
    var dep_class: UInt8
    var note: String

    def __init__(out self, *, copy: Self):
        self.op = copy.op
        self.step_id = copy.step_id
        self.parent_ids = copy.parent_ids.copy()
        self.conclusion = copy.conclusion.copy()
        self.dep_class = copy.dep_class
        self.note = copy.note


struct JudgmentRecipe(Copyable, Movable):
    """Reconstructed, independently verified proof recipe with explicit dependency and evidence labels."""

    var verified: Bool
    var evidence_level: UInt8
    var ops: List[RecipeOp]
    var dependency_classes: List[UInt8]
    var external_claims: List[ExternalClaimRecord]
    var failure_reason: String

    def __init__(
        out self,
        verified: Bool,
        evidence_level: UInt8,
        var ops: List[RecipeOp],
        var dependency_classes: List[UInt8],
        var external_claims: List[ExternalClaimRecord],
        failure_reason: String = "",
    ):
        self.verified = verified
        self.evidence_level = evidence_level
        self.ops = ops^
        self.dependency_classes = dependency_classes^
        self.external_claims = external_claims^
        self.failure_reason = failure_reason

    def __init__(out self, *, copy: Self):
        self.verified = copy.verified
        self.evidence_level = copy.evidence_level
        self.ops = copy.ops.copy()
        self.dependency_classes = copy.dependency_classes.copy()
        self.external_claims = copy.external_claims.copy()
        self.failure_reason = copy.failure_reason

    def has_external_claims(self) -> Bool:
        return len(self.external_claims) > 0

    def has_dependency_class(self, cls: UInt8) -> Bool:
        for i in range(len(self.dependency_classes)):
            if self.dependency_classes[i] == cls:
                return True
        return False


def _lits_key(lits: List[Literal]) -> String:
    var cleaned = sort_and_dedup_lits(lits.copy())
    if cleaned[1]:
        return "__TAUT__"
    ref ls = cleaned[0]
    var out = String()
    for i in range(len(ls)):
        if i > 0:
            out += "|"
        if ls[i].negated:
            out += "~"
        out += String(Int(ls[i].atom))
    return out^


def _sorted_clause_keys(clauses: List[List[Literal]]) -> List[String]:
    """Return sorted deduplicated canonical clause keys for subset-cache provenance matching."""
    var keys = List[String](capacity=len(clauses))
    for i in range(len(clauses)):
        keys.append(_lits_key(clauses[i]))
    for i in range(1, len(keys)):
        var k = keys[i]
        var j = i - 1
        while j >= 0 and k < keys[j]:
            keys[j + 1] = keys[j]
            j -= 1
        keys[j + 1] = k
    var uniq = List[String](capacity=len(keys))
    for i in range(len(keys)):
        if i == 0 or keys[i] != keys[i - 1]:
            uniq.append(keys[i])
    return uniq^


def _is_subset_sorted_keys(core: List[String], query: List[String]) -> Bool:
    """True iff sorted key list `core` is a subset of sorted key list `query`."""
    var ci = 0
    var qi = 0
    while ci < len(core) and qi < len(query):
        if core[ci] == query[qi]:
            ci += 1
            qi += 1
        elif core[ci] > query[qi]:
            qi += 1
        else:
            return False
    return ci == len(core)


def _has_ext_core_subset(ext_cores: List[List[String]], qkeys: List[String]) -> Bool:
    for i in range(len(ext_cores)):
        if _is_subset_sorted_keys(ext_cores[i], qkeys):
            return True
    return False


def _has_proof_cycle(proof: MTProof, root: ProofId) raises -> Bool:
    """Iterative 3-color cycle & `step.id == index` check on `proof` reachable from `root`."""
    if Int(root) < 0 or Int(root) >= len(proof.steps):
        return True
    var color = Dict[ProofId, UInt8]()  # 1 = visiting (gray), 2 = done (black)
    var stack: List[Tuple[ProofId, Bool]] = [(root, False)]
    while len(stack) > 0:
        var item = stack.pop()
        var pid = item[0]
        var finishing = item[1]
        if Int(pid) < 0 or Int(pid) >= len(proof.steps):
            return True
        if proof.steps[Int(pid)].id != pid:
            return True
        if finishing:
            color[pid] = 2
            continue
        if pid in color:
            if color[pid] == 1:
                return True
            continue
        color[pid] = 1
        stack.append((pid, True))
        ref parents = proof.steps[Int(pid)].parents
        for i in range(len(parents) - 1, -1, -1):
            var pp = parents[i]
            if Int(pp) < 0 or Int(pp) >= len(proof.steps):
                return True
            if proof.steps[Int(pp)].id != pp:
                return True
            if pp in color:
                if color[pp] == 1:
                    return True
                continue
            stack.append((pp, False))
    return False


def _assump_key(parent_pid: ProofId, lit: Literal) -> String:
    return String(Int(parent_pid), ":", "1" if lit.negated else "0", ":", Int(lit.atom))


def _merge_assump_sets(
    a: List[String],
    b: List[String],
) -> List[String]:
    var out = a.copy()
    for i in range(len(b)):
        var found = False
        for j in range(len(out)):
            if out[j] == b[i]:
                found = True
                break
        if not found:
            out.append(b[i])
    return out^


def _remove_assump(a: List[String], target: String) -> List[String]:
    var out = List[String](capacity=len(a))
    for i in range(len(a)):
        if a[i] != target:
            out.append(a[i])
    return out^


def _contains_assump(a: List[String], target: String) -> Bool:
    for i in range(len(a)):
        if a[i] == target:
            return True
    return False


def _is_native_provable_axiom(name: String) -> Bool:
    """Axioms natively provable in `judgment_core` (ordered field, abs, min/max, sqrt Newton)."""
    return (
        name.startswith("leq_")
        or name.startswith("abs_")
        or name.startswith("max_")
        or name.startswith("min_")
        or name.startswith("sqrt_")
    )


def _lit_in_list(lit: Literal, lits: List[Literal]) -> Bool:
    for i in range(len(lits)):
        if lits[i] == lit:
            return True
    return False


def _terms_alpha_match(
    arena: TermArena,
    t1: TermId,
    t2: TermId,
    mut fwd: Dict[VarId, VarId],
    mut rev: Dict[VarId, VarId],
) raises -> Bool:
    """Iterative bijective variable-renaming check between `t1` and `t2`."""
    var stack: List[Tuple[TermId, TermId]] = [(t1, t2)]
    while len(stack) > 0:
        var pair = stack.pop()
        var a = pair[0]
        var b = pair[1]
        ref na = arena.nodes[Int(a)]
        ref nb = arena.nodes[Int(b)]
        if na.kind != nb.kind:
            return False
        if na.kind == KIND_VAR:
            var va = na.data
            var vb = nb.data
            if va in fwd:
                if fwd[va] != vb:
                    return False
            else:
                if vb in rev:
                    return False
                fwd[va] = vb
                rev[vb] = va
        elif na.kind == KIND_RAT:
            if a != b:
                return False
        else:
            if na.sym != nb.sym or na.arity != nb.arity:
                return False
            var ar = Int(na.arity)
            var sa = Int(na.data)
            var sb = Int(nb.data)
            for k in range(ar - 1, -1, -1):
                stack.append((arena.arg_pool[sa + k], arena.arg_pool[sb + k]))
    return True


def _lits_alpha_match(
    arena: TermArena,
    l1: Literal,
    l2: Literal,
    mut fwd: Dict[VarId, VarId],
    mut rev: Dict[VarId, VarId],
) raises -> Bool:
    """True iff `l1` and `l2` match under a consistent bijective variable renaming (modulo `=` symmetry)."""
    if l1.negated != l2.negated:
        return False
    var f1 = fwd.copy()
    var r1 = rev.copy()
    if _terms_alpha_match(arena, l1.atom, l2.atom, f1, r1):
        fwd = f1^
        rev = r1^
        return True
    if (arena.is_app(l1.atom) and arena.nodes[Int(l1.atom)].sym == SYM_EQ and Int(arena.nodes[Int(l1.atom)].arity) == 2
            and arena.is_app(l2.atom) and arena.nodes[Int(l2.atom)].sym == SYM_EQ and Int(arena.nodes[Int(l2.atom)].arity) == 2):
        var f2 = fwd.copy()
        var r2 = rev.copy()
        if (_terms_alpha_match(arena, arena.arg(l1.atom, 0), arena.arg(l2.atom, 1), f2, r2)
                and _terms_alpha_match(arena, arena.arg(l1.atom, 1), arena.arg(l2.atom, 0), f2, r2)):
            fwd = f2^
            rev = r2^
            return True
    return False


struct _AlphaState(Copyable, Movable):
    var idx: Int
    var used: List[Bool]
    var fwd: Dict[VarId, VarId]
    var rev: Dict[VarId, VarId]

    def __init__(
        out self,
        idx: Int,
        var used: List[Bool],
        var fwd: Dict[VarId, VarId],
        var rev: Dict[VarId, VarId],
    ):
        self.idx = idx
        self.used = used^
        self.fwd = fwd^
        self.rev = rev^

    def __init__(out self, *, copy: Self):
        self.idx = copy.idx
        self.used = copy.used.copy()
        self.fwd = copy.fwd.copy()
        self.rev = copy.rev.copy()


def _clauses_alpha_equiv(
    arena: TermArena,
    c1: List[Literal],
    c2: List[Literal],
) raises -> Bool:
    """Strictly iterative check whether deduplicated `c1` and `c2` are clause variants
    (1-to-1 literal bijection + bijective variable renaming modulo `SYM_EQ` symmetry).
    """
    var d1 = sort_and_dedup_lits(c1.copy())
    var d2 = sort_and_dedup_lits(c2.copy())
    if d1[1] or d2[1]:
        return False
    ref a = d1[0]
    ref b = d2[0]
    var n = len(a)
    if n != len(b):
        return False
    if n == 0:
        return True
    if _lits_key(a) == _lits_key(b):
        return True
    if n > 16:
        return False

    var init_used = List[Bool](capacity=n)
    for _ in range(n):
        init_used.append(False)
    var stack = List[_AlphaState]()
    stack.append(_AlphaState(0, init_used^, Dict[VarId, VarId](), Dict[VarId, VarId]()))
    var steps = 0
    while len(stack) > 0 and steps < 256:
        steps += 1
        var st = stack.pop()
        if st.idx == n:
            return True
        ref la = a[st.idx]
        for j in range(n):
            if st.used[j]:
                continue
            var nf = st.fwd.copy()
            var nr = st.rev.copy()
            if _lits_alpha_match(arena, la, b[j], nf, nr):
                var nu = st.used.copy()
                nu[j] = True
                stack.append(_AlphaState(st.idx + 1, nu^, nf^, nr^))
    return False


def _matches_expected_arith(
    mut arena: TermArena,
    lits: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """True iff `lits` matches `expected_lits` (directly or up to bijective alpha-equivalence
    and `SYM_EQ` symmetry) either raw or after `simplify_clause_arith` (`ground_only=False`/`True`).
    """
    if _lits_key(lits) == expected_key or _clauses_alpha_equiv(arena, lits, expected_lits):
        return True
    var simp = simplify_clause_arith(arena, lits)
    if simp and (_lits_key(simp.value()) == expected_key or _clauses_alpha_equiv(arena, simp.value(), expected_lits)):
        return True
    var simp_g = simplify_clause_arith(arena, lits, ground_only=True)
    if simp_g and (_lits_key(simp_g.value()) == expected_key or _clauses_alpha_equiv(arena, simp_g.value(), expected_lits)):
        return True
    return False


def _verify_resolve_step(
    mut arena: TermArena,
    p0: List[Literal],
    p1: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether ANY valid binary resolution of `p0` and `p1` produces `expected_lits`."""
    var c1 = Clause(0, p1.copy(), List[Int32](), False, 0.0, 0)
    var p1_ren = rename_clause_apart(arena, c1)
    for i in range(len(p0)):
        ref lg = p0[i]
        if not arena.is_app(lg.atom):
            continue
        for j in range(len(p1_ren)):
            ref lp = p1_ren[j]
            if lg.negated == lp.negated:
                continue
            if not arena.is_app(lp.atom):
                continue
            if arena.nodes[Int(lg.atom)].sym != arena.nodes[Int(lp.atom)].sym:
                continue
            var lp_atoms: List[TermId] = [lp.atom]
            if arena.nodes[Int(lp.atom)].sym == SYM_EQ and Int(arena.nodes[Int(lp.atom)].arity) == 2:
                var sym_eq = arena.mk_binary(SYM_EQ, arena.arg(lp.atom, 1), arena.arg(lp.atom, 0))
                if sym_eq != lp.atom:
                    lp_atoms.append(sym_eq)
            for la_i in range(len(lp_atoms)):
                var subst = Subst()
                if not arena.unify(lg.atom, lp_atoms[la_i], subst):
                    continue
                var res = List[Literal](capacity=len(p0) + len(p1_ren) - 2)
                for k in range(len(p0)):
                    if k != i:
                        res.append(Literal(p0[k].negated, arena.apply_subst(p0[k].atom, subst)))
                for k in range(len(p1_ren)):
                    if k != j:
                        res.append(Literal(p1_ren[k].negated, arena.apply_subst(p1_ren[k].atom, subst)))
                if _matches_expected_arith(arena, res, expected_lits, expected_key):
                    return True
    return False


def _verify_paramod_step(
    mut arena: TermArena,
    eq_lits: List[Literal],
    tgt_lits: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether paramodulating a positive equation from `eq_lits` into `tgt_lits`
    (either at a single subterm path or across all occurrences of the unified subterm) yields `expected_lits`.
    """
    var c_eq = Clause(0, eq_lits.copy(), List[Int32](), False, 0.0, 0)
    var e_ren = rename_clause_apart(arena, c_eq)
    for ei in range(len(e_ren)):
        ref le = e_ren[ei]
        if (le.negated or not arena.is_app(le.atom)
                or arena.nodes[Int(le.atom)].sym != SYM_EQ
                or Int(arena.nodes[Int(le.atom)].arity) != 2):
            continue
        var lhs = arena.arg(le.atom, 0)
        var rhs = arena.arg(le.atom, 1)
        var dirs: List[Tuple[TermId, TermId]] = [(lhs, rhs), (rhs, lhs)]
        for d in range(2):
            var from_t = dirs[d][0]
            var to_t = dirs[d][1]
            for ti in range(len(tgt_lits)):
                var sub_paths = arena.collect_nonvar_paths(tgt_lits[ti].atom)
                for si in range(len(sub_paths)):
                    ref path = sub_paths[si][0]
                    var sub = sub_paths[si][1]
                    if arena.is_app(from_t):
                        if not arena.is_app(sub) or arena.nodes[Int(sub)].sym != arena.nodes[Int(from_t)].sym:
                            continue
                    elif arena.is_rat(from_t):
                        if sub != from_t:
                            continue
                    var subst = Subst()
                    if not arena.unify(from_t, sub, subst):
                        continue
                    var tgt_sub_atom = arena.apply_subst(tgt_lits[ti].atom, subst)
                    var sub_inst = arena.apply_subst(sub, subst)
                    var to_inst = arena.apply_subst(to_t, subst)
                    var repl_variants: List[TermId] = [
                        arena.replace_at_path(tgt_sub_atom, path, to_inst),
                        arena.replace_subterm(tgt_sub_atom, sub_inst, to_inst),
                    ]
                    for vi in range(len(repl_variants)):
                        var out = List[Literal](capacity=len(e_ren) + len(tgt_lits) - 1)
                        out.append(Literal(tgt_lits[ti].negated, repl_variants[vi]))
                        for k in range(len(tgt_lits)):
                            if k != ti:
                                out.append(Literal(tgt_lits[k].negated, arena.apply_subst(tgt_lits[k].atom, subst)))
                        for k in range(len(e_ren)):
                            if k != ei:
                                out.append(Literal(e_ren[k].negated, arena.apply_subst(e_ren[k].atom, subst)))
                        if _matches_expected_arith(arena, out, expected_lits, expected_key):
                            return True
    return False


def _verify_neq_conv_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether using an in-clause negative equality `~(l = r)` to rewrite
    a sibling literal in `p0` yields `expected_lits` (`Rewrite.sml:272-397` `mkNeqConvs`).
    """
    for ni in range(len(p0)):
        ref nlit = p0[ni]
        if not nlit.negated or not arena.is_app(nlit.atom) or arena.nodes[Int(nlit.atom)].sym != SYM_EQ:
            continue
        if Int(arena.nodes[Int(nlit.atom)].arity) != 2:
            continue
        var l = arena.arg(nlit.atom, 0)
        var r = arena.arg(nlit.atom, 1)
        var dirs: List[Tuple[TermId, TermId]] = [(l, r), (r, l)]
        for d in range(2):
            var from_t = dirs[d][0]
            var to_t = dirs[d][1]
            for ki in range(len(p0)):
                if ki == ni:
                    continue
                var new_atom = arena.replace_subterm(p0[ki].atom, from_t, to_t)
                if new_atom == p0[ki].atom:
                    continue
                var out = p0.copy()
                out[ki] = Literal(p0[ki].negated, new_atom)
                if _matches_expected_arith(arena, out, expected_lits, expected_key):
                    return True
    return False


def _verify_factor_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether unifying two same-sign literals of `p0` (including symmetric
    `SYM_EQ` orientation, `Rule.sml:702`) yields `expected_lits`.
    """
    for i in range(len(p0)):
        ref li = p0[i]
        if not arena.is_app(li.atom):
            continue
        var sym_i = arena.nodes[Int(li.atom)].sym
        var is_eq = (sym_i == SYM_EQ and Int(arena.nodes[Int(li.atom)].arity) == 2)
        for j in range(i + 1, len(p0)):
            ref lj = p0[j]
            if li.negated != lj.negated or not arena.is_app(lj.atom):
                continue
            if sym_i != arena.nodes[Int(lj.atom)].sym:
                continue
            var n_orient = 2 if (is_eq and Int(arena.nodes[Int(lj.atom)].arity) == 2) else 1
            for ori in range(n_orient):
                var subst = Subst()
                var ok: Bool
                if ori == 0:
                    ok = arena.unify(li.atom, lj.atom, subst)
                else:
                    var l1 = arena.arg(li.atom, 0)
                    var r1 = arena.arg(li.atom, 1)
                    var l2 = arena.arg(lj.atom, 0)
                    var r2 = arena.arg(lj.atom, 1)
                    ok = (l2 != r2) and arena.unify(l1, r2, subst) and arena.unify(r1, l2, subst)
                if not ok:
                    continue
                var out = List[Literal](capacity=len(p0) - 1)
                for k in range(len(p0)):
                    if k != j:
                        out.append(Literal(p0[k].negated, arena.apply_subst(p0[k].atom, subst)))
                if _matches_expected_arith(arena, out, expected_lits, expected_key):
                    return True
    return False


def _verify_refl_resolve_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether unifying `lhs = rhs` in a negative equality literal yields `expected_lits`
    (covers both reflexivity resolution and `Rule.expandAbbrevs`).
    """
    for i in range(len(p0)):
        ref lit = p0[i]
        if (not lit.negated or not arena.is_app(lit.atom)
                or arena.nodes[Int(lit.atom)].sym != SYM_EQ
                or Int(arena.nodes[Int(lit.atom)].arity) != 2):
            continue
        var lhs = arena.arg(lit.atom, 0)
        var rhs = arena.arg(lit.atom, 1)
        var subst = Subst()
        if not arena.unify(lhs, rhs, subst):
            continue
        var out = List[Literal](capacity=len(p0) - 1)
        for k in range(len(p0)):
            if k != i:
                out.append(Literal(p0[k].negated, arena.apply_subst(p0[k].atom, subst)))
        if _matches_expected_arith(arena, out, expected_lits, expected_key):
            return True
    return False


def _fail_recipe(reason: String) -> JudgmentRecipe:
    return JudgmentRecipe(
        False,
        EVIDENCE_UNCHECKED,
        List[RecipeOp](),
        List[UInt8](),
        List[ExternalClaimRecord](),
        reason,
    )


def reconstruct_recipe(
    mut arena: TermArena,
    negated_goal_clauses: List[List[Literal]],
    proof: MTProof,
    proof_root: ProofId,
    extra_axioms: List[AxiomDef] = List[AxiomDef](),
) raises -> JudgmentRecipe:
    """Independently verify every step in `proof.extract_cone(proof_root)` and compile a `JudgmentRecipe`.

    Tags every step with exact `EvidenceLevel` and `DependencyClass` metadata (explicitly marking
    any `z3_mojo` obligation as `DEP_EXTERNAL`) and rejects any tampered or invalid proof step.
    """
    if _has_proof_cycle(proof, proof_root):
        return _fail_recipe("Proof DAG contains a cycle or out-of-bounds parent")

    var cone = proof.extract_cone(proof_root)
    if len(cone) == 0:
        return _fail_recipe("Empty proof cone")

    # Root must conclude the empty clause `$false`.
    ref root_step = cone[len(cone) - 1]
    if root_step.id != proof_root or len(root_step.conclusion) != 0:
        return _fail_recipe("Proof root does not conclude the empty clause []")

    # 1. Build allowed goal-assumption key table.
    var goal_keys = Dict[String, Bool]()
    for i in range(len(negated_goal_clauses)):
        var raw_k = _lits_key(negated_goal_clauses[i])
        if raw_k != "__TAUT__":
            goal_keys[raw_k] = True
        var simp = simplify_clause_arith(arena, negated_goal_clauses[i])
        if simp:
            var sk = _lits_key(simp.value())
            if sk != "__TAUT__":
                goal_keys[sk] = True
        var simp_g = simplify_clause_arith(arena, negated_goal_clauses[i], ground_only=True)
        if simp_g:
            var sgk = _lits_key(simp_g.value())
            if sgk != "__TAUT__":
                goal_keys[sgk] = True

    # 2. Build registered audited axiom tables: keep built-in axioms separate from user `extra_axioms`
    #    so user axioms can never spoof native `DEP_THEOREM` provenance via name collisions.
    var builtin_axioms = auto_include_axioms(arena, negated_goal_clauses, tier=1)
    var builtin_key_to_name = Dict[String, String]()
    for i in range(len(builtin_axioms)):
        var cleaned = simplify_clause_eq_rules(arena, builtin_axioms[i].lits.copy())
        if not cleaned[1]:
            var bk = _lits_key(cleaned[0])
            if bk != "__TAUT__":
                builtin_key_to_name[bk] = builtin_axioms[i].name
    var extra_key_to_name = Dict[String, String]()
    for i in range(len(extra_axioms)):
        var cleaned = simplify_clause_eq_rules(arena, extra_axioms[i].lits.copy())
        if not cleaned[1]:
            var ek = _lits_key(cleaned[0])
            if ek != "__TAUT__":
                extra_key_to_name[ek] = extra_axioms[i].name

    # 3. Walk cone in topological order, independently re-checking every single step and
    #    tracking undischarged `INF_CASE_SPLIT` assumptions per step!
    var verified_lits = Dict[ProofId, List[Literal]]()
    var step_assumptions = Dict[ProofId, List[String]]()
    var ops = List[RecipeOp](capacity=len(cone))
    var dep_flags = Dict[UInt8, Bool]()
    var ext_claims = List[ExternalClaimRecord]()
    var checker_rcf = RCFEngine(rlimit=200_000, tlimit_ms=1000)
    var ext_unsat_cores = List[List[String]]()

    for ci in range(len(cone)):
        ref st = cone[ci]
        if Int(st.id) < 0 or Int(st.id) >= len(proof.steps) or proof.steps[Int(st.id)].id != st.id:
            return _fail_recipe(String("Step ", Int(st.id), ": mismatched step id in proof table"))
        if st.id in verified_lits:
            return _fail_recipe(String("Step ", Int(st.id), ": duplicate step id in proof cone"))
        var exp_key = _lits_key(st.conclusion)
        if exp_key == "__TAUT__":
            return _fail_recipe(String("Step ", Int(st.id), ": refutation step concludes a tautology"))

        # Every parent MUST already have been verified earlier in the topological cone.
        var cur_assumps = List[String]()
        for pi in range(len(st.parents)):
            if st.parents[pi] not in verified_lits:
                return _fail_recipe(String("Step ", Int(st.id), ": parent ", Int(st.parents[pi]), " not verified"))
            cur_assumps = _merge_assump_sets(cur_assumps, step_assumptions[st.parents[pi]])

        if st.rule == INF_ASSUME:
            if len(st.parents) != 0:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_ASSUME must have 0 parents"))
            if exp_key not in goal_keys:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_ASSUME does not match any goal assumption"))
            ops.append(RecipeOp(OP_ASSUME, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_AXIOM:
            if len(st.parents) != 0:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_AXIOM must have 0 parents"))
            if exp_key in builtin_key_to_name:
                var ax_name = builtin_key_to_name[exp_key]
                if _is_native_provable_axiom(ax_name):
                    ops.append(RecipeOp(OP_THEOREM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, ax_name))
                    dep_flags[DEP_THEOREM] = True
                else:
                    ops.append(RecipeOp(OP_AUDITED_BOUND, st.id, st.parents.copy(), st.conclusion.copy(), DEP_IMPORTED_STATEMENT, ax_name))
                    dep_flags[DEP_IMPORTED_STATEMENT] = True
            elif exp_key in extra_key_to_name:
                var ax_name = extra_key_to_name[exp_key]
                ops.append(RecipeOp(OP_AUDITED_BOUND, st.id, st.parents.copy(), st.conclusion.copy(), DEP_IMPORTED_STATEMENT, ax_name))
                dep_flags[DEP_IMPORTED_STATEMENT] = True
            else:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_AXIOM '", st.note, "' is not a registered audited axiom"))

        elif st.rule == INF_RESOLVE:
            if len(st.parents) != 2:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_RESOLVE requires exactly 2 parents"))
            var p0 = verified_lits[st.parents[0]].copy()
            var p1 = verified_lits[st.parents[1]].copy()
            if not _verify_resolve_step(arena, p0, p1, st.conclusion, exp_key):
                return _fail_recipe(String("Step ", Int(st.id), ": INF_RESOLVE conclusion does not follow from parents"))
            ops.append(RecipeOp(OP_RESOLVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_EQUALITY:
            if st.note == "neq_conv":
                if len(st.parents) != 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY neq_conv requires 1 parent"))
                var p0 = verified_lits[st.parents[0]].copy()
                if not _verify_neq_conv_step(arena, p0, st.conclusion, exp_key):
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY neq_conv check failed"))
            else:
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY requires exactly 2 parents"))
                var p0 = verified_lits[st.parents[0]].copy()
                var p1 = verified_lits[st.parents[1]].copy()
                if not _verify_paramod_step(arena, p0, p1, st.conclusion, exp_key):
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY paramodulation check failed"))
            ops.append(RecipeOp(OP_PARAMOD, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_SUBST:
            if len(st.parents) != 1:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SUBST requires 1 parent"))
            var p0 = verified_lits[st.parents[0]].copy()
            if not _verify_factor_step(arena, p0, st.conclusion, exp_key):
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SUBST factor verification failed"))
            ops.append(RecipeOp(OP_RESOLVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_REFL:
            if len(st.parents) != 1:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_REFL requires 1 parent"))
            var p0 = verified_lits[st.parents[0]].copy()
            if not _verify_refl_resolve_step(arena, p0, st.conclusion, exp_key):
                return _fail_recipe(String("Step ", Int(st.id), ": INF_REFL reflexivity resolution check failed"))
            ops.append(RecipeOp(OP_RESOLVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_SPLIT:
            if len(st.parents) != 1:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SPLIT requires 1 parent"))
            var p0 = verified_lits[st.parents[0]].copy()
            var matched = False
            for li in range(len(p0)):
                var single: List[Literal] = [p0[li]]
                var branches: List[List[Literal]]
                if st.note == "equals_split":
                    branches = equals_split_clause(arena, single, skip_piecewise=False)
                elif st.note == "square_split":
                    branches = square_split_clause(arena, single)
                elif st.note == "quotient_split":
                    branches = quotient_zero_split_clause(arena, single)
                else:
                    branches = product_split_clause(arena, single)
                for bi in range(len(branches)):
                    var full_br = branches[bi].copy()
                    for k in range(len(p0)):
                        if k != li:
                            full_br.append(p0[k])
                    if _matches_expected_arith(arena, full_br, st.conclusion, exp_key):
                        matched = True
                        break
                if matched:
                    break
            if not matched:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SPLIT does not match any split branch"))
            ops.append(RecipeOp(OP_PRODUCT_SPLIT, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, st.note))
            dep_flags[DEP_THEOREM] = True

        elif st.rule == INF_CASE_SPLIT:
            if st.note == "split_left":
                if len(st.parents) != 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": split_left requires 1 parent"))
                var p0 = verified_lits[st.parents[0]].copy()
                # Case splitting is ONLY sound on ground clauses (not universally quantified clauses!).
                for gi in range(len(p0)):
                    if not arena.is_ground(p0[gi].atom):
                        return _fail_recipe(String("Step ", Int(st.id), ": split_left parent clause must be ground"))
                var matched_idx = -1
                for li in range(len(p0)):
                    var unit: List[Literal] = [p0[li]]
                    if _matches_expected_arith(arena, unit, st.conclusion, exp_key):
                        matched_idx = li
                        break
                if matched_idx < 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": split_left literal not in parent"))
                # Record undischarged hypothesis `(parent_pid, p0[matched_idx])` on this branch!
                var ak: List[String] = [_assump_key(st.parents[0], p0[matched_idx])]
                cur_assumps = _merge_assump_sets(step_assumptions[st.parents[0]], ak)
            elif st.note == "split_learn" or st.note == "split_right":
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " requires 2 parents"))
                var p0 = verified_lits[st.parents[0]].copy()
                for gi in range(len(p0)):
                    if not arena.is_ground(p0[gi].atom):
                        return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " parent clause must be ground"))
                var p_empty = verified_lits[st.parents[1]].copy()
                if len(p_empty) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " second parent must be empty clause []"))
                ref empty_assumps = step_assumptions[st.parents[1]]
                var matched_idx = -1
                if st.note == "split_learn":
                    for li in range(len(p0)):
                        var neg_u: List[Literal] = [p0[li].negate()]
                        if _matches_expected_arith(arena, neg_u, st.conclusion, exp_key):
                            var cand_ak = _assump_key(st.parents[0], p0[li])
                            if matched_idx < 0 or _contains_assump(empty_assumps, cand_ak):
                                matched_idx = li
                                if _contains_assump(empty_assumps, cand_ak):
                                    break
                else:
                    for li in range(len(p0)):
                        var rest = List[Literal](capacity=len(p0) - 1)
                        for k in range(len(p0)):
                            if k != li:
                                rest.append(p0[k])
                        if _matches_expected_arith(arena, rest, st.conclusion, exp_key):
                            var cand_ak = _assump_key(st.parents[0], p0[li])
                            if matched_idx < 0 or _contains_assump(empty_assumps, cand_ak):
                                matched_idx = li
                                if _contains_assump(empty_assumps, cand_ak):
                                    break
                if matched_idx < 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " does not match parent split discharge"))
                # Discharge ONLY `(parents[0], p0[matched_idx])` from `parents[1]`'s assumptions!
                var discharged = _remove_assump(empty_assumps, _assump_key(st.parents[0], p0[matched_idx]))
                cur_assumps = _merge_assump_sets(step_assumptions[st.parents[0]], discharged)
            elif st.note == "right_collapse":
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse requires 2 parents"))
                if len(st.conclusion) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse conclusion must be empty clause []"))
                var p0 = verified_lits[st.parents[0]].copy()
                var p1 = verified_lits[st.parents[1]].copy()
                if len(p0) != 0 or len(p1) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse parents must both be empty clauses []"))
                # `parents[1]` already proved `[]` after discharging the split via `split_right`/`split_learn`;
                # inherit `parents[1]`'s exact undischarged assumptions without allowing any discharge here.
                cur_assumps = step_assumptions[st.parents[1]].copy()
            else:
                return _fail_recipe(String("Step ", Int(st.id), ": unknown INF_CASE_SPLIT note '", st.note, "'"))
            ops.append(RecipeOp(OP_CASE_SPLIT, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_DECISION:
            if st.note == "sturm_sf_bound":
                if len(st.parents) != 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": sturm_sf_bound requires 1 parent"))
                var p0 = verified_lits[st.parents[0]].copy()
                var bounds = sturm_deduce_sf_bounds(arena, p0)
                var matched = False
                for bi in range(len(bounds)):
                    if _matches_expected_arith(arena, bounds[bi], st.conclusion, exp_key):
                        matched = True
                        break
                if not matched:
                    return _fail_recipe(String("Step ", Int(st.id), ": sturm_sf_bound verification failed"))
                ops.append(RecipeOp(OP_RCF_NATIVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, st.note))
                dep_flags[DEP_THEOREM] = True

            elif st.note == "alg_lit_del":
                if len(st.parents) < 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del requires >= 1 parent"))
                var base_lits = verified_lits[st.parents[len(st.parents) - 1]].copy()
                # Every surviving literal in `st.conclusion` MUST belong to `base_lits`.
                for li in range(len(st.conclusion)):
                    if not _lit_in_list(st.conclusion[li], base_lits):
                        return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del fabricated literal not in parent"))
                var alg_ctx = List[List[Literal]]()
                for pi in range(len(st.parents) - 1):
                    var apl = verified_lits[st.parents[pi]].copy()
                    for ali in range(len(apl)):
                        if not apl[ali].is_algebraic(arena, ground_only=False):
                            return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del premise is not algebraic"))
                    alg_ctx.append(apl^)

                # Verify every deleted literal `L in base_lits \ st.conclusion` is UNSAT given `alg_ctx` & `~surviving_alg`.
                var used_ext = False
                for li in range(len(base_lits)):
                    var bl = base_lits[li]
                    if _lit_in_list(bl, st.conclusion):
                        continue
                    if not bl.is_algebraic(arena, ground_only=False):
                        return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del deleted non-algebraic literal"))
                    var q = alg_ctx.copy()
                    var target_u: List[Literal] = [bl]
                    q.append(target_u^)
                    for si in range(len(st.conclusion)):
                        if st.conclusion[si].is_algebraic(arena, ground_only=False):
                            var neg_u: List[Literal] = [st.conclusion[si].negate()]
                            q.append(neg_u^)
                    var qkeys = _sorted_clause_keys(q)
                    var smt_before = checker_rcf.stats.smt_calls
                    if checker_rcf.check_sat_with_vars(arena, q) != RCF_UNSAT:
                        return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del deleted literal is NOT RCF-unsat"))
                    if checker_rcf.stats.smt_calls > smt_before:
                        ext_unsat_cores.append(qkeys^)
                        used_ext = True
                    elif _has_ext_core_subset(ext_unsat_cores, qkeys):
                        used_ext = True
                if used_ext:
                    ops.append(RecipeOp(OP_RCF_EXTERNAL_CLAIM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_EXTERNAL, st.note))
                    dep_flags[DEP_EXTERNAL] = True
                    ext_claims.append(ExternalClaimRecord("z3_mojo:QF_NRA", st.id, "alg_lit_del"))
                else:
                    ops.append(RecipeOp(OP_RCF_NATIVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, st.note))
                    dep_flags[DEP_THEOREM] = True

            elif st.note == "rcf_contradiction":
                if len(st.conclusion) != 0 or len(st.parents) < 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction requires >= 1 parent and [] conclusion"))
                var q = List[List[Literal]](capacity=len(st.parents))
                for pi in range(len(st.parents)):
                    var pl = verified_lits[st.parents[pi]].copy()
                    if len(pl) == 0:
                        return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction received empty premise"))
                    for li in range(len(pl)):
                        if not pl[li].is_algebraic(arena, ground_only=True):
                            return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction premise contains non-ground or non-algebraic literal"))
                    q.append(pl^)
                var qkeys = _sorted_clause_keys(q)
                var smt_before = checker_rcf.stats.smt_calls
                if checker_rcf.check_sat(arena, q) != RCF_UNSAT:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction premises are NOT RCF-unsat"))
                var used_ext = False
                if checker_rcf.stats.smt_calls > smt_before:
                    ext_unsat_cores.append(qkeys^)
                    used_ext = True
                elif _has_ext_core_subset(ext_unsat_cores, qkeys):
                    used_ext = True
                if used_ext:
                    ops.append(RecipeOp(OP_RCF_EXTERNAL_CLAIM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_EXTERNAL, st.note))
                    dep_flags[DEP_EXTERNAL] = True
                    ext_claims.append(ExternalClaimRecord("z3_mojo:QF_NRA", st.id, "rcf_contradiction"))
                else:
                    ops.append(RecipeOp(OP_RCF_NATIVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, st.note))
                    dep_flags[DEP_THEOREM] = True
            elif st.note == "rcf_univ_contradiction":
                if len(st.conclusion) != 0 or len(st.parents) < 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_univ_contradiction requires >= 1 parent and [] conclusion"))
                var alg_ctx = List[List[Literal]]()
                var univ_ctx = List[List[Literal]]()
                for pi in range(len(st.parents)):
                    var pl = verified_lits[st.parents[pi]].copy()
                    if len(pl) == 0:
                        return _fail_recipe(String("Step ", Int(st.id), ": rcf_univ_contradiction received empty premise"))
                    var all_gnd = True
                    for li in range(len(pl)):
                        if not pl[li].is_algebraic(arena, ground_only=False):
                            return _fail_recipe(String("Step ", Int(st.id), ": rcf_univ_contradiction premise contains non-algebraic literal"))
                        if not arena.is_ground(pl[li].atom):
                            all_gnd = False
                    if all_gnd:
                        alg_ctx.append(pl^)
                    else:
                        univ_ctx.append(pl^)
                var ok_u = False
                if len(univ_ctx) == 1:
                    ok_u = checker_rcf.check_univ_clause_false(arena, univ_ctx[0], alg_ctx)
                elif len(univ_ctx) >= 2:
                    ok_u = checker_rcf.check_univ_clauses_false(arena, univ_ctx, alg_ctx)
                if not ok_u:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_univ_contradiction verification failed"))
                ops.append(RecipeOp(OP_RCF_EXTERNAL_CLAIM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_EXTERNAL, st.note))
                dep_flags[DEP_EXTERNAL] = True
                ext_claims.append(ExternalClaimRecord("z3_mojo:NRA", st.id, "rcf_univ_contradiction"))
            else:
                return _fail_recipe(String("Step ", Int(st.id), ": unknown INF_DECISION note '", st.note, "'"))
        else:
            return _fail_recipe(String("Step ", Int(st.id), ": unsupported inference rule ", Int(st.rule)))

        verified_lits[st.id] = st.conclusion.copy()
        step_assumptions[st.id] = cur_assumps^

    # Proof root MUST have zero undischarged case-split assumptions!
    if proof_root not in step_assumptions or len(step_assumptions[proof_root]) != 0:
        return _fail_recipe("Proof root has undischarged case-split assumptions")

    # Collect sorted distinct `DependencyClass` codes.
    var cls_order: List[UInt8] = [DEP_CORE, DEP_PROFILE_AXIOM, DEP_THEOREM, DEP_IMPORTED_STATEMENT, DEP_EXTERNAL]
    var dep_list = List[UInt8]()
    for i in range(len(cls_order)):
        if cls_order[i] in dep_flags:
            dep_list.append(cls_order[i])

    return JudgmentRecipe(
        True,
        EVIDENCE_CHECKED,
        ops^,
        dep_list^,
        ext_claims^,
        "",
    )
