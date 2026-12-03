"""Gates MT-G6 & MT-G8: Independent `MTProof` cone verifier and `judgment_shell`-compatible Recipe compiler.

This module sits strictly outside the trusted kernel (`judgment_core`) and imports ZERO private `_`
kernel/termbank APIs. It walks the topological cone of a `MTProof` refutation DAG from leaves to
root, independently re-checking every single inference step (`ASSUME`, `AXIOM`, `RESOLVE`,
`EQUALITY`, `SPLIT`, `CASE_SPLIT`, `DECISION`) and classifying exact `DependencyClass` and
`EvidenceLevel` labels matching `judgment_shell.dependency_class`.
"""

from std.collections import Dict
from metitarski.term import TermArena, TermId, Subst, KIND_APP, SYM_EQ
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
    ref ls = cleaned[0]
    var out = String()
    for i in range(len(ls)):
        if i > 0:
            out += "|"
        if ls[i].negated:
            out += "~"
        out += String(Int(ls[i].atom))
    return out^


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


def _matches_expected_arith(
    mut arena: TermArena,
    lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """True iff `lits` matches `expected_key` directly or after `simplify_clause_arith`
    (with either `ground_only=False` or `ground_only=True`, matching `prover.mojo:679`).
    """
    if _lits_key(lits) == expected_key:
        return True
    var simp = simplify_clause_arith(arena, lits)
    if simp and _lits_key(simp.value()) == expected_key:
        return True
    var simp_g = simplify_clause_arith(arena, lits, ground_only=True)
    if simp_g and _lits_key(simp_g.value()) == expected_key:
        return True
    return False


def _verify_resolve_step(
    mut arena: TermArena,
    p0: List[Literal],
    p1: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether ANY valid binary resolution of `p0` and `p1` produces `expected_key`."""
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
                if _matches_expected_arith(arena, res, expected_key):
                    return True
    return False


def _verify_paramod_step(
    mut arena: TermArena,
    eq_lits: List[Literal],
    tgt_lits: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether paramodulating a positive equation from `eq_lits` into `tgt_lits`
    (either at a single subterm path or across all occurrences of the unified subterm) yields `expected_key`.
    """
    var c_eq = Clause(0, eq_lits.copy(), List[Int32](), False, 0.0, 0)
    var e_ren = rename_clause_apart(arena, c_eq)
    for ei in range(len(e_ren)):
        ref le = e_ren[ei]
        if le.negated or not arena.is_app(le.atom) or arena.nodes[Int(le.atom)].sym != SYM_EQ:
            continue
        var lhs = arena.arg(le.atom, 0)
        var rhs = arena.arg(le.atom, 1)
        var dirs: List[Tuple[TermId, TermId]] = [(lhs, rhs), (rhs, lhs)]
        for d in range(2):
            var from_t = dirs[d][0]
            var to_t = dirs[d][1]
            if arena.is_var(from_t):
                continue
            for ti in range(len(tgt_lits)):
                var sub_paths = arena.collect_nonvar_paths(tgt_lits[ti].atom)
                for si in range(len(sub_paths)):
                    ref path = sub_paths[si][0]
                    var sub = sub_paths[si][1]
                    if arena.nodes[Int(sub)].sym != arena.nodes[Int(from_t)].sym:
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
                        if _matches_expected_arith(arena, out, expected_key):
                            return True
    return False


def _verify_neq_conv_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether using an in-clause negative equality `~(l = r)` to rewrite
    a sibling literal in `p0` yields `expected_key` (`Rewrite.sml:272-397` `mkNeqConvs`).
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
                if _lits_key(out) == expected_key:
                    return True
                var simp = simplify_clause_arith(arena, out)
                if simp and _lits_key(simp.value()) == expected_key:
                    return True
                var simp_g = simplify_clause_arith(arena, out, ground_only=True)
                if simp_g and _lits_key(simp_g.value()) == expected_key:
                    return True
    return False


def _verify_factor_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether unifying two same-sign literals of `p0` (including symmetric
    `SYM_EQ` orientation, `Rule.sml:702`) yields `expected_key`.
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
                if _lits_key(out) == expected_key:
                    return True
                var simp = simplify_clause_arith(arena, out)
                if simp and _lits_key(simp.value()) == expected_key:
                    return True
                var simp_g = simplify_clause_arith(arena, out, ground_only=True)
                if simp_g and _lits_key(simp_g.value()) == expected_key:
                    return True
    return False


def _verify_refl_resolve_step(
    mut arena: TermArena,
    p0: List[Literal],
    expected_key: String,
) raises -> Bool:
    """Independently check whether unifying `lhs = rhs` in a negative equality literal yields `expected_key`
    (covers both reflexivity resolution and `Rule.expandAbbrevs`).
    """
    for i in range(len(p0)):
        ref lit = p0[i]
        if not lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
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
        if _lits_key(out) == expected_key:
            return True
        var simp = simplify_clause_arith(arena, out)
        if simp and _lits_key(simp.value()) == expected_key:
            return True
        var simp_g = simplify_clause_arith(arena, out, ground_only=True)
        if simp_g and _lits_key(simp_g.value()) == expected_key:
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
        var simp = simplify_clause_arith(arena, negated_goal_clauses[i])
        if simp:
            goal_keys[_lits_key(simp.value())] = True
        var simp_g = simplify_clause_arith(arena, negated_goal_clauses[i], ground_only=True)
        if simp_g:
            goal_keys[_lits_key(simp_g.value())] = True

    # 2. Build registered audited axiom table (Tier 0 + Tier 1 + any explicit extra axioms).
    var reg_axioms = auto_include_axioms(arena, negated_goal_clauses, tier=1)
    for i in range(len(extra_axioms)):
        reg_axioms.append(extra_axioms[i].copy())
    var axiom_key_to_name = Dict[String, String]()
    for i in range(len(reg_axioms)):
        var cleaned = simplify_clause_eq_rules(arena, reg_axioms[i].lits.copy())
        if not cleaned[1]:
            axiom_key_to_name[_lits_key(cleaned[0])] = reg_axioms[i].name

    # 3. Walk cone in topological order, independently re-checking every single step!
    var verified_lits = Dict[ProofId, List[Literal]]()
    var ops = List[RecipeOp](capacity=len(cone))
    var dep_flags = Dict[UInt8, Bool]()
    var ext_claims = List[ExternalClaimRecord]()
    var checker_rcf = RCFEngine(rlimit=200_000, tlimit_ms=1000)

    for ci in range(len(cone)):
        ref st = cone[ci]
        var exp_key = _lits_key(st.conclusion)

        # Every parent MUST already have been verified earlier in the topological cone.
        for pi in range(len(st.parents)):
            if st.parents[pi] not in verified_lits:
                return _fail_recipe(String("Step ", Int(st.id), ": parent ", Int(st.parents[pi]), " not verified"))

        if st.rule == INF_ASSUME:
            if exp_key not in goal_keys:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_ASSUME does not match any goal assumption"))
            ops.append(RecipeOp(OP_ASSUME, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_AXIOM:
            if exp_key not in axiom_key_to_name:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_AXIOM '", st.note, "' is not a registered audited axiom"))
            var ax_name = axiom_key_to_name[exp_key]
            if _is_native_provable_axiom(ax_name):
                ops.append(RecipeOp(OP_THEOREM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, ax_name))
                dep_flags[DEP_THEOREM] = True
            else:
                ops.append(RecipeOp(OP_AUDITED_BOUND, st.id, st.parents.copy(), st.conclusion.copy(), DEP_IMPORTED_STATEMENT, ax_name))
                dep_flags[DEP_IMPORTED_STATEMENT] = True

        elif st.rule == INF_RESOLVE:
            if len(st.parents) != 2:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_RESOLVE requires exactly 2 parents"))
            var p0 = verified_lits[st.parents[0]].copy()
            var p1 = verified_lits[st.parents[1]].copy()
            if not _verify_resolve_step(arena, p0, p1, exp_key):
                return _fail_recipe(String("Step ", Int(st.id), ": INF_RESOLVE conclusion does not follow from parents"))
            ops.append(RecipeOp(OP_RESOLVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_EQUALITY:
            if st.note == "neq_conv":
                if len(st.parents) != 1:
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY neq_conv requires 1 parent"))
                var p0 = verified_lits[st.parents[0]].copy()
                if not _verify_neq_conv_step(arena, p0, exp_key):
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY neq_conv check failed"))
            else:
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY requires exactly 2 parents"))
                var p0 = verified_lits[st.parents[0]].copy()
                var p1 = verified_lits[st.parents[1]].copy()
                if not _verify_paramod_step(arena, p0, p1, exp_key):
                    return _fail_recipe(String("Step ", Int(st.id), ": INF_EQUALITY paramodulation check failed"))
            ops.append(RecipeOp(OP_PARAMOD, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_SUBST:
            if len(st.parents) != 1:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SUBST requires 1 parent"))
            var p0 = verified_lits[st.parents[0]].copy()
            if not _verify_factor_step(arena, p0, exp_key):
                return _fail_recipe(String("Step ", Int(st.id), ": INF_SUBST factor verification failed"))
            ops.append(RecipeOp(OP_RESOLVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_CORE, st.note))
            dep_flags[DEP_CORE] = True

        elif st.rule == INF_REFL:
            if len(st.parents) != 1:
                return _fail_recipe(String("Step ", Int(st.id), ": INF_REFL requires 1 parent"))
            var p0 = verified_lits[st.parents[0]].copy()
            if not _verify_refl_resolve_step(arena, p0, exp_key):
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
                    if _matches_expected_arith(arena, full_br, exp_key):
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
                var matched = False
                for li in range(len(p0)):
                    var unit: List[Literal] = [p0[li]]
                    if _matches_expected_arith(arena, unit, exp_key):
                        matched = True
                        break
                if not matched:
                    return _fail_recipe(String("Step ", Int(st.id), ": split_left literal not in parent"))
            elif st.note == "split_learn" or st.note == "split_right":
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " requires 2 parents"))
                var p0 = verified_lits[st.parents[0]].copy()
                var p_empty = verified_lits[st.parents[1]].copy()
                if len(p_empty) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " second parent must be empty clause []"))
                var matched = False
                if st.note == "split_learn":
                    for li in range(len(p0)):
                        var neg_u: List[Literal] = [p0[li].negate()]
                        if _matches_expected_arith(arena, neg_u, exp_key):
                            matched = True
                            break
                else:
                    for li in range(len(p0)):
                        var rest = List[Literal](capacity=len(p0) - 1)
                        for k in range(len(p0)):
                            if k != li:
                                rest.append(p0[k])
                        if _matches_expected_arith(arena, rest, exp_key):
                            matched = True
                            break
                if not matched:
                    return _fail_recipe(String("Step ", Int(st.id), ": ", st.note, " does not match parent split discharge"))
            elif st.note == "right_collapse":
                if len(st.parents) != 2:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse requires 2 parents"))
                if len(st.conclusion) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse conclusion must be empty clause []"))
                var p0 = verified_lits[st.parents[0]].copy()
                var p1 = verified_lits[st.parents[1]].copy()
                if len(p0) != 0 or len(p1) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": right_collapse parents must both be empty clauses []"))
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
                    if _matches_expected_arith(arena, bounds[bi], exp_key):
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
                    alg_ctx.append(verified_lits[st.parents[pi]].copy())

                # Verify every deleted literal `L in base_lits \ st.conclusion` is UNSAT given `alg_ctx` & `~surviving_alg`.
                var smt_before = checker_rcf.stats.smt_calls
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
                    if checker_rcf.check_sat_with_vars(arena, q) != RCF_UNSAT:
                        return _fail_recipe(String("Step ", Int(st.id), ": alg_lit_del deleted literal is NOT RCF-unsat"))
                if checker_rcf.stats.smt_calls > smt_before:
                    ops.append(RecipeOp(OP_RCF_EXTERNAL_CLAIM, st.id, st.parents.copy(), st.conclusion.copy(), DEP_EXTERNAL, st.note))
                    dep_flags[DEP_EXTERNAL] = True
                    ext_claims.append(ExternalClaimRecord("z3_mojo:QF_NRA", st.id, "alg_lit_del"))
                else:
                    ops.append(RecipeOp(OP_RCF_NATIVE, st.id, st.parents.copy(), st.conclusion.copy(), DEP_THEOREM, st.note))
                    dep_flags[DEP_THEOREM] = True

            elif st.note == "rcf_contradiction":
                if len(st.conclusion) != 0:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction must conclude []"))
                var q = List[List[Literal]](capacity=len(st.parents))
                for pi in range(len(st.parents)):
                    q.append(verified_lits[st.parents[pi]].copy())
                var smt_before = checker_rcf.stats.smt_calls
                if checker_rcf.check_sat(arena, q) != RCF_UNSAT:
                    return _fail_recipe(String("Step ", Int(st.id), ": rcf_contradiction premises are NOT RCF-unsat"))
                if checker_rcf.stats.smt_calls > smt_before:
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
                    var all_gnd = True
                    for li in range(len(pl)):
                        if not arena.is_ground(pl[li].atom):
                            all_gnd = False
                            break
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
