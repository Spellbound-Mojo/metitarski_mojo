"""Derived-clause representation and pure given-clause split inference generation."""

from fp.data import Result, Ok, Err
from .term import TermArena, TermId, Subst, SYM_EQ
from .clause import (
    Clause, Literal, ProofId, NO_PROOF,
    INF_SPLIT, INF_DECISION, INF_RESOLVE, INF_REFL, INF_EQUALITY,
    merge_labels, rename_clause_apart,
)
from .kbo import (
    kbo_compare_checked, select_maximal_literals_checked, kbo_error_message,
    KBO_GREATER, KBO_LESS, KBO_EQUAL, KBOFailure,
)
from .arith import (
    product_split_clause_checked, equals_split_clause_checked, square_split_clause_checked,
    quotient_zero_split_clause_checked,
)
from .rcf import sturm_deduce_sf_bounds
from .prover_config import ProverConfig
from .split_stack import SplitStack


def _idx_in_list(idx: Int, indices: List[Int]) -> Bool:
    for i in range(len(indices)):
        if indices[i] == idx:
            return True
    return False


def _split_lits_by_max(
    arena: TermArena,
    lits: List[Literal],
    ground_only: Bool = True,
) -> Result[Tuple[List[Literal], List[Literal]], KBOFailure]:
    """Partition `lits` into `(largest_lits, non_largest_lits)` via checked selection."""
    var selection = select_maximal_literals_checked(arena, lits, ground_only)
    if selection.is_err():
        return Err(selection.get[1]().value.copy())
    ref selected = selection.get[0]().value
    var max_lits = List[Literal](capacity=len(selected))
    var non_max = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        if _idx_in_list(i, selected):
            max_lits.append(lits[i])
        else:
            non_max.append(lits[i])
    return Ok((max_lits^, non_max^))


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


def collect_case_split_inferences_checked(
    mut arena: TermArena,
    given: Clause,
    config: ProverConfig,
    ground_only: Bool,
    mut step_derived: List[_DerivedClause],
) raises -> Result[NoneType, KBOFailure]:
    var max_part_result = _split_lits_by_max(arena, given.lits, ground_only)
    if max_part_result.is_err():
        return Err(max_part_result.get[1]().value.copy())
    ref max_part = max_part_result.get[0]().value
    ref max_lits = max_part[0]
    ref non_max_lits = max_part[1]

    # 1. Product sign-splitting restricted to `largestLiterals` (`Active.sml:103`).
    var product_result = product_split_clause_checked(arena, max_lits, ground_only=ground_only)
    if product_result.is_err():
        return Err(product_result.get[1]().value.copy())
    ref p_splits = product_result.get[0]().value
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
        var quotient_result = quotient_zero_split_clause_checked(arena, max_lits)
        if quotient_result.is_err():
            return Err(quotient_result.get[1]().value.copy())
        ref q_splits = quotient_result.get[0]().value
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
            var equality_result = equals_split_clause_checked(
                arena, eq_cands,
                skip_piecewise=config.skip_piecewise_eq_split,
                ground_only=ground_only,
            )
            if equality_result.is_err():
                return Err(equality_result.get[1]().value.copy())
            ref eq_splits = equality_result.get[0]().value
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
        var square_result = square_split_clause_checked(arena, max_lits, ground_only=ground_only)
        if square_result.is_err():
            return Err(square_result.get[1]().value.copy())
        ref sq_splits = square_result.get[0]().value
        for si in range(len(sq_splits)):
            var br = sq_splits[si].copy()
            for ni in range(len(non_max_lits)):
                br.append(non_max_lits[ni])
            var parents: List[ProofId] = [given.proof_id]
            step_derived.append(_DerivedClause(br^, given.labels.copy(), given.is_sos, INF_SPLIT, parents^, "square_split"))
    return Ok(NoneType())


def collect_case_split_inferences(
    mut arena: TermArena,
    given: Clause,
    config: ProverConfig,
    ground_only: Bool,
    mut step_derived: List[_DerivedClause],
) raises:
    """Temporary raising adapter; use `collect_case_split_inferences_checked`."""
    var result = collect_case_split_inferences_checked(arena, given, config, ground_only, step_derived)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))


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



def collect_resolve_pair_checked(
    mut arena: TermArena,
    given: Clause,
    partner: Clause,
    ground_only: Bool,
    splits: SplitStack,
    mut out_derived: List[_DerivedClause],
) raises -> Result[NoneType, KBOFailure]:
    """Binary resolution on unsigned KBO-maximal literals of `given` and `partner`."""
    var g_lits = given.lits.copy()
    var p_lits = rename_clause_apart(arena, partner)
    var g_selection = select_maximal_literals_checked(arena, g_lits, ground_only)
    if g_selection.is_err():
        return Err(g_selection.get[1]().value.copy())
    var p_selection = select_maximal_literals_checked(arena, p_lits, ground_only)
    if p_selection.is_err():
        return Err(p_selection.get[1]().value.copy())
    ref g_sel = g_selection.get[0]().value
    ref p_sel = p_selection.get[0]().value
    var sos = given.is_sos or partner.is_sos
    var lbls = merge_labels(given.labels, partner.labels)
    if splits.is_deleted(lbls):
        return Ok(NoneType())

    for gi in range(len(g_sel)):
        var idx_g = g_sel[gi]
        ref lg = g_lits[idx_g]
        if not arena.is_app(lg.atom) or arena.nodes[Int(lg.atom)].sym == SYM_EQ:
            continue
        for pi in range(len(p_sel)):
            var idx_p = p_sel[pi]
            ref lp = p_lits[idx_p]
            if lg.negated == lp.negated:
                continue
            if not arena.is_app(lp.atom) or arena.nodes[Int(lg.atom)].sym != arena.nodes[Int(lp.atom)].sym:
                continue
            var subst = Subst()
            if not arena.unify(lg.atom, lp.atom, subst):
                continue
            # MetiTarski `Clause.sml:379,384`: post-substitution maximality via `select_maximal_literals`
            # (uses `atomToTerms` unpacking `=` and ignoring algebraic siblings).
            var sub_g_lits = List[Literal](capacity=len(g_lits))
            for k in range(len(g_lits)):
                sub_g_lits.append(Literal(g_lits[k].negated, arena.apply_subst(g_lits[k].atom, subst)))
            if len(sub_g_lits) > 1:
                var g_post_selection = select_maximal_literals_checked(arena, sub_g_lits, ground_only)
                if g_post_selection.is_err():
                    return Err(g_post_selection.get[1]().value.copy())
                if not _idx_in_list(idx_g, g_post_selection.get[0]().value):
                    continue
            var sub_p_lits = List[Literal](capacity=len(p_lits))
            for k in range(len(p_lits)):
                sub_p_lits.append(Literal(p_lits[k].negated, arena.apply_subst(p_lits[k].atom, subst)))
            if len(sub_p_lits) > 1:
                var p_post_selection = select_maximal_literals_checked(arena, sub_p_lits, ground_only)
                if p_post_selection.is_err():
                    return Err(p_post_selection.get[1]().value.copy())
                if not _idx_in_list(idx_p, p_post_selection.get[0]().value):
                    continue
            var resolvent = List[Literal](capacity=len(sub_g_lits) + len(sub_p_lits) - 2)
            for k in range(len(sub_g_lits)):
                if k != idx_g:
                    resolvent.append(sub_g_lits[k])
            for k in range(len(sub_p_lits)):
                if k != idx_p:
                    resolvent.append(sub_p_lits[k])
            var parents: List[ProofId] = [given.proof_id, partner.proof_id]
            out_derived.append(_DerivedClause(resolvent^, lbls.copy(), sos, INF_RESOLVE, parents^, "resolve"))
    return Ok(NoneType())


def collect_resolve_pair(
    mut arena: TermArena,
    given: Clause,
    partner: Clause,
    ground_only: Bool,
    splits: SplitStack,
    mut out_derived: List[_DerivedClause],
) raises:
    """Temporary raising adapter; use `collect_resolve_pair_checked`."""
    var result = collect_resolve_pair_checked(arena, given, partner, ground_only, splits, out_derived)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))


def collect_paramodulate_checked(
    mut arena: TermArena,
    eq_cl: Clause,
    target_cl: Clause,
    ground_only: Bool,
    splits: SplitStack,
    mut out_derived: List[_DerivedClause],
) raises -> Result[NoneType, KBOFailure]:
    """Paramodulate positive maximal equalities `s = t` from `eq_cl` into `target_cl`,
    enforcing all 3 post-substitution ordering constraints and single-path replacement
    (`Clause.sml:431-446`).
    """
    var lbls = merge_labels(eq_cl.labels, target_cl.labels)
    if splits.is_deleted(lbls):
        return Ok(NoneType())
    var e_lits = rename_clause_apart(arena, eq_cl)
    var e_selection = select_maximal_literals_checked(arena, e_lits, ground_only)
    if e_selection.is_err():
        return Err(e_selection.get[1]().value.copy())
    var t_lits = target_cl.lits.copy()
    var t_selection = select_maximal_literals_checked(arena, t_lits, ground_only)
    if t_selection.is_err():
        return Err(t_selection.get[1]().value.copy())
    ref e_sel = e_selection.get[0]().value
    ref t_sel = t_selection.get[0]().value
    var sos = eq_cl.is_sos or target_cl.is_sos

    for ei in range(len(e_sel)):
        var idx_e = e_sel[ei]
        ref le = e_lits[idx_e]
        if le.negated or not arena.is_app(le.atom) or arena.nodes[Int(le.atom)].sym != SYM_EQ:
            continue
        var lhs = arena.arg(le.atom, 0)
        var rhs = arena.arg(le.atom, 1)
        # Pure KBO orientation (`Clause.sml:431-446`): keep both orientations when KBO is incomparable.
        var dirs = List[Tuple[TermId, TermId]]()
        var comparison = kbo_compare_checked(arena, lhs, rhs)
        if comparison.is_err():
            return Err(comparison.get[1]().value.copy())
        var cmp = comparison.get[0]().value
        if cmp == KBO_GREATER:
            dirs.append((lhs, rhs))
        elif cmp == KBO_LESS:
            dirs.append((rhs, lhs))
        else:
            dirs.append((lhs, rhs))
            dirs.append((rhs, lhs))

        for d_idx in range(len(dirs)):
            var from_t = dirs[d_idx][0]
            var to_t = dirs[d_idx][1]
            var from_is_var = arena.is_var(from_t)
            for ti in range(len(t_sel)):
                var idx_t = t_sel[ti]
                var sub_paths = arena.collect_nonvar_paths(t_lits[idx_t].atom)
                for si in range(len(sub_paths)):
                    ref path = sub_paths[si][0]
                    var sub = sub_paths[si][1]
                    if not from_is_var and (not arena.is_app(from_t) or arena.nodes[Int(sub)].sym != arena.nodes[Int(from_t)].sym):
                        continue
                    var subst = Subst()
                    if not arena.unify(from_t, sub, subst):
                        continue

                    # Post-substitution constraint (c): `subst(from_t)` is NOT <= `subst(to_t)` (`Clause.sml:444`).
                    var from_sub = arena.apply_subst(from_t, subst)
                    var to_sub = arena.apply_subst(to_t, subst)
                    var post_comparison = kbo_compare_checked(arena, from_sub, to_sub)
                    if post_comparison.is_err():
                        return Err(post_comparison.get[1]().value.copy())
                    var cmp_post = post_comparison.get[0]().value
                    if cmp_post == KBO_LESS or cmp_post == KBO_EQUAL:
                        continue

                    # Build substituted `eq_cl` and `target_cl` for constraints (a) and (b).
                    var sub_e_lits = List[Literal](capacity=len(e_lits))
                    for k in range(len(e_lits)):
                        sub_e_lits.append(Literal(e_lits[k].negated, arena.apply_subst(e_lits[k].atom, subst)))
                    if len(sub_e_lits) > 1:
                        var e_post_selection = select_maximal_literals_checked(arena, sub_e_lits, ground_only)
                        if e_post_selection.is_err():
                            return Err(e_post_selection.get[1]().value.copy())
                        if not _idx_in_list(idx_e, e_post_selection.get[0]().value):
                            continue

                    var sub_t_lits = List[Literal](capacity=len(t_lits))
                    for k in range(len(t_lits)):
                        sub_t_lits.append(Literal(t_lits[k].negated, arena.apply_subst(t_lits[k].atom, subst)))
                    if len(sub_t_lits) > 1:
                        var t_post_selection = select_maximal_literals_checked(arena, sub_t_lits, ground_only)
                        if t_post_selection.is_err():
                            return Err(t_post_selection.get[1]().value.copy())
                        if not _idx_in_list(idx_t, t_post_selection.get[0]().value):
                            continue

                    # Single-occurrence replacement at exact `path` (`Clause.sml:446`).
                    var replaced_atom = arena.replace_at_path(sub_t_lits[idx_t].atom, path, to_sub)
                    var out = List[Literal](capacity=len(e_lits) + len(t_lits) - 1)
                    out.append(Literal(sub_t_lits[idx_t].negated, replaced_atom))
                    for k in range(len(sub_t_lits)):
                        if k != idx_t:
                            out.append(sub_t_lits[k])
                    for k in range(len(sub_e_lits)):
                        if k != idx_e:
                            out.append(sub_e_lits[k])
                    var parents: List[ProofId] = [eq_cl.proof_id, target_cl.proof_id]
                    out_derived.append(_DerivedClause(out^, lbls.copy(), sos, INF_EQUALITY, parents^, "paramod"))
    return Ok(NoneType())


def collect_paramodulate(
    mut arena: TermArena,
    eq_cl: Clause,
    target_cl: Clause,
    ground_only: Bool,
    splits: SplitStack,
    mut out_derived: List[_DerivedClause],
) raises:
    """Temporary raising adapter; use `collect_paramodulate_checked`."""
    var result = collect_paramodulate_checked(arena, eq_cl, target_cl, ground_only, splits, out_derived)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))


def collect_reflexivity_resolve_checked(
    mut arena: TermArena,
    given: Clause,
    ground_only: Bool,
    mut out_derived: List[_DerivedClause],
) raises -> Result[NoneType, KBOFailure]:
    """Reflexivity resolution: eliminate `~(t = u)` when `t` and `u` unify and the literal
    remains maximal after applying the MGU (`Clause.sml:348-358`).
    """
    var selection = select_maximal_literals_checked(arena, given.lits, ground_only)
    if selection.is_err():
        return Err(selection.get[1]().value.copy())
    ref sel = selection.get[0]().value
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
        var sub_lits = List[Literal](capacity=len(given.lits))
        for k in range(len(given.lits)):
            sub_lits.append(Literal(given.lits[k].negated, arena.apply_subst(given.lits[k].atom, subst)))
        if len(sub_lits) > 1:
            var post_selection = select_maximal_literals_checked(arena, sub_lits, ground_only)
            if post_selection.is_err():
                return Err(post_selection.get[1]().value.copy())
            if not _idx_in_list(idx, post_selection.get[0]().value):
                continue
        var out = List[Literal](capacity=len(sub_lits) - 1)
        for k in range(len(sub_lits)):
            if k != idx:
                out.append(sub_lits[k])
        var parents: List[ProofId] = [given.proof_id]
        out_derived.append(_DerivedClause(out^, given.labels.copy(), given.is_sos, INF_REFL, parents^, "refl_resolve"))
    return Ok(NoneType())


def collect_reflexivity_resolve(
    mut arena: TermArena,
    given: Clause,
    ground_only: Bool,
    mut out_derived: List[_DerivedClause],
) raises:
    """Temporary raising adapter; use `collect_reflexivity_resolve_checked`."""
    var result = collect_reflexivity_resolve_checked(arena, given, ground_only, out_derived)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
