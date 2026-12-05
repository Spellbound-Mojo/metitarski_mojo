"""Rewrite-based clause simplification stages used during admission and popped-clause processing."""

from std.collections import Dict
from .term import TermArena
from .clause import (
    Literal, ProofId, MTProof,
    INF_EQUALITY, INF_REFL,
    sort_and_dedup_lits, expand_abbrevs_one_step,
)
from .arith import simplify_clause_arith
from .rewrite import RewriteSet, rewrite_neq_convs_one_step


def demodulate_clause(
    mut arena: TermArena,
    mut rewrites: RewriteSet,
    mut proof: MTProof,
    mut lits: List[Literal],
    labels: List[Int32],
    mut pid: ProofId,
    skip_pid: ProofId,
    arith_ground_only: Bool,
    poly_def_only: Bool = False,
) raises -> Bool:
    """Eager ordered/unordered unit rewriting (`Rewrite.sml`): returns `False` if simplified to tautology."""
    if len(rewrites.rules) == 0 or len(lits) == 0:
        return True
    var seen_keys = Dict[String, Bool]()
    var init_k = String()
    for i in range(len(lits)):
        if i > 0:
            init_k += ","
        init_k += String("-" if lits[i].negated else "+", Int(lits[i].atom))
    seen_keys[init_k] = True
    var min_li = 0
    for _ in range(64):
        var step = rewrites.rewrite_one_step_from(
            arena, lits, labels, skip_pid, start_li=min_li, poly_def_only=poly_def_only
        )
        if not step:
            break
        var st = step.take()
        var next_lits: List[Literal]
        if poly_def_only:
            var cleaned = sort_and_dedup_lits(st[0].copy())
            if cleaned[1]:
                return False
            next_lits = cleaned[0].copy()
        else:
            var simp = simplify_clause_arith(arena, st[0], ground_only=arith_ground_only)
            if not simp:
                return False
            next_lits = simp.take()
        var nk = String()
        for i in range(len(next_lits)):
            if i > 0:
                nk += ","
            nk += String("-" if next_lits[i].negated else "+", Int(next_lits[i].atom))
        if nk in seen_keys:
            # Guard-reemission cycle on literal `st[2]` (e.g. rewriting scalar guard `f2(x) = 0`
            # before rewriting `/ f2(x)` in a later literal): skip past `st[2]` so later
            # occurrences get rewritten first!
            min_li = st[2] + 1
            continue
        seen_keys[nk] = True
        min_li = 0
        lits = next_lits^
        var rp: List[ProofId] = [st[1], pid]
        pid = proof.record(INF_EQUALITY, lits, rp^, "demod")
        if len(lits) == 0:
            break
    return True


def apply_neq_convs(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Bool:
    """MetiTarski `Rewrite.sml:272-397` `mkNeqConvs`: rewrite sibling literals using orientable
    negative equalities `~(l = r)` within the clause; returns `False` if simplified to tautology.
    """
    if len(lits) < 2:
        return True
    for _ in range(32):
        var step = rewrite_neq_convs_one_step(arena, lits)
        if not step:
            break
        var simp = simplify_clause_arith(arena, step.take(), ground_only=arith_ground_only)
        if not simp:
            return False
        lits = simp.take()
        var rp: List[ProofId] = [pid]
        pid = proof.record(INF_EQUALITY, lits, rp^, "neq_conv")
        if len(lits) < 2:
            break
    return True


def expand_abbrevs(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Bool:
    """MetiTarski `Rule.sml:531-554` `expandAbbrevs`: eliminate `~(V = t) | C` -> `C[t/V]`
    (when variable `V` does not occur in `t`); returns `False` if simplified to a tautology.
    """
    if len(lits) == 0:
        return True
    for _ in range(16):
        var step = expand_abbrevs_one_step(arena, lits)
        if not step:
            break
        var simp = simplify_clause_arith(arena, step.take(), ground_only=arith_ground_only)
        if not simp:
            return False
        lits = simp.take()
        var rp: List[ProofId] = [pid]
        pid = proof.record(INF_REFL, lits, rp^, "expand_abbrev")
        if len(lits) == 0:
            break
    return True
