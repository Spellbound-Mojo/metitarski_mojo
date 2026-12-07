"""Rewrite-based clause simplification stages used during admission and popped-clause processing."""

from std.collections import Dict
from fp.data import Result, Ok, Err
from .term import TermArena
from .clause import (
    Literal, ProofId, MTProof,
    INF_EQUALITY, INF_REFL,
    sort_and_dedup_lits, expand_abbrevs_one_step,
)
from .arith import simplify_clause_arith_checked
from .rewrite import RewriteSet, rewrite_neq_convs_one_step_checked
from .kbo import KBOFailure, kbo_error_message


def demodulate_clause_checked(
    mut arena: TermArena,
    mut rewrites: RewriteSet,
    mut proof: MTProof,
    mut lits: List[Literal],
    labels: List[Int32],
    mut pid: ProofId,
    skip_pid: ProofId,
    arith_ground_only: Bool,
    poly_def_only: Bool = False,
) raises -> Result[Bool, KBOFailure]:
    if len(rewrites.rules) == 0 or len(lits) == 0:
        return Ok(True)
    var seen_keys = Dict[String, Bool]()
    var init_k = String()
    for i in range(len(lits)):
        if i > 0:
            init_k += ","
        init_k += String("-" if lits[i].negated else "+", Int(lits[i].atom))
    seen_keys[init_k] = True
    var min_li = 0
    for _ in range(64):
        var step = rewrites.rewrite_one_step_from_checked(
            arena, lits, labels, skip_pid, start_li=min_li, poly_def_only=poly_def_only
        )
        if step.is_err():
            return Err(step.get[1]().value.copy())
        if case .Some(st) = step.get[0]().value:
            var next_lits: List[Literal]
            if poly_def_only:
                var cleaned = sort_and_dedup_lits(st[0].copy())
                if cleaned[1]:
                    return Ok(False)
                next_lits = cleaned[0].copy()
            else:
                var simp = simplify_clause_arith_checked(arena, st[0], ground_only=arith_ground_only)
                if simp.is_err():
                    return Err(simp.get[1]().value.copy())
                if case .Some(cleaned_lits) = simp.get[0]().value:
                    next_lits = cleaned_lits.copy()
                else:
                    return Ok(False)
            var nk = String()
            for i in range(len(next_lits)):
                if i > 0:
                    nk += ","
                nk += String("-" if next_lits[i].negated else "+", Int(next_lits[i].atom))
            if nk in seen_keys:
                min_li = st[2] + 1
                continue
            seen_keys[nk] = True
            min_li = 0
            lits = next_lits^
            var rp: List[ProofId] = [st[1], pid]
            pid = proof.record(INF_EQUALITY, lits, rp^, "demod")
            if len(lits) == 0:
                break
        else:
            break
    return Ok(True)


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
    """Temporary raising adapter; use `demodulate_clause_checked`."""
    var result = demodulate_clause_checked(
        arena, rewrites, proof, lits, labels, pid, skip_pid, arith_ground_only, poly_def_only
    )
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value


def apply_neq_convs_checked(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Result[Bool, KBOFailure]:
    if len(lits) < 2:
        return Ok(True)
    for _ in range(32):
        var step = rewrite_neq_convs_one_step_checked(arena, lits)
        if step.is_err():
            return Err(step.get[1]().value.copy())
        if case .Some(new_lits) = step.get[0]().value:
            var simp = simplify_clause_arith_checked(arena, new_lits, ground_only=arith_ground_only)
            if simp.is_err():
                return Err(simp.get[1]().value.copy())
            if case .Some(cleaned_lits) = simp.get[0]().value:
                lits = cleaned_lits.copy()
            else:
                return Ok(False)
            var rp: List[ProofId] = [pid]
            pid = proof.record(INF_EQUALITY, lits, rp^, "neq_conv")
            if len(lits) < 2:
                break
        else:
            break
    return Ok(True)


def apply_neq_convs(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Bool:
    """Temporary raising adapter; use `apply_neq_convs_checked`."""
    var result = apply_neq_convs_checked(arena, proof, lits, pid, arith_ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value


def expand_abbrevs_checked(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Result[Bool, KBOFailure]:
    if len(lits) == 0:
        return Ok(True)
    for _ in range(16):
        var step = expand_abbrevs_one_step(arena, lits)
        if not step:
            break
        var simp = simplify_clause_arith_checked(arena, step.take(), ground_only=arith_ground_only)
        if simp.is_err():
            return Err(simp.get[1]().value.copy())
        if case .Some(cleaned_lits) = simp.get[0]().value:
            lits = cleaned_lits.copy()
        else:
            return Ok(False)
        var rp: List[ProofId] = [pid]
        pid = proof.record(INF_REFL, lits, rp^, "expand_abbrev")
        if len(lits) == 0:
            break
    return Ok(True)


def expand_abbrevs(
    mut arena: TermArena,
    mut proof: MTProof,
    mut lits: List[Literal],
    mut pid: ProofId,
    arith_ground_only: Bool,
) raises -> Bool:
    """Temporary raising adapter; use `expand_abbrevs_checked`."""
    var result = expand_abbrevs_checked(arena, proof, lits, pid, arith_ground_only)
    if result.is_err():
        raise Error(kbo_error_message(result.get[1]().value))
    return result.get[0]().value
