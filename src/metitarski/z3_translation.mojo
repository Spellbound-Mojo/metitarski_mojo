"""Iterative translation of MetiTarski polynomial terms and clauses to Z3 ASTs."""

from std.collections import Dict
from apn_mojo import Integer
from z3_mojo import Context as Z3Context, Solver as Z3Solver, Ast as Z3Ast
from .term import (
    TermArena, TermId, SymId, VarId,
    KIND_VAR, KIND_RAT,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_NEG, SYM_POW, SYM_PI, SYM_LE, SYM_EQ,
)
from .clause import Literal


def translate_term_with_vars_z3(
    arena: TermArena,
    root: TermId,
    ctx: Z3Context,
    const_map: Dict[SymId, Z3Ast],
    var_map: Dict[VarId, Z3Ast],
) raises -> Optional[Z3Ast]:
    """Iterative translation of polynomial term (with optional `KIND_VAR` variables) to `z3_mojo.Ast`."""
    var memo = Dict[TermId, Z3Ast]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var visited = item[1]
        if cur in memo:
            continue
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_RAT:
            memo[cur] = ctx.mk_real(arena.rat_value(cur))
            continue
        if node.kind == KIND_VAR:
            var found_v = var_map.get(node.data)
            if case .Some(vt) = found_v:
                memo[cur] = vt
                continue
            return None
        var sym = node.sym
        var arity = Int(node.arity)
        if arity == 0:
            var found = const_map.get(sym)
            if case .Some(ct) = found:
                memo[cur] = ct
                continue
            return None
        if not visited:
            work.append((cur, True))
            var start = Int(node.data)
            for i in range(arity - 1, -1, -1):
                work.append((arena.arg_pool[start + i], False))
            continue
        var start = Int(node.data)
        if sym == SYM_NEG and arity == 1:
            memo[cur] = ctx.mk_neg(memo[arena.arg_pool[start]])
        elif sym == SYM_ADD and arity == 2:
            memo[cur] = ctx.mk_add(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
        elif sym == SYM_SUB and arity == 2:
            memo[cur] = ctx.mk_sub(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
        elif sym == SYM_MUL and arity == 2:
            memo[cur] = ctx.mk_mul(memo[arena.arg_pool[start]], memo[arena.arg_pool[start + 1]])
        elif sym == SYM_POW and arity == 2:
            var exp_id = arena.arg_pool[start + 1]
            if not arena.is_rat(exp_id):
                return None
            var er = arena.rat_value(exp_id)
            if er.denominator() != Integer(1) or er.sign() < 0 or er.numerator() > Integer(4096):
                return None
            var ei: Int
            try:
                ei = Int(er.numerator())
            except:
                return None
            if ei < 0 or ei > 4096:
                return None
            if ei == 0:
                var base_id = arena.arg_pool[start]
                var provably_nonzero = (
                    (arena.is_rat(base_id) and arena.rat_value(base_id).sign() != 0)
                    or (arena.is_app(base_id) and Int(arena.nodes[Int(base_id)].arity) == 0
                        and arena.nodes[Int(base_id)].sym == SYM_PI)
                )
                if not provably_nonzero:
                    return None
                memo[cur] = ctx.mk_real(1)
            else:
                var base = memo[arena.arg_pool[start]]
                var acc = base
                var has_acc = False
                var p = base
                var e = ei
                while e > 0:
                    if (e & 1) != 0:
                        if not has_acc:
                            acc = p
                            has_acc = True
                        else:
                            acc = ctx.mk_mul(acc, p)
                    e >>= 1
                    if e > 0:
                        p = ctx.mk_mul(p, p)
                memo[cur] = acc
        else:
            return None
    if root in memo:
        return memo[root]
    return None


def translate_term_z3(
    arena: TermArena,
    root: TermId,
    ctx: Z3Context,
    const_map: Dict[SymId, Z3Ast],
) raises -> Optional[Z3Ast]:
    """Iterative translation of ground polynomial term to `z3_mojo.Ast`."""
    return translate_term_with_vars_z3(arena, root, ctx, const_map, Dict[VarId, Z3Ast]())


def assert_ground_clauses_z3(
    arena: TermArena,
    ctx: Z3Context,
    mut solver: Z3Solver,
    clauses: List[List[Literal]],
    const_map: Dict[SymId, Z3Ast],
) raises -> UInt8:
    """Translate and assert ground polynomial clauses into `solver`.

    Returns `0` (asserted), `1` (empty clause encountered -> UNSAT), or `2` (untranslatable).
    """
    for i in range(len(clauses)):
        ref cl = clauses[i]
        if len(cl) == 0:
            return 1
        var z3_lits = List[Z3Ast](capacity=len(cl))
        for j in range(len(cl)):
            ref lit = cl[j]
            if not arena.is_app(lit.atom):
                return 2
            var psym = arena.nodes[Int(lit.atom)].sym
            if psym != SYM_LE and psym != SYM_EQ:
                return 2
            var lt_opt = translate_term_z3(arena, arena.arg(lit.atom, 0), ctx, const_map)
            var rt_opt = translate_term_z3(arena, arena.arg(lit.atom, 1), ctx, const_map)
            if not lt_opt or not rt_opt:
                return 2
            var atom_t = (
                ctx.mk_le(lt_opt.value(), rt_opt.value())
                if psym == SYM_LE
                else ctx.mk_eq(lt_opt.value(), rt_opt.value())
            )
            z3_lits.append(ctx.mk_not(atom_t) if lit.negated else atom_t)
        solver.assert_formula(z3_lits[0] if len(z3_lits) == 1 else ctx.mk_or(z3_lits))
    return 0
