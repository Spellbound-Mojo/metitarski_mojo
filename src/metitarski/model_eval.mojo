"""Pure, iterative exact-rational evaluation of terms, literals, and clause models."""

from std.collections import Dict
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    KIND_VAR, KIND_RAT,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW, SYM_LE, SYM_EQ,
)
from .clause import Literal


def _eval_term_rat_memo(
    arena: TermArena,
    root: TermId,
    model: Dict[SymId, Rational],
    mut memo: Dict[TermId, Rational],
) raises -> Optional[Rational]:
    """Iterative exact rational evaluation of a ground algebraic term under `model`, reusing `memo`."""
    if root in memo:
        return memo[root]
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var visited = item[1]
        if cur in memo:
            continue
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_RAT:
            memo[cur] = arena.rat_value(cur)
            continue
        if node.kind == KIND_VAR:
            return None
        var sym = node.sym
        var arity = Int(node.arity)
        if arity == 0:
            var v = model.get(sym)
            if case .Some(rv) = v:
                memo[cur] = rv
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
            memo[cur] = -memo[arena.arg_pool[start]]
        elif sym == SYM_ADD and arity == 2:
            memo[cur] = memo[arena.arg_pool[start]] + memo[arena.arg_pool[start + 1]]
        elif sym == SYM_SUB and arity == 2:
            memo[cur] = memo[arena.arg_pool[start]] - memo[arena.arg_pool[start + 1]]
        elif sym == SYM_MUL and arity == 2:
            memo[cur] = memo[arena.arg_pool[start]] * memo[arena.arg_pool[start + 1]]
        elif sym == SYM_DIV and arity == 2:
            var den = memo[arena.arg_pool[start + 1]]
            if den.sign() == 0:
                return None
            memo[cur] = memo[arena.arg_pool[start]] / den
        elif sym == SYM_POW and arity == 2:
            var base = memo[arena.arg_pool[start]]
            var exp_r = memo[arena.arg_pool[start + 1]]
            if exp_r.denominator() != Integer(1) or exp_r.sign() < 0 or exp_r.numerator() > Integer(4096):
                return None
            var ei: Int
            try:
                ei = Int(exp_r.numerator())
            except:
                return None
            if ei < 0 or ei > 4096:
                return None
            if ei == 0 and base.sign() == 0:
                return None
            var acc = Rational(1)
            var b = base
            var e = ei
            while e > 0:
                if (e & 1) != 0:
                    acc = acc * b
                e >>= 1
                if e > 0:
                    b = b * b
            memo[cur] = acc
        else:
            return None
    if root in memo:
        return memo[root]
    return None


def _eval_term_rat(arena: TermArena, root: TermId, model: Dict[SymId, Rational]) raises -> Optional[Rational]:
    """Iterative exact rational evaluation of a ground algebraic term under `model`."""
    var memo = Dict[TermId, Rational]()
    return _eval_term_rat_memo(arena, root, model, memo)


def _eval_lit_rat_memo(
    arena: TermArena,
    lit: Literal,
    model: Dict[SymId, Rational],
    mut memo: Dict[TermId, Rational],
) raises -> Optional[Bool]:
    if not arena.is_app(lit.atom):
        return None
    var sym = arena.nodes[Int(lit.atom)].sym
    if sym != SYM_LE and sym != SYM_EQ:
        return None
    var lv = _eval_term_rat_memo(arena, arena.arg(lit.atom, 0), model, memo)
    var rv = _eval_term_rat_memo(arena, arena.arg(lit.atom, 1), model, memo)
    if not lv or not rv:
        return None
    var holds = (lv.value() <= rv.value()) if sym == SYM_LE else (lv.value() == rv.value())
    return (not holds) if lit.negated else holds


def _eval_lit_rat(arena: TermArena, lit: Literal, model: Dict[SymId, Rational]) raises -> Optional[Bool]:
    var memo = Dict[TermId, Rational]()
    return _eval_lit_rat_memo(arena, lit, model, memo)


def _model_satisfies_clauses(
    arena: TermArena,
    clauses: List[List[Literal]],
    model: Dict[SymId, Rational],
) raises -> Bool:
    # Share one term-evaluation memo across all clauses and check newest clauses first!
    var memo = Dict[TermId, Rational]()
    for i in range(len(clauses) - 1, -1, -1):
        ref cl = clauses[i]
        var clause_sat = False
        for j in range(len(cl)):
            var ev = _eval_lit_rat_memo(arena, cl[j], model, memo)
            if case .Some(val) = ev:
                if val:
                    clause_sat = True
                    break
        if not clause_sat:
            return False
    return True
