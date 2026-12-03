"""In-process 4-tier RCF cascade for MetiTarski:
  Tier 0:   Exact rational Model-History ring buffer (nanoseconds; Passmore/Paulson/de Moura 2012)
  Tier 0.5: Bounded canonical query memoization cache
  Tier 1:   Fast exact-rational Interval Constraint Propagation (ICP) (microseconds)
  Tier 1.5: Exact-rational univariate CAD (`poly_mojo` Descartes root isolation)
  Tier 2/3: In-process `z3_mojo` (`libz3` C API) `qfnra-nlsat` / `QF_NRA` / `NRA` solver
            with millisecond timeout, exact rational model extraction, and unsat-core minimization

Implements MetiTarski's Algebraic Literal Deletion and Algebraic Subsumption with zero
external subprocess pipes.
"""

from std.collections import Dict
from std.math import sqrt
from std.time import perf_counter_ns
from apn_mojo import Integer, Rational
from z3_mojo import (
    Context as Z3Context,
    Solver as Z3Solver,
    Ast as Z3Ast,
    Tactic as Z3Tactic,
    Params as Z3Params,
)
from .term import (
    TermArena, TermId, SymId, VarId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_PI,
)
from .clause import Literal, Clause
from .arith import lower_rfrac, SPoly, SPolyTerm, spoly_to_term, spoly_scale, spoly_neg
from .univar_cad import (
    decide_univariate_rcf, bap_multivar_icp, check_univar_poly_unsat_on_box,
    CAD_SAT, CAD_UNSAT, CAD_UNKNOWN,
)


comptime RCF_SAT: UInt8 = 0
comptime RCF_UNSAT: UInt8 = 1
comptime RCF_UNKNOWN: UInt8 = 2


@fieldwise_init
struct RCFStats(Copyable, Movable):
    var queries: Int
    var model_hits: Int
    var cache_hits: Int
    var icp_unsats: Int
    var sturm_unsats: Int
    var smt_calls: Int
    var smt_unsats: Int
    var smt_sats: Int
    var smt_unknowns: Int
    var cad_ns: Int
    var smt_ns: Int
    var min_ns: Int

    def __init__(out self):
        self.queries = 0
        self.model_hits = 0
        self.cache_hits = 0
        self.icp_unsats = 0
        self.sturm_unsats = 0
        self.smt_calls = 0
        self.smt_unsats = 0
        self.smt_sats = 0
        self.smt_unknowns = 0
        self.cad_ns = 0
        self.smt_ns = 0
        self.min_ns = 0


def _pi_bounds_7() raises -> Tuple[Rational, Rational]:
    """7-digit sound rational interval `(3.1415926, 3.1415927)` enclosing `pi`."""
    return (
        Rational(Integer("31415926"), Integer("10000000")),
        Rational(Integer("31415927"), Integer("10000000")),
    )


def _pi_bounds_14() raises -> Tuple[Rational, Rational]:
    """14-digit sound rational interval `(3.14159265358979, 3.14159265358980)` enclosing `pi`."""
    return (
        Rational(Integer("314159265358979"), Integer("100000000000000")),
        Rational(Integer("314159265358980"), Integer("100000000000000")),
    )


def _assert_pi_bounds_z3(ctx: Z3Context, mut solver: Z3Solver, pi_ast: Z3Ast, tight: Bool = False) raises:
    """Assert strict sound rational bounds `lo < pi_ast < hi` into a Z3 solver."""
    var bounds = _pi_bounds_14() if tight else _pi_bounds_7()
    solver.assert_formula(ctx.mk_lt(ctx.mk_real(bounds[0]), pi_ast))
    solver.assert_formula(ctx.mk_lt(pi_ast, ctx.mk_real(bounds[1])))


def _build_nlsat_tactic(
    ctx: Z3Context,
    factor: Bool,
    quick: Bool = False,
    with_min_mag: Bool = True,
) raises -> Z3Tactic:
    """Build MetiTarski 2.4's `nlsat` preprocessing + solving tactic pipeline (`SMT.sml:543-606`)."""
    var p = Z3Params(ctx)
    if quick:
        p.set_uint("max_conflicts", 3)
    p.set_bool("factor", factor)
    if with_min_mag:
        p.set_uint("min_mag", 256)
    p.set_uint("seed", 0)
    var t = Z3Tactic("simplify", ctx)
    t = t.and_then(Z3Tactic("purify-arith", ctx))
    t = t.and_then(Z3Tactic("propagate-values", ctx))
    t = t.and_then(Z3Tactic("elim-term-ite", ctx))
    t = t.and_then(Z3Tactic("solve-eqs", ctx))
    t = t.and_then(Z3Tactic("simplify", ctx))
    t = t.and_then(Z3Tactic("tseitin-cnf", ctx))
    var nl = Z3Tactic("nlsat", ctx).with_params(p)
    t = t.and_then(nl)
    return t^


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


def _eval_zero_var_clauses(
    arena: TermArena,
    clauses: List[List[Literal]],
    model: Dict[SymId, Rational],
) raises -> UInt8:
    """Three-valued exact evaluation of zero-variable clauses (`RCF_SAT`, `RCF_UNSAT`, `RCF_UNKNOWN`).

    Never classifies unevaluable terms (`2^4097`, `KIND_VAR`, special functions, division by 0)
    as `RCF_UNSAT`; returns `RCF_UNSAT` ONLY when some clause has every literal evaluate to `False`.
    """
    var memo = Dict[TermId, Rational]()
    var any_unknown = False
    for i in range(len(clauses) - 1, -1, -1):
        ref cl = clauses[i]
        var clause_sat = False
        var clause_has_none = False
        for j in range(len(cl)):
            var ev = _eval_lit_rat_memo(arena, cl[j], model, memo)
            if case .Some(val) = ev:
                if val:
                    clause_sat = True
                    break
            else:
                clause_has_none = True
        if not clause_sat:
            if not clause_has_none:
                return RCF_UNSAT
            any_unknown = True
    return RCF_UNKNOWN if any_unknown else RCF_SAT


def _clause_key(cl: List[Literal]) -> String:
    var s = String()
    for j in range(len(cl)):
        if j > 0:
            s += "|"
        if cl[j].negated:
            s += "~"
        s += String(Int(cl[j].atom))
    return s^


def _query_cache_key(clauses: List[List[Literal]]) -> String:
    """Canonical sorted string key for a set of ground algebraic clauses."""
    var parts = List[String](capacity=len(clauses))
    for i in range(len(clauses)):
        parts.append(_clause_key(clauses[i]))
    # Insertion sort clause strings.
    for i in range(1, len(parts)):
        var key = parts[i]
        var j = i - 1
        while j >= 0 and key < parts[j]:
            parts[j + 1] = parts[j]
            j -= 1
        parts[j + 1] = key
    var out = String()
    for i in range(len(parts)):
        if i > 0:
            out += ";"
        out += parts[i]
    return out^


def _subst_sym_in_term(
    mut arena: TermArena,
    root: TermId,
    target_sym: SymId,
    repl_tid: TermId,
) -> TermId:
    """Iterative substitution of 0-ary ground constant `target_sym -> repl_tid` in `root`."""
    var memo = Dict[TermId, TermId]()
    var work: List[Tuple[TermId, Bool]] = [(root, False)]
    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var visited = item[1]
        if cur in memo:
            continue
        ref node = arena.nodes[Int(cur)]
        if node.kind != KIND_APP:
            memo[cur] = cur
            continue
        var ar = Int(node.arity)
        if ar == 0:
            memo[cur] = repl_tid if node.sym == target_sym else cur
            continue
        var sym = node.sym
        var start = Int(node.data)
        if not visited:
            work.append((cur, True))
            for i in range(ar - 1, -1, -1):
                work.append((arena.arg_pool[start + i], False))
        else:
            var new_args = List[TermId](capacity=ar)
            var changed = False
            for i in range(ar):
                var oc = arena.arg_pool[start + i]
                var nc = memo.get(oc).or_else(oc)
                if nc != oc:
                    changed = True
                new_args.append(nc)
            memo[cur] = arena.mk_app(sym, new_args) if changed else cur
    return memo.get(root).or_else(root)


def _collapse_to_single_sym(
    mut arena: TermArena,
    clauses: List[List[Literal]],
    target_tid: TermId,
) -> List[List[Literal]]:
    """MetiTarski `RCF.sml:414` `univ_relax_fm`: collapse all non-`pi` 0-ary Skolems to `target_tid`."""
    var memo = Dict[TermId, TermId]()
    var out = List[List[Literal]](capacity=len(clauses))
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        var ncl = List[Literal](capacity=len(cl))
        for li in range(len(cl)):
            var root = cl[li].atom
            var work: List[Tuple[TermId, Bool]] = [(root, False)]
            while len(work) > 0:
                var item = work.pop()
                var cur = item[0]
                var visited = item[1]
                if cur in memo:
                    continue
                ref node = arena.nodes[Int(cur)]
                if node.kind != KIND_APP:
                    memo[cur] = cur
                    continue
                var ar = Int(node.arity)
                if ar == 0:
                    memo[cur] = cur if node.sym == SYM_PI else target_tid
                    continue
                var sym = node.sym
                var start = Int(node.data)
                if not visited:
                    work.append((cur, True))
                    for i in range(ar - 1, -1, -1):
                        work.append((arena.arg_pool[start + i], False))
                else:
                    var new_args = List[TermId](capacity=ar)
                    var changed = False
                    for i in range(ar):
                        var oc = arena.arg_pool[start + i]
                        var nc = memo.get(oc).or_else(oc)
                        if nc != oc:
                            changed = True
                        new_args.append(nc)
                    memo[cur] = arena.mk_app(sym, new_args) if changed else cur
            ncl.append(Literal(cl[li].negated, memo.get(root).or_else(root)))
        out.append(ncl^)
    return out^


def _eliminate_linear_eqs(
    mut arena: TermArena,
    clauses: List[List[Literal]],
) raises -> Tuple[List[List[Literal]], List[Tuple[SymId, TermId]], Bool]:
    """MetiTarski `RCF.sml:482` constdef & linear variable elimination (`x = P(other_vars)`).

    Returns `(reduced_clauses, elim_defs, immediate_unsat)`.
    Eliminating `x = P(other_vars)` is an exact equivalence over R and reduces problem dimension!
    """
    var cur = clauses.copy()
    var elim_defs = List[Tuple[SymId, TermId]]()

    for _ in range(4):
        var found_idx = -1
        var elim_sym: SymId = 0
        var repl_tid: TermId = 0

        for ci in range(len(cur)):
            ref cl = cur[ci]
            if len(cl) != 1:
                continue
            ref lit = cl[0]
            if lit.negated or not arena.is_app(lit.atom) or arena.nodes[Int(lit.atom)].sym != SYM_EQ:
                continue
            var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
            var rf_opt = lower_rfrac(arena, diff, max_terms=64)
            if not rf_opt:
                continue
            var rf = rf_opt.take()
            if len(rf.guards) > 0 or not rf.den.is_const() or rf.den.const_val().sign() == 0:
                continue
            var p = rf.num.copy()
            if p.is_const():
                if p.const_val().sign() != 0:
                    return (cur^, elim_defs^, True)
                continue
            if len(p.terms) > 7:
                continue
            # Look for a non-`pi` 0-ary Skolem appearing strictly linearly in `p` (deg 1, single term).
            var atom_counts = Dict[TermId, Int]()
            var atom_lin_term = Dict[TermId, Int]()
            for ti in range(len(p.terms)):
                ref tm = p.terms[ti]
                for fi in range(len(tm.mono.factors)):
                    var aid = tm.mono.factors[fi].atom
                    atom_counts[aid] = atom_counts.get(aid).or_else(0) + 1
                    if len(tm.mono.factors) == 1 and tm.mono.factors[0].exp == 1:
                        atom_lin_term[aid] = ti
            # Prefer constdef (`len(p.terms) <= 2` with constant rest) over multi-var linear def.
            for ti in range(len(p.terms)):
                ref tm = p.terms[ti]
                if len(tm.mono.factors) == 1 and tm.mono.factors[0].exp == 1:
                    var aid = tm.mono.factors[0].atom
                    if (atom_counts.get(aid).or_else(0) == 1
                            and arena.is_app(aid)
                            and Int(arena.nodes[Int(aid)].arity) == 0
                            and arena.nodes[Int(aid)].sym != SYM_PI):
                        var cx = tm.coeff
                        if cx.sign() == 0:
                            continue
                        var rest_terms = List[SPolyTerm](capacity=len(p.terms) - 1)
                        for k in range(len(p.terms)):
                            if k != ti:
                                rest_terms.append(p.terms[k].copy())
                        var rest_p = SPoly(rest_terms^)
                        var rhs_p = spoly_scale(spoly_neg(rest_p), Rational(1) / cx)
                        var cand_sym = arena.nodes[Int(aid)].sym
                        var cand_repl = spoly_to_term(arena, rhs_p)
                        var rhs_syms = Dict[SymId, Bool]()
                        arena.collect_ground_syms(cand_repl, rhs_syms)
                        if cand_sym in rhs_syms:
                            continue
                        elim_sym = cand_sym
                        repl_tid = cand_repl
                        found_idx = ci
                        break
            if found_idx >= 0:
                break

        if found_idx < 0:
            break

        elim_defs.append((elim_sym, repl_tid))
        var nxt = List[List[Literal]](capacity=len(cur) - 1)
        for ci in range(len(cur)):
            if ci == found_idx:
                continue
            ref cl = cur[ci]
            var ncl = List[Literal](capacity=len(cl))
            for li in range(len(cl)):
                var na = _subst_sym_in_term(arena, cl[li].atom, elim_sym, repl_tid)
                ncl.append(Literal(cl[li].negated, na))
            nxt.append(ncl^)
        cur = nxt^

    return (cur^, elim_defs^, False)


def _back_substitute_model(
    arena: TermArena,
    orig_clauses: List[List[Literal]],
    elim_defs: List[Tuple[SymId, TermId]],
    mut model: Dict[SymId, Rational],
) raises -> Bool:
    """Reconstruct eliminated variables in reverse order and verify on `orig_clauses`."""
    for i in range(len(elim_defs) - 1, -1, -1):
        var sym_x = elim_defs[i][0]
        var rhs_t = elim_defs[i][1]
        var ev_opt = _eval_term_rat(arena, rhs_t, model)
        if not ev_opt:
            return False
        model[sym_x] = ev_opt.value()
    return _model_satisfies_clauses(arena, orig_clauses, model)


@fieldwise_init
struct _Interval(Copyable, Movable):
    var has_lo: Bool
    var lo: Rational
    var lo_strict: Bool
    var has_hi: Bool
    var hi: Rational
    var hi_strict: Bool

    def __init__(out self) raises:
        self.has_lo = False
        self.lo = Rational(0)
        self.lo_strict = False
        self.has_hi = False
        self.hi = Rational(0)
        self.hi_strict = False

    def tighten_lo(mut self, val: Rational, strict: Bool) raises:
        if not self.has_lo or val > self.lo or (val == self.lo and strict):
            self.has_lo = True
            self.lo = val
            self.lo_strict = strict

    def tighten_hi(mut self, val: Rational, strict: Bool) raises:
        if not self.has_hi or val < self.hi or (val == self.hi and strict):
            self.has_hi = True
            self.hi = val
            self.hi_strict = strict

    def is_empty(self) raises -> Bool:
        if not self.has_lo or not self.has_hi:
            return False
        if self.lo > self.hi:
            return True
        if self.lo == self.hi and (self.lo_strict or self.hi_strict):
            return True
        return False


# ---- Tier-1.5: Univariate polynomial refutation delegated to `poly_mojo` (`coverings_solve`) ----


def _sturm_check_unit_unsat(
    coeffs: List[Rational],
    sym: SymId,
    negated: Bool,
    box: _Interval,
) -> Bool:
    """Delegate single-polynomial univariate refutation on `box` directly to `poly_mojo`."""
    return check_univar_poly_unsat_on_box(
        coeffs, sym, negated,
        box.has_lo, box.lo, box.lo_strict,
        box.has_hi, box.hi, box.hi_strict,
        max_steps=300_000,
    )


struct _UnivarConstraint(Copyable, Movable):
    var atom: TermId
    var coeffs: List[Rational]
    var sym: SymId
    var negated: Bool

    def __init__(out self, atom: TermId, var coeffs: List[Rational], sym: SymId, negated: Bool):
        self.atom = atom
        self.coeffs = coeffs^
        self.sym = sym
        self.negated = negated

    def __init__(out self, *, copy: Self):
        self.atom = copy.atom
        self.coeffs = copy.coeffs.copy()
        self.sym = copy.sym
        self.negated = copy.negated


def _icp_and_sturm_check_unsat(
    mut arena: TermArena,
    clauses: List[List[Literal]],
    mut boxes: Dict[TermId, _Interval],
    mut univar_polys: List[_UnivarConstraint],
) raises -> UInt8:
    """Tier-1 ICP box extraction (linear + sum-of-squares + 2-var propagation).

    Populates `boxes` with exact rational variable bounds and `univar_polys` with degree 2..24
    univariate unit constraints for deferred Tier-1.4 Sturm checking (AFTER Tier-1.25 SAT probing!).
    Returns: `0` = inconclusive, `1` = ICP UNSAT.
    """
    var eq_sq_consts = List[Tuple[TermId, Rational]]()
    var lin2_units = List[Tuple[TermId, Rational, TermId, Rational, Rational, SymId, Bool]]()
    var sq_lin_units = List[Tuple[TermId, Rational, TermId, Rational, Rational]]()

    for i in range(len(clauses)):
        ref cl = clauses[i]
        if len(cl) != 1:
            continue
        var lit = cl[0]
        if not arena.is_app(lit.atom):
            continue
        var sym = arena.nodes[Int(lit.atom)].sym
        if sym != SYM_LE and sym != SYM_EQ:
            continue
        var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
        var rf_opt = lower_rfrac(arena, diff, max_terms=256)
        if not rf_opt:
            continue
        var rf = rf_opt.take()
        if len(rf.guards) > 0 or not rf.den.is_const():
            continue
        var dv = rf.den.const_val()
        if dv.sign() == 0:
            continue
        var p = rf.num.copy()
        if p.is_const():
            var cv = p.const_val() / dv
            var holds = (cv.sign() <= 0) if sym == SYM_LE else (cv.sign() == 0)
            if lit.negated:
                holds = not holds
            if not holds:
                return 1
            continue
        # Definite positive polynomial <= 0 or = 0 is immediately UNSAT!
        if not lit.negated and dv.sign() > 0 and p.is_strictly_positive_definite():
            return 1
        if not lit.negated and dv.sign() < 0 and p.is_strictly_positive_definite():
            # `pos_def / neg <= 0` is always true, skip.
            continue

        # Sum-of-squares box extraction (`c0 + sum c_k * x_k^2 <= 0` or `= 0`, e.g. `SINS^2 + COSS^2 = 1`)!
        if not lit.negated and len(p.terms) >= 2:
            var c0 = Rational(0)
            var ok_sos = True
            var sq_atoms = List[TermId]()
            var sq_coeffs = List[Rational]()
            for k in range(len(p.terms)):
                ref t = p.terms[k]
                var tc = t.coeff / dv
                if t.mono.is_one():
                    c0 = c0 + tc
                elif len(t.mono.factors) == 1 and t.mono.factors[0].exp == 2:
                    sq_atoms.append(t.mono.factors[0].atom)
                    sq_coeffs.append(tc)
                else:
                    ok_sos = False
                    break
            if ok_sos and len(sq_atoms) >= 1:
                var all_pos = c0.sign() < 0
                var all_neg = c0.sign() > 0
                for k in range(len(sq_coeffs)):
                    if sq_coeffs[k].sign() <= 0:
                        all_pos = False
                    if sq_coeffs[k].sign() >= 0:
                        all_neg = False
                if all_pos or (sym == SYM_EQ and all_neg):
                    for k in range(len(sq_atoms)):
                        var r_sq = (-c0) / sq_coeffs[k]
                        if r_sq.sign() >= 0:
                            var r_ceil_int = (r_sq.numerator() + r_sq.denominator() - Integer(1)) // r_sq.denominator()
                            try:
                                var r_i = Int(r_ceil_int)
                                if r_i >= 0 and r_i <= 1_000_000_000:
                                    var b_int = Int(sqrt(Float64(r_i)))
                                    var b_rat = Rational(b_int)
                                    while b_rat * b_rat < r_sq:
                                        b_int += 1
                                        b_rat = Rational(b_int)
                                    var aid = sq_atoms[k]
                                    if aid not in boxes:
                                        boxes[aid] = _Interval()
                                    boxes[aid].tighten_lo(-b_rat, False)
                                    boxes[aid].tighten_hi(b_rat, False)
                                    if boxes[aid].is_empty():
                                        return 1
                                    if len(sq_atoms) == 1 and sym == SYM_EQ:
                                        eq_sq_consts.append((aid, r_sq))
                            except:
                                pass

        # Collect 2-variable linear units (`a*x + b*y + c <= 0` / `=` / `> 0`) and
        # square-linear equalities (`c_sq * x^2 + c_lin * y + c0 = 0`, e.g. `SP^2 = 1 + X`)!
        if len(p.terms) >= 2 and len(p.terms) <= 3:
            var l2_atoms = List[TermId]()
            var l2_coeffs = List[Rational]()
            var l2_c0 = Rational(0)
            var ok_l2 = True
            for k in range(len(p.terms)):
                ref t = p.terms[k]
                var tc = t.coeff / dv
                if t.mono.is_one():
                    l2_c0 = l2_c0 + tc
                elif len(t.mono.factors) == 1 and t.mono.factors[0].exp == 1:
                    l2_atoms.append(t.mono.factors[0].atom)
                    l2_coeffs.append(tc)
                else:
                    ok_l2 = False
                    break
            if ok_l2 and len(l2_atoms) == 2:
                lin2_units.append((l2_atoms[0], l2_coeffs[0], l2_atoms[1], l2_coeffs[1], l2_c0, sym, lit.negated))
            elif sym == SYM_EQ and not lit.negated:
                var has_sq = False
                var sq_a: TermId = 0
                var sq_c = Rational(0)
                var has_lin = False
                var lin_a: TermId = 0
                var lin_c = Rational(0)
                var sl_c0 = Rational(0)
                var ok_sl = True
                for k in range(len(p.terms)):
                    ref t = p.terms[k]
                    var tc = t.coeff / dv
                    if t.mono.is_one():
                        sl_c0 = sl_c0 + tc
                    elif len(t.mono.factors) == 1 and t.mono.factors[0].exp == 2 and not has_sq:
                        has_sq = True
                        sq_a = t.mono.factors[0].atom
                        sq_c = tc
                    elif len(t.mono.factors) == 1 and t.mono.factors[0].exp == 1 and not has_lin:
                        has_lin = True
                        lin_a = t.mono.factors[0].atom
                        lin_c = tc
                    else:
                        ok_sl = False
                        break
                if ok_sl and has_sq and has_lin and sq_a != lin_a and sq_c.sign() != 0:
                    sq_lin_units.append((sq_a, sq_c, lin_a, lin_c, sl_c0))

        # Check if `p` is univariate in a single ground atom `x` (linear -> ICP, deg 2..24 -> Sturm).
        var has_x = False
        var x_atom: TermId = 0
        var max_deg = 0
        var is_univar = True
        for k in range(len(p.terms)):
            ref t = p.terms[k]
            if t.mono.is_one():
                continue
            if len(t.mono.factors) == 1:
                var a_id = t.mono.factors[0].atom
                var deg = t.mono.factors[0].exp
                if not has_x:
                    has_x = True
                    x_atom = a_id
                elif x_atom != a_id:
                    is_univar = False
                    break
                if deg > max_deg:
                    max_deg = deg
            else:
                is_univar = False
                break

        if not is_univar or not has_x:
            continue

        if max_deg == 1:
            var a_coeff = Rational(0)
            var b_const = Rational(0)
            for k in range(len(p.terms)):
                ref t = p.terms[k]
                if t.mono.is_one():
                    b_const = t.coeff / dv
                else:
                    a_coeff = t.coeff / dv
            if a_coeff.sign() != 0:
                if x_atom not in boxes:
                    boxes[x_atom] = _Interval()
                var bound = -b_const / a_coeff
                if sym == SYM_EQ and not lit.negated:
                    boxes[x_atom].tighten_lo(bound, False)
                    boxes[x_atom].tighten_hi(bound, False)
                elif sym == SYM_LE:
                    if not lit.negated:
                        if a_coeff.sign() > 0:
                            boxes[x_atom].tighten_hi(bound, False)
                        else:
                            boxes[x_atom].tighten_lo(bound, False)
                    else:
                        if a_coeff.sign() > 0:
                            boxes[x_atom].tighten_lo(bound, True)
                        else:
                            boxes[x_atom].tighten_hi(bound, True)
                if boxes[x_atom].is_empty():
                    return 1
        elif max_deg <= 24:
            var coeffs = List[Rational](capacity=max_deg + 1)
            for _ in range(max_deg + 1):
                coeffs.append(Rational(0))
            for k in range(len(p.terms)):
                ref t = p.terms[k]
                var d = 0 if t.mono.is_one() else t.mono.factors[0].exp
                coeffs[d] = coeffs[d] + (t.coeff / dv)
            univar_polys.append(_UnivarConstraint(x_atom, coeffs^, sym, lit.negated))

    # Sound post-pass: tight rational brackets for `x^2 = q` (e.g. `S2^2 = 2`, `S2 >= 0`),
    # 2-var linear propagation (`X <= pi/2 - 1e-7`), and `x^2 = a*y + c` (`SP^2 = 1 + X`)!
    var pi_tid = arena.mk_const(SYM_PI)
    var pi_b7 = _pi_bounds_7()
    var pi_lo_r = pi_b7[0]
    var pi_hi_r = pi_b7[1]

    for i in range(len(eq_sq_consts)):
        var aid = eq_sq_consts[i][0]
        var r_sq = eq_sq_consts[i][1]
        if aid in boxes and boxes[aid].has_lo and boxes[aid].lo.sign() >= 0 and r_sq.sign() > 0:
            try:
                var rf = Float64(Int(r_sq.numerator())) / Float64(Int(r_sq.denominator()))
                var scale_i = 10_000_000
                var s_int = Int(sqrt(rf) * Float64(scale_i))
                var lo_r = Rational(Integer(s_int - 2 if s_int > 2 else 0), Integer(scale_i))
                var hi_r = Rational(Integer(s_int + 2), Integer(scale_i))
                var eps = Rational(Integer(1), Integer(scale_i))
                var guard = 0
                while lo_r * lo_r > r_sq and lo_r.sign() > 0 and guard < 8:
                    lo_r = lo_r - eps
                    guard += 1
                guard = 0
                while hi_r * hi_r < r_sq and guard < 8:
                    hi_r = hi_r + eps
                    guard += 1
                if lo_r * lo_r <= r_sq and hi_r * hi_r >= r_sq:
                    boxes[aid].tighten_lo(lo_r, False)
                    boxes[aid].tighten_hi(hi_r, False)
                    if boxes[aid].is_empty():
                        return 1
            except:
                pass

    for _ in range(2):
        for i in range(len(lin2_units)):
            var a0 = lin2_units[i][0]
            var c0 = lin2_units[i][1]
            var a1 = lin2_units[i][2]
            var c1 = lin2_units[i][3]
            var k0 = lin2_units[i][4]
            var lsym = lin2_units[i][5]
            var lneg = lin2_units[i][6]
            if lsym == SYM_EQ and lneg:
                continue
            # Propagate from `a1` to `a0`, then `a0` to `a1`.
            for dir in range(2):
                var tgt = a0 if dir == 0 else a1
                var ct = c0 if dir == 0 else c1
                var src = a1 if dir == 0 else a0
                var cs = c1 if dir == 0 else c0
                var sbx = boxes[src].copy() if src in boxes else _Interval()
                if src == pi_tid:
                    sbx.tighten_lo(pi_lo_r, True)
                    sbx.tighten_hi(pi_hi_r, True)
                    if sbx.is_empty():
                        return 1
                if not (sbx.has_lo and sbx.has_hi) or ct.sign() == 0:
                    continue
                if tgt not in boxes:
                    boxes[tgt] = _Interval()
                if lsym == SYM_EQ:
                    var v1 = (-k0 - cs * sbx.lo) / ct
                    var v2 = (-k0 - cs * sbx.hi) / ct
                    boxes[tgt].tighten_lo(v1 if v1 <= v2 else v2, False)
                    boxes[tgt].tighten_hi(v1 if v1 >= v2 else v2, False)
                elif not lneg:
                    # ct*tgt <= -k0 - cs*src  (upper bound on RHS)
                    var rhs_ub = (-k0 - cs * sbx.lo) if cs.sign() > 0 else (-k0 - cs * sbx.hi)
                    var bnd = rhs_ub / ct
                    if ct.sign() > 0:
                        boxes[tgt].tighten_hi(bnd, False)
                    else:
                        boxes[tgt].tighten_lo(bnd, False)
                else:
                    # ct*tgt > -k0 - cs*src  (lower bound on RHS)
                    var rhs_lb = (-k0 - cs * sbx.hi) if cs.sign() > 0 else (-k0 - cs * sbx.lo)
                    var bnd = rhs_lb / ct
                    if ct.sign() > 0:
                        boxes[tgt].tighten_lo(bnd, True)
                    else:
                        boxes[tgt].tighten_hi(bnd, True)
                if boxes[tgt].is_empty():
                    return 1

        for i in range(len(sq_lin_units)):
            var sq_a = sq_lin_units[i][0]
            var sq_c = sq_lin_units[i][1]
            var lin_a = sq_lin_units[i][2]
            var lin_c = sq_lin_units[i][3]
            var k0 = sq_lin_units[i][4]
            if lin_a in boxes and boxes[lin_a].has_lo and boxes[lin_a].has_hi:
                var ylo = boxes[lin_a].lo
                var yhi = boxes[lin_a].hi
                var r1 = (-k0 - lin_c * ylo) / sq_c
                var r2 = (-k0 - lin_c * yhi) / sq_c
                var r_hi = r1 if r1 >= r2 else r2
                if r_hi.sign() < 0:
                    return 1
                var r_ceil_int = (r_hi.numerator() + r_hi.denominator() - Integer(1)) // r_hi.denominator()
                try:
                    var r_i = Int(r_ceil_int)
                    if r_i >= 0 and r_i <= 1_000_000_000:
                        var b_int = Int(sqrt(Float64(r_i)))
                        var b_rat = Rational(b_int)
                        while b_rat * b_rat < r_hi:
                            b_int += 1
                            b_rat = Rational(b_int)
                        if sq_a not in boxes:
                            boxes[sq_a] = _Interval()
                        boxes[sq_a].tighten_lo(-b_rat, False)
                        boxes[sq_a].tighten_hi(b_rat, False)
                        if boxes[sq_a].is_empty():
                            return 1
                except:
                    pass

    return 0


def _sample_interval_points(box: _Interval) raises -> List[Rational]:
    """Generate 7 exact rational interior sample points inside `box`."""
    var pts = List[Rational](capacity=7)
    if box.has_lo and box.has_hi:
        var span = box.hi - box.lo
        if span.sign() == 0:
            pts.append(box.lo)
            return pts^
        pts.append((box.lo + box.hi) / Rational(2))
        pts.append(box.lo + span / Rational(4))
        pts.append(box.lo + (span * Rational(3)) / Rational(4))
        pts.append(box.lo + span / Rational(8))
        pts.append(box.lo + (span * Rational(7)) / Rational(8))
        pts.append(box.lo + span / Rational(64))
        pts.append(box.hi - span / Rational(64))
    elif box.has_lo:
        pts.append(box.lo + Rational(Integer(1), Integer(2)))
        pts.append(box.lo + Rational(1))
        pts.append(box.lo + Rational(Integer(1), Integer(8)))
        pts.append(box.lo + Rational(2))
        pts.append(box.lo + Rational(5))
        pts.append(box.lo + Rational(20))
        pts.append(box.lo + Rational(Integer(1), Integer(64)))
    elif box.has_hi:
        pts.append(box.hi - Rational(Integer(1), Integer(2)))
        pts.append(box.hi - Rational(1))
        pts.append(box.hi - Rational(Integer(1), Integer(8)))
        pts.append(box.hi - Rational(2))
        pts.append(box.hi - Rational(5))
        pts.append(box.hi - Rational(20))
        pts.append(box.hi - Rational(Integer(1), Integer(64)))
    else:
        pts.append(Rational(0))
        pts.append(Rational(Integer(1), Integer(2)))
        pts.append(Rational(Integer(-1), Integer(2)))
        pts.append(Rational(1))
        pts.append(Rational(-1))
        pts.append(Rational(2))
        pts.append(Rational(-2))
    return pts^


def _probe_icp_box_sat(
    arena: TermArena,
    clauses: List[List[Literal]],
    boxes: Dict[TermId, _Interval],
) raises -> Optional[Dict[SymId, Rational]]:
    """Tier 1.25: Fast exact-rational box-interior witness probing.

    Tests up to 7 deterministic exact rational points inside the ICP box; if any satisfies
    all clauses in exact `Rational` arithmetic, returns that certified rational witness model!
    """
    var syms = Dict[SymId, Bool]()
    for i in range(len(clauses)):
        ref cl = clauses[i]
        for j in range(len(cl)):
            arena.collect_ground_syms(cl[j].atom, syms)
    if len(syms) == 0 or len(syms) > 8:
        return None

    # Map each SymId to its ICP interval box (if any).
    var sym_boxes = Dict[SymId, _Interval]()
    for entry in boxes.items():
        var tid = entry.key
        if arena.is_app(tid) and Int(arena.nodes[Int(tid)].arity) == 0:
            sym_boxes[arena.nodes[Int(tid)].sym] = entry.value.copy()

    var sym_list = List[SymId](capacity=len(syms))
    var sym_pts = List[List[Rational]](capacity=len(syms))
    var pi_b14 = _pi_bounds_14()
    for sid in syms:
        sym_list.append(sid)
        if sid == SYM_PI:
            var bx_pi = sym_boxes[sid].copy() if sid in sym_boxes else _Interval()
            bx_pi.tighten_lo(pi_b14[0], True)
            bx_pi.tighten_hi(pi_b14[1], True)
            if bx_pi.is_empty():
                return None
            var p_one: List[Rational] = [(bx_pi.lo + bx_pi.hi) / Rational(2)]
            sym_pts.append(p_one^)
        else:
            var bx = sym_boxes[sid].copy() if sid in sym_boxes else _Interval()
            sym_pts.append(_sample_interval_points(bx))

    # Test 7 diagonal/staggered probe assignments across all variables.
    for trial in range(7):
        var model = Dict[SymId, Rational]()
        for si in range(len(sym_list)):
            ref pts = sym_pts[si]
            var pick = (trial + si * 2) % len(pts)
            model[sym_list[si]] = pts[pick]
        if _model_satisfies_clauses(arena, clauses, model):
            return model^
    return None


def sturm_deduce_sf_bounds(
    mut arena: TermArena,
    lits: List[Literal],
) raises -> List[List[Literal]]:
    """Exact Sturm nonlinear special-function deduction:

    If a clause contains a literal `L` whose canonical form is a univariate polynomial `P(sf) <= 0`
    or `~(P(sf) <= 0)` of degree 2..12 in a single special-function atom `sf`, test clean rational
    cutpoints `c` via exact Sturm root counting:
      - If `L` is UNSAT for all `sf >= c`, soundly infer `(sf <= c) | (clause \\ {L})`.
      - If `L` is UNSAT for all `sf <= c`, soundly infer `(c <= sf) | (clause \\ {L})`.
      - If `L` is UNSAT for all real `sf`, soundly infer `(clause \\ {L})`.
    """
    from .term import is_special_sym
    var out = List[List[Literal]]()
    for idx in range(len(lits)):
        var lit = lits[idx]
        if not arena.is_app(lit.atom):
            continue
        var sym = arena.nodes[Int(lit.atom)].sym
        if sym != SYM_LE and sym != SYM_EQ:
            continue
        var diff = arena.mk_binary(SYM_SUB, arena.arg(lit.atom, 0), arena.arg(lit.atom, 1))
        var rf_opt = lower_rfrac(arena, diff, max_terms=64)
        if not rf_opt:
            continue
        var rf = rf_opt.take()
        if len(rf.guards) > 0 or not rf.den.is_const():
            continue
        var dv = rf.den.const_val()
        if dv.sign() == 0:
            continue
        var p = rf.num.copy()
        var has_sf = False
        var sf_atom: TermId = 0
        var max_deg = 0
        var is_univar = True
        for k in range(len(p.terms)):
            ref t = p.terms[k]
            if t.mono.is_one():
                continue
            if len(t.mono.factors) == 1:
                var a_id = t.mono.factors[0].atom
                var deg = t.mono.factors[0].exp
                if not has_sf:
                    if not arena.is_app(a_id) or not is_special_sym(arena.nodes[Int(a_id)].sym, Int(arena.nodes[Int(a_id)].arity)):
                        is_univar = False
                        break
                    has_sf = True
                    sf_atom = a_id
                elif sf_atom != a_id:
                    is_univar = False
                    break
                if deg > max_deg:
                    max_deg = deg
            else:
                is_univar = False
                break
        if not is_univar or not has_sf or max_deg < 2 or max_deg > 12:
            continue

        var coeffs = List[Rational](capacity=max_deg + 1)
        for _ in range(max_deg + 1):
            coeffs.append(Rational(0))
        for k in range(len(p.terms)):
            ref t = p.terms[k]
            var d = 0 if t.mono.is_one() else t.mono.factors[0].exp
            coeffs[d] = coeffs[d] + (t.coeff / dv)

        var rest = List[Literal](capacity=len(lits) - 1)
        for j in range(len(lits)):
            if j != idx:
                rest.append(lits[j])

        # Check global UNSAT on (-inf, +inf).
        var all_real = _Interval()
        if _sturm_check_unit_unsat(coeffs, sym, lit.negated, all_real):
            out.append(rest^)
            return out^

        # Test clean rational cutpoints `c` for implied `sf <= c` or `c <= sf`.
        var cuts: List[Rational] = [
            Rational(0), Rational(1), Rational(-1),
            Rational(Integer(1), Integer(2)), Rational(Integer(-1), Integer(2)),
            Rational(2), Rational(-2), Rational(5), Rational(-5),
        ]
        var found_hi = False
        var found_lo = False
        for ci in range(len(cuts)):
            var c = cuts[ci]
            if not found_hi:
                var hi_box = _Interval(True, c, False, False, Rational(0), False)
                if _sturm_check_unit_unsat(coeffs, sym, lit.negated, hi_box):
                    var cl = rest.copy()
                    var c_term = arena.mk_rat(c)
                    cl.append(Literal(False, arena.mk_binary(SYM_LE, sf_atom, c_term)))
                    out.append(cl^)
                    found_hi = True
            if not found_lo:
                var lo_box = _Interval(False, Rational(0), False, True, c, False)
                if _sturm_check_unit_unsat(coeffs, sym, lit.negated, lo_box):
                    var cl = rest.copy()
                    var c_term = arena.mk_rat(c)
                    cl.append(Literal(False, arena.mk_binary(SYM_LE, c_term, sf_atom)))
                    out.append(cl^)
                    found_lo = True
            if found_hi and found_lo:
                break
        if found_hi or found_lo:
            return out^
    return out^


struct RCFEngine(Movable):
    """In-process RCF oracle with:
      - Tier 0:   Model-History ring buffer
      - Tier 0.5: Exact canonical cache + subset UNSAT cache (`RCF.sml` `rcf_fml_ht`)
      - Tier 0.75: Constdef & linear variable elimination (`RCF.sml` `no_constdefs`)
      - Tier 1:   Linear + sum-of-squares ICP
      - Tier 1.25: Exact-rational box-interior witness probing
      - Tier 1.5: Complete exact multi-polynomial univariate CAD (`Sturm.sml` + `RealAlg.sml`)
      - Tier 1.6: Univariate relaxation SAT filter (`RCF.sml` `univ_relax_fm`)
      - Tier 1.75: Nonlinear branch-and-prune multivariate ICP (`IntvlsFP.sml` `bap_on_fml`)
      - Tier 2/3: In-process `z3_mojo` (`libz3` `qfnra-nlsat` / `QF_NRA` / `NRA`)
    """

    var model_history: List[Dict[SymId, Rational]]
    var cache: Dict[String, UInt8]
    var cache_used_smt: Dict[String, Bool]
    var unsat_cores: List[List[String]]
    var unsat_core_used_smt: List[Bool]
    var last_unsat_used_smt: Bool
    var max_models: Int
    var max_cache: Int
    var max_unsat_cores: Int
    var rlimit: Int
    var tlimit_ms: Int
    var stats: RCFStats
    var _z3_ctx: Optional[Z3Context]
    var _z3_tac_univ: Optional[Z3Tactic]
    var _z3_tac_multiv: Optional[Z3Tactic]
    var _z3_tac_univ_quick: Optional[Z3Tactic]
    var _z3_tac_multiv_quick: Optional[Z3Tactic]

    def __init__(
        out self,
        rlimit: Int = 100_000,
        tlimit_ms: Int = 250,
        max_models: Int = 64,
        max_cache: Int = 4096,
    ):
        self.model_history = List[Dict[SymId, Rational]]()
        self.cache = Dict[String, UInt8]()
        self.cache_used_smt = Dict[String, Bool]()
        self.unsat_cores = List[List[String]]()
        self.unsat_core_used_smt = List[Bool]()
        self.last_unsat_used_smt = False
        self.max_models = max_models
        self.max_cache = max_cache
        self.max_unsat_cores = 512
        self.rlimit = rlimit
        self.tlimit_ms = tlimit_ms
        self.stats = RCFStats()
        self._z3_ctx = None
        self._z3_tac_univ = None
        self._z3_tac_multiv = None
        self._z3_tac_univ_quick = None
        self._z3_tac_multiv_quick = None

    def _get_z3_ctx(mut self) raises -> Z3Context:
        """Lazily initialize and reuse a single `Z3Context` per `RCFEngine`."""
        if not self._z3_ctx:
            self._z3_ctx = Z3Context()
        return self._z3_ctx.value().copy()

    def _get_z3_tactic(mut self, is_univariate: Bool, quick: Bool = False) raises -> Z3Tactic:
        """Build and cache Original MetiTarski 2.4's Z3 tactic pipelines (`SMT.sml:543-606, 660`),
        with `tseitin-cnf` placed immediately before `nlsat` so Z3 5.3.3's `factor`/`simplify`
        rewrites never feed non-CNF goals into `nlsat`:

        - Full univariate (`len(xvars) == 1`): `nlsat_no_factor_str`
        - Full multivariate (`len(xvars) >= 2`): `nlsat_factor_before_str`
        - Quick speculative (`quick=True`): `nlsat_quick_check_{univ,multiv}_str` (`:max-conflicts 3`)
        """
        var ctx = self._get_z3_ctx()
        if quick:
            if is_univariate:
                if not self._z3_tac_univ_quick:
                    self._z3_tac_univ_quick = _build_nlsat_tactic(ctx, factor=False, quick=True, with_min_mag=True)
                return self._z3_tac_univ_quick.value().copy()
            if not self._z3_tac_multiv_quick:
                self._z3_tac_multiv_quick = _build_nlsat_tactic(ctx, factor=True, quick=True, with_min_mag=True)
            return self._z3_tac_multiv_quick.value().copy()
        if is_univariate:
            if not self._z3_tac_univ:
                self._z3_tac_univ = _build_nlsat_tactic(ctx, factor=False, quick=False, with_min_mag=True)
            return self._z3_tac_univ.value().copy()
        if not self._z3_tac_multiv:
            self._z3_tac_multiv = _build_nlsat_tactic(ctx, factor=True, quick=False, with_min_mag=False)
        return self._z3_tac_multiv.value().copy()

    def _record_model(mut self, var m: Dict[SymId, Rational]):
        if len(m) == 0:
            return
        # Guard against huge-denominator witnesses poisoning `_eval_term_rat` on high-degree queries.
        for entry in m.items():
            if (
                entry.value.numerator().magnitude_bit_length() > 36
                or entry.value.denominator().magnitude_bit_length() > 20
            ):
                return
        if len(self.model_history) >= self.max_models:
            _ = self.model_history.pop(0)
        self.model_history.append(m^)

    def _record_cache(mut self, key: String, verdict: UInt8):
        if len(self.cache) >= self.max_cache:
            self.cache.clear()
            self.cache_used_smt.clear()
        self.cache[key] = verdict

    def clear_unknown_cache(mut self):
        """Remove cached `RCF_UNKNOWN` entries before a full-budget retry."""
        var to_drop = List[String]()
        for entry in self.cache.items():
            if entry.value == RCF_UNKNOWN:
                to_drop.append(entry.key)
        for i in range(len(to_drop)):
            _ = self.cache.pop(to_drop[i], RCF_UNKNOWN)
            _ = self.cache_used_smt.pop(to_drop[i], False)

    def _record_unsat_core(mut self, clauses: List[List[Literal]], used_smt: Bool = False):
        if len(clauses) == 0 or len(clauses) > 12:
            return
        var keys = List[String](capacity=len(clauses))
        var seen = Dict[String, Bool]()
        for i in range(len(clauses)):
            var k = _clause_key(clauses[i])
            if k not in seen:
                seen[k] = True
                keys.append(k^)
        if len(self.unsat_cores) >= self.max_unsat_cores:
            _ = self.unsat_cores.pop(0)
            _ = self.unsat_core_used_smt.pop(0)
        self.unsat_cores.append(keys^)
        self.unsat_core_used_smt.append(used_smt)

    def _has_subset_unsat(self, clauses: List[List[Literal]]) -> Tuple[Bool, Bool]:
        if len(self.unsat_cores) == 0:
            return (False, False)
        var q_set = Dict[String, Bool]()
        for i in range(len(clauses)):
            q_set[_clause_key(clauses[i])] = True
        var matched_smt = False
        for ci in range(len(self.unsat_cores) - 1, -1, -1):
            ref core = self.unsat_cores[ci]
            if len(core) > len(q_set):
                continue
            var sub = True
            for j in range(len(core)):
                if core[j] not in q_set:
                    sub = False
                    break
            if sub:
                if not self.unsat_core_used_smt[ci]:
                    return (True, False)
                matched_smt = True
        if matched_smt:
            return (True, True)
        return (False, False)

    def _finish_unsat(mut self, ckey: String, clauses: List[List[Literal]], used_smt: Bool = False) -> UInt8:
        self.last_unsat_used_smt = used_smt
        self._record_cache(ckey, RCF_UNSAT)
        self.cache_used_smt[ckey] = used_smt
        self._record_unsat_core(clauses, used_smt=used_smt)
        return RCF_UNSAT

    def _mk_z3_const_map(
        self,
        ctx: Z3Context,
        mut solver: Z3Solver,
        sym_list: List[SymId],
        inject_pi: Bool,
        tight_pi: Bool = False,
    ) raises -> Dict[SymId, Z3Ast]:
        """Create Z3 Real constants for `sym_list` and optionally assert sound `pi` bounds."""
        var const_map = Dict[SymId, Z3Ast]()
        for si in range(len(sym_list)):
            var sid = sym_list[si]
            var ct = ctx.mk_real_const(String("c_", Int(sid)))
            const_map[sid] = ct
            if sid == SYM_PI and inject_pi:
                _assert_pi_bounds_z3(ctx, solver, ct, tight=tight_pi)
        return const_map^

    def _assert_ground_clauses_z3(
        mut self,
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
                    self.stats.smt_unknowns += 1
                    return 2
                var psym = arena.nodes[Int(lit.atom)].sym
                if psym != SYM_LE and psym != SYM_EQ:
                    self.stats.smt_unknowns += 1
                    return 2
                var lt_opt = self._translate_term(arena, arena.arg(lit.atom, 0), ctx, const_map)
                var rt_opt = self._translate_term(arena, arena.arg(lit.atom, 1), ctx, const_map)
                if not lt_opt or not rt_opt:
                    self.stats.smt_unknowns += 1
                    return 2
                var atom_t = (
                    ctx.mk_le(lt_opt.value(), rt_opt.value())
                    if psym == SYM_LE
                    else ctx.mk_eq(lt_opt.value(), rt_opt.value())
                )
                z3_lits.append(ctx.mk_not(atom_t) if lit.negated else atom_t)
            solver.assert_formula(z3_lits[0] if len(z3_lits) == 1 else ctx.mk_or(z3_lits))
        return 0

    def _translate_term(
        self,
        arena: TermArena,
        root: TermId,
        ctx: Z3Context,
        const_map: Dict[SymId, Z3Ast],
    ) raises -> Optional[Z3Ast]:
        """Iterative translation of ground polynomial term to `z3_mojo.Ast`."""
        return self._translate_term_with_vars(arena, root, ctx, const_map, Dict[VarId, Z3Ast]())

    def _try_univar_cad(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        work_clauses: List[List[Literal]],
        elim_defs: List[Tuple[SymId, TermId]],
        s0: SymId,
        sym_boxes: Dict[SymId, _Interval],
        inject_pi_fallback: Bool,
        pi_lo: Rational,
        pi_hi: Rational,
        ckey: String,
    ) raises -> UInt8:
        """Tier 1.5: Complete exact multi-polynomial univariate CAD (`Sturm.sml` + `RealAlg.sml`)."""
        var bx = sym_boxes[s0].copy() if s0 in sym_boxes else _Interval()
        if s0 == SYM_PI and inject_pi_fallback:
            bx.tighten_lo(pi_lo, True)
            bx.tighten_hi(pi_hi, True)
        var t_cad0 = perf_counter_ns()
        var cad_res = decide_univariate_rcf(
            arena, work_clauses, s0,
            bx.has_lo, bx.lo, bx.lo_strict,
            bx.has_hi, bx.hi, bx.hi_strict,
            max_deg=20,
        )
        self.stats.cad_ns += Int(perf_counter_ns() - t_cad0)
        if cad_res[0] == CAD_UNSAT:
            self.stats.sturm_unsats += 1
            return self._finish_unsat(ckey, clauses)
        if cad_res[0] == CAD_SAT:
            if case .Some(qv) = cad_res[1]:
                var m = Dict[SymId, Rational]()
                m[s0] = qv
                if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, m):
                    self._record_model(m^)
            self._record_cache(ckey, RCF_SAT)
            return RCF_SAT
        return RCF_UNKNOWN

    def _try_pi_proj_cad(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        work_clauses: List[List[Literal]],
        elim_defs: List[Tuple[SymId, TermId]],
        x_sym: SymId,
        sym_boxes: Dict[SymId, _Interval],
        pi_lo: Rational,
        pi_hi: Rational,
        ckey: String,
    ) raises -> UInt8:
        """Tier 1.55: Sound `pi`-projection into 1D CAD for `(X, pi)` queries."""
        var x_only = List[List[Literal]](capacity=len(work_clauses))
        for ci in range(len(work_clauses)):
            var cl_syms = Dict[SymId, Bool]()
            for li in range(len(work_clauses[ci])):
                arena.collect_ground_syms(work_clauses[ci][li].atom, cl_syms)
            if SYM_PI not in cl_syms:
                x_only.append(work_clauses[ci].copy())
        if len(x_only) == 0:
            return RCF_UNKNOWN
        var bx = sym_boxes[x_sym].copy() if x_sym in sym_boxes else _Interval()
        var t_cadp = perf_counter_ns()
        var pcad = decide_univariate_rcf(
            arena, x_only, x_sym,
            bx.has_lo, bx.lo, bx.lo_strict,
            bx.has_hi, bx.hi, bx.hi_strict,
            max_deg=20,
        )
        self.stats.cad_ns += Int(perf_counter_ns() - t_cadp)
        if pcad[0] == CAD_UNSAT:
            self.stats.sturm_unsats += 1
            return self._finish_unsat(ckey, clauses)
        if pcad[0] == CAD_SAT:
            if case .Some(qv) = pcad[1]:
                var bx_pi = sym_boxes[SYM_PI].copy() if SYM_PI in sym_boxes else _Interval()
                bx_pi.tighten_lo(pi_lo, True)
                bx_pi.tighten_hi(pi_hi, True)
                if not bx_pi.is_empty():
                    var m = Dict[SymId, Rational]()
                    m[x_sym] = qv
                    m[SYM_PI] = (bx_pi.lo + bx_pi.hi) / Rational(2)
                    if _model_satisfies_clauses(arena, work_clauses, m):
                        if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, m):
                            self._record_model(m^)
                        self._record_cache(ckey, RCF_SAT)
                        return RCF_SAT
        return RCF_UNKNOWN

    def _try_univ_relax_sat(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        work_clauses: List[List[Literal]],
        elim_defs: List[Tuple[SymId, TermId]],
        sym_list: List[SymId],
        sym_tids: List[TermId],
        ckey: String,
    ) raises -> UInt8:
        """Tier 1.6: Univariate relaxation SAT filter (`RCF.sml:408-445` `univ_relax_fm`)."""
        var collapsed = _collapse_to_single_sym(arena, work_clauses, sym_tids[0])
        var u_res = decide_univariate_rcf(
            arena, collapsed, sym_list[0],
            False, Rational(0), False, False, Rational(0), False,
            max_deg=12,
        )
        if u_res[0] == CAD_SAT:
            if case .Some(qv) = u_res[1]:
                var m = Dict[SymId, Rational]()
                for si in range(len(sym_list)):
                    m[sym_list[si]] = qv
                if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, m):
                    self.stats.model_hits += 1
                    self._record_model(m^)
            self._record_cache(ckey, RCF_SAT)
            return RCF_SAT
        return RCF_UNKNOWN

    def _try_bap_icp(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        work_clauses: List[List[Literal]],
        elim_defs: List[Tuple[SymId, TermId]],
        sym_list: List[SymId],
        sym_tids: List[TermId],
        sym_boxes: Dict[SymId, _Interval],
        inject_pi_fallback: Bool,
        pi_lo: Rational,
        pi_hi: Rational,
        quick: Bool,
        ckey: String,
    ) raises -> UInt8:
        """Tier 1.75: Nonlinear branch-and-prune ICP (`IntvlsFP.sml` `bap_on_fml`), 1..6 variables."""
        var init_lo = List[Rational](capacity=len(sym_list))
        var init_hi = List[Rational](capacity=len(sym_list))
        var all_bounded = True
        for si in range(len(sym_list)):
            var sid = sym_list[si]
            if sid == SYM_PI and inject_pi_fallback:
                var bx_pi = sym_boxes[sid].copy() if sid in sym_boxes else _Interval()
                bx_pi.tighten_lo(pi_lo, True)
                bx_pi.tighten_hi(pi_hi, True)
                if bx_pi.is_empty():
                    self.stats.icp_unsats += 1
                    return self._finish_unsat(ckey, clauses)
                init_lo.append(bx_pi.lo)
                init_hi.append(bx_pi.hi)
            else:
                var bx = sym_boxes[sid].copy() if sid in sym_boxes else _Interval()
                if bx.has_lo and bx.has_hi:
                    init_lo.append(bx.lo)
                    init_hi.append(bx.hi)
                else:
                    all_bounded = False
                    var lo_f = bx.lo if bx.has_lo else (bx.hi - Rational(16) if bx.has_hi else Rational(-16))
                    var hi_f = bx.hi if bx.has_hi else (bx.lo + Rational(16) if bx.has_lo else Rational(16))
                    init_lo.append(lo_f)
                    init_hi.append(hi_f)
        if not (len(sym_list) >= 2 or all_bounded):
            return RCF_UNKNOWN
        var bap_depth = 10 if quick else 24
        var bap_boxes = 128 if quick else 4096
        var t_bap0 = perf_counter_ns()
        var bap_res = bap_multivar_icp(
            arena, work_clauses, sym_list, sym_tids, init_lo, init_hi, all_bounded,
            max_depth=bap_depth, max_boxes=bap_boxes,
        )
        self.stats.cad_ns += Int(perf_counter_ns() - t_bap0)
        if bap_res[0] == CAD_UNSAT:
            self.stats.icp_unsats += 1
            return self._finish_unsat(ckey, clauses)
        if bap_res[0] == CAD_SAT:
            if bap_res[1]:
                var bm = bap_res[1].value().copy()
                if SYM_PI in bm and (bm[SYM_PI] <= pi_lo or bm[SYM_PI] >= pi_hi):
                    return RCF_UNKNOWN
                if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, bm):
                    self.stats.model_hits += 1
                    self._record_model(bm^)
            self._record_cache(ckey, RCF_SAT)
            return RCF_SAT
        return RCF_UNKNOWN

    def _solve_z3_ground(
        mut self,
        arena: TermArena,
        clauses: List[List[Literal]],
        work_clauses: List[List[Literal]],
        elim_defs: List[Tuple[SymId, TermId]],
        syms: Dict[SymId, Bool],
        sym_list: List[SymId],
        inject_pi_fallback: Bool,
        quick: Bool,
        eff_tlim: Int,
        ckey: String,
        cache_unknown: Bool = True,
    ) raises -> UInt8:
        """Tier 2/3: In-process `z3_mojo` QF_NRA solver with MetiTarski 2.4 `nlsat` tactics."""
        self.stats.smt_calls += 1
        var ctx = self._get_z3_ctx()
        var max_atom_sz = 0
        for i in range(len(work_clauses)):
            for j in range(len(work_clauses[i])):
                var sz = Int(arena.nodes[Int(work_clauses[i][j].atom)].size)
                if sz > max_atom_sz:
                    max_atom_sz = sz
        var use_no_factor = (
            len(sym_list) == 1
            or (len(sym_list) == 2 and (SYM_PI in syms or max_atom_sz > 40))
        )
        var tac = self._get_z3_tactic(use_no_factor, quick=quick)
        var hard_tlim = eff_tlim if eff_tlim > 0 else (self.tlimit_ms if self.tlimit_ms > 0 else 250)
        var solver = tac.try_for(hard_tlim).to_solver()
        solver.set_timeout_ms(hard_tlim)
        if self.rlimit > 0:
            solver.set_rlimit(self.rlimit)

        var const_map = self._mk_z3_const_map(ctx, solver, sym_list, inject_pi_fallback, tight_pi=False)
        var assert_rc = self._assert_ground_clauses_z3(arena, ctx, solver, work_clauses, const_map)
        if assert_rc == 1:
            return self._finish_unsat(ckey, clauses)
        if assert_rc == 2:
            return RCF_UNKNOWN

        var t_smt0 = perf_counter_ns()
        var res = solver.check()
        self.stats.smt_ns += Int(perf_counter_ns() - t_smt0)
        if res.is_unsat():
            self.stats.smt_unsats += 1
            return self._finish_unsat(ckey, clauses, used_smt=True)
        if res.is_sat():
            self.stats.smt_sats += 1
            var m_opt = solver.get_model()
            if m_opt:
                var new_model = Dict[SymId, Rational]()
                var all_rat = True
                for i in range(len(sym_list)):
                    var sid = sym_list[i]
                    var r_opt = m_opt.value().get_rational(const_map[sid])
                    if not r_opt:
                        # Irrational algebraic model (`SMT.sml:525` parity): extract exact rational
                        # 12-digit lower bound from Z3 algebraic number; Tier 0 always verifies exact
                        # `Rational` satisfaction via `_model_satisfies_clauses` before claiming SAT!
                        var ev = m_opt.value().eval(const_map[sid], model_completion=True)
                        if ev and ev.value().is_algebraic_number():
                            var lo_ast = ctx.get_algebraic_number_lower(ev.value(), UInt32(12))
                            r_opt = lo_ast.as_rational()
                    if r_opt:
                        new_model[sid] = r_opt.value()
                    else:
                        all_rat = False
                        break
                if all_rat and len(new_model) > 0:
                    if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, new_model):
                        self._record_model(new_model^)
            self._record_cache(ckey, RCF_SAT)
            return RCF_SAT
        if not quick:
            self.stats.smt_unknowns += 1
            if cache_unknown:
                self._record_cache(ckey, RCF_UNKNOWN)
        return RCF_UNKNOWN

    def check_sat(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        quick: Bool = False,
        tlimit_override_ms: Int = 0,
    ) raises -> UInt8:
        """Decide satisfiability of a conjunction of ground algebraic clauses."""
        self.stats.queries += 1
        self.last_unsat_used_smt = False
        if len(clauses) == 0:
            return RCF_SAT

        # Tier 0: Exact canonical cache + subset UNSAT cache (`RCF.sml` `rcf_fml_ht`).
        var ckey = _query_cache_key(clauses)
        var cached = self.cache.get(ckey)
        if case .Some(v) = cached:
            self.stats.cache_hits += 1
            if v == RCF_UNSAT:
                self.last_unsat_used_smt = self.cache_used_smt.get(ckey).or_else(False)
            return v
        var sub_hit = self._has_subset_unsat(clauses)
        if sub_hit[0]:
            self.stats.cache_hits += 1
            self.last_unsat_used_smt = sub_hit[1]
            self._record_cache(ckey, RCF_UNSAT)
            self.cache_used_smt[ckey] = sub_hit[1]
            return RCF_UNSAT

        # Tier 0.5: Exact rational Model-History ring buffer (most recent first).
        var pi_b7_hist = _pi_bounds_7()
        for m_idx in range(len(self.model_history) - 1, -1, -1):
            ref hm = self.model_history[m_idx]
            if SYM_PI in hm:
                var pv = hm[SYM_PI]
                if pv <= pi_b7_hist[0] or pv >= pi_b7_hist[1]:
                    continue
            if _model_satisfies_clauses(arena, clauses, hm):
                self.stats.model_hits += 1
                self._record_cache(ckey, RCF_SAT)
                return RCF_SAT

        # Tier 0.75: Exact constdef & linear variable elimination (`x = q` / `x = P(other_vars)`).
        var elim = _eliminate_linear_eqs(arena, clauses)
        if elim[2]:
            self.stats.icp_unsats += 1
            return self._finish_unsat(ckey, clauses)
        var work_clauses = elim[0].copy()
        var elim_defs = elim[1].copy()

        # Tier 1: Fast exact-rational linear + sum-of-squares + 2-var ICP box extraction.
        var boxes = Dict[TermId, _Interval]()
        var univar_polys = List[_UnivarConstraint]()
        if _icp_and_sturm_check_unsat(arena, work_clauses, boxes, univar_polys) == 1:
            self.stats.icp_unsats += 1
            return self._finish_unsat(ckey, clauses)

        # Tier 1.25: Exact-rational box-interior witness probing (BEFORE Sturm root isolation!).
        var probe_model = _probe_icp_box_sat(arena, work_clauses, boxes)
        if probe_model:
            var pm = probe_model.take()
            if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, pm):
                self.stats.model_hits += 1
                self._record_model(pm^)
                self._record_cache(ckey, RCF_SAT)
                return RCF_SAT

        # Tier 1.4: Single-polynomial univariate Sturm check against tight ICP boxes.
        if len(univar_polys) > 0:
            var t_st0 = perf_counter_ns()
            var sturm_hit = False
            for ui in range(len(univar_polys)):
                ref uc = univar_polys[ui]
                var ubox = boxes[uc.atom].copy() if uc.atom in boxes else _Interval()
                if _sturm_check_unit_unsat(uc.coeffs, uc.sym, uc.negated, ubox):
                    sturm_hit = True
                    break
            self.stats.cad_ns += Int(perf_counter_ns() - t_st0)
            if sturm_hit:
                self.stats.sturm_unsats += 1
                return self._finish_unsat(ckey, clauses)

        # Collect distinct ground symbols in `work_clauses` for native CAD / relaxation / BAP.
        var syms = Dict[SymId, Bool]()
        for i in range(len(work_clauses)):
            ref cl = work_clauses[i]
            for j in range(len(cl)):
                arena.collect_ground_syms(cl[j].atom, syms)

        # Zero-variable pure constant clauses: evaluate with 3-valued logic (never turn None -> UNSAT!).
        if len(syms) == 0:
            var empty_m = Dict[SymId, Rational]()
            var zv = _eval_zero_var_clauses(arena, work_clauses, empty_m)
            if zv == RCF_SAT:
                if len(elim_defs) == 0 or _back_substitute_model(arena, clauses, elim_defs, empty_m):
                    if len(empty_m) > 0:
                        self._record_model(empty_m^)
                self._record_cache(ckey, RCF_SAT)
                return RCF_SAT
            if zv == RCF_UNSAT:
                self.stats.icp_unsats += 1
                return self._finish_unsat(ckey, clauses)
            return RCF_UNKNOWN

        var sym_list = List[SymId](capacity=len(syms))
        var sym_tids = List[TermId](capacity=len(syms))
        var sym_boxes = Dict[SymId, _Interval]()
        for entry in boxes.items():
            var tid = entry.key
            if arena.is_app(tid) and Int(arena.nodes[Int(tid)].arity) == 0:
                sym_boxes[arena.nodes[Int(tid)].sym] = entry.value.copy()
        for sid in syms:
            sym_list.append(sid)
            sym_tids.append(arena.mk_const(sid))

        var pi_b7 = _pi_bounds_7()
        var pi_lo = pi_b7[0]
        var pi_hi = pi_b7[1]
        # Always intersect built-in `pi` enclosure with any user `pi` bounds (never disable built-in bounds!).
        var inject_pi_fallback = True
        if SYM_PI in syms:
            var bx_pi = sym_boxes[SYM_PI].copy() if SYM_PI in sym_boxes else _Interval()
            bx_pi.tighten_lo(pi_lo, True)
            bx_pi.tighten_hi(pi_hi, True)
            if bx_pi.is_empty():
                self.stats.icp_unsats += 1
                return self._finish_unsat(ckey, clauses)
            sym_boxes[SYM_PI] = bx_pi^

        # Tier 1.5: Complete exact multi-polynomial univariate CAD (1 variable, deg <= 20).
        if len(sym_list) == 1:
            var v15 = self._try_univar_cad(
                arena, clauses, work_clauses, elim_defs,
                sym_list[0], sym_boxes, inject_pi_fallback, pi_lo, pi_hi, ckey,
            )
            if v15 != RCF_UNKNOWN:
                return v15

        # Tier 1.55: Sound `pi`-projection into 1D CAD for `(X, pi)` queries.
        if len(sym_list) == 2 and SYM_PI in syms:
            var x_sym = sym_list[0] if sym_list[1] == SYM_PI else sym_list[1]
            var v155 = self._try_pi_proj_cad(
                arena, clauses, work_clauses, elim_defs,
                x_sym, sym_boxes, pi_lo, pi_hi, ckey,
            )
            if v155 != RCF_UNKNOWN:
                return v155

        # Tier 1.6: Univariate relaxation SAT filter (`univ_relax_fm`).
        if len(sym_list) >= 2 and SYM_PI not in syms:
            var v16 = self._try_univ_relax_sat(
                arena, clauses, work_clauses, elim_defs, sym_list, sym_tids, ckey,
            )
            if v16 != RCF_UNKNOWN:
                return v16

        # Tier 1.75: Nonlinear branch-and-prune ICP (`bap_on_fml`), 1..6 variables.
        if len(sym_list) >= 1 and len(sym_list) <= 6:
            var v175 = self._try_bap_icp(
                arena, clauses, work_clauses, elim_defs,
                sym_list, sym_tids, sym_boxes, inject_pi_fallback, pi_lo, pi_hi, quick, ckey,
            )
            if v175 != RCF_UNKNOWN:
                return v175

        # Open-clause-first RCF (`RCF.sml:606-610`): test purely-open subset before full Z3.
        var eff_tlim = tlimit_override_ms if tlimit_override_ms > 0 else self.tlimit_ms
        if quick:
            if eff_tlim <= 0 or eff_tlim > 100:
                eff_tlim = 100
        elif len(work_clauses) >= 2:
            var open_cls = List[List[Literal]](capacity=len(work_clauses))
            for i in range(len(work_clauses)):
                ref cl = work_clauses[i]
                var all_open = len(cl) > 0
                for j in range(len(cl)):
                    if not cl[j].negated:
                        all_open = False
                        break
                if all_open:
                    open_cls.append(cl.copy())
            if len(open_cls) > 0 and len(open_cls) < len(work_clauses):
                var open_tlim = 150
                if eff_tlim > 0 and eff_tlim // 2 < open_tlim:
                    open_tlim = eff_tlim // 2
                if open_tlim < 20:
                    open_tlim = 20
                var saved_unk = self.stats.smt_unknowns
                var ov = self.check_sat(arena, open_cls, quick=False, tlimit_override_ms=open_tlim)
                self.stats.smt_unknowns = saved_unk
                if ov == RCF_UNSAT:
                    var sub_smt = self.last_unsat_used_smt
                    return self._finish_unsat(ckey, clauses, used_smt=sub_smt)

        # Tier 2/3: In-process `z3_mojo` QF_NRA solver.
        # Do NOT permanently cache `RCF_UNKNOWN` from reduced-budget probes (`tlimit_override_ms > 0`).
        return self._solve_z3_ground(
            arena, clauses, work_clauses, elim_defs,
            syms, sym_list, inject_pi_fallback, quick, eff_tlim, ckey,
            cache_unknown=(not quick and tlimit_override_ms <= 0),
        )

    def minimize_unsat_premises(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
    ) raises -> List[Int]:
        """Extract minimal subset of `clauses` indices sufficient for `RCF_UNSAT` (`--optProof`).

        Uses sound deletion-based minimization directly over the 4-tier `check_sat` cascade
        (ICP / 1D CAD / BAP / `nlsat`) with a strict wall-clock cap, avoiding Z3's `QF_NRA`
        `smt::context` + `nla::grobner` path that can hang indefinitely on high-degree polynomials.
        """
        var n = len(clauses)
        var kept = List[Int](capacity=n)
        for i in range(n):
            if len(clauses[i]) == 0:
                var single: List[Int] = [i]
                return single^
            kept.append(i)
        if n <= 1:
            return kept^

        var t_min0 = perf_counter_ns()
        var saved_unknowns = self.stats.smt_unknowns
        var budget_ns = 150_000_000  # 150ms hard cap across all minimization probes
        var max_probes = 24
        var probes = 0
        var consec_unknown = 0

        # Probe `n - 2` down to `0` first (drops deeper split-level clauses before level-0 bounds,
        # maximizing SplitStack backjumping), then test the newest clause `n - 1` last.
        var order = List[Int](capacity=n)
        for i in range(n - 2, -1, -1):
            order.append(i)
        order.append(n - 1)

        for oi in range(len(order)):
            if len(kept) <= 1 or probes >= max_probes or consec_unknown >= 2:
                break
            if Int(perf_counter_ns() - t_min0) >= budget_ns:
                break
            var drop_idx = order[oi]
            var cand = List[List[Literal]](capacity=len(kept) - 1)
            var found_pos = -1
            for ki in range(len(kept)):
                if kept[ki] == drop_idx:
                    found_pos = ki
                else:
                    cand.append(clauses[kept[ki]].copy())
            if found_pos < 0:
                continue
            probes += 1
            var v = self.check_sat(arena, cand, quick=False, tlimit_override_ms=40)
            if v == RCF_UNSAT:
                _ = kept.pop(found_pos)
                consec_unknown = 0
            elif v == RCF_UNKNOWN:
                consec_unknown += 1
            else:
                consec_unknown = 0

        self.stats.smt_unknowns = saved_unknowns
        self.stats.min_ns += Int(perf_counter_ns() - t_min0)
        return kept^

    def check_sat_with_vars(
        mut self,
        mut arena: TermArena,
        clauses: List[List[Literal]],
        quick: Bool = False,
    ) raises -> UInt8:
        """Check satisfiability of polynomial `clauses` that may contain free `KIND_VAR` variables,
        quantifying all free variables and Skolem constants existentially (`RCF.sml:542-563`).

        If all literals are ground, delegates straight to the 4-tier `check_sat` cascade.
        """
        self.last_unsat_used_smt = False
        var has_var = False
        for i in range(len(clauses)):
            for j in range(len(clauses[i])):
                if not arena.is_ground(clauses[i][j].atom):
                    has_var = True
                    break
            if has_var:
                break
        if not has_var:
            return self.check_sat(arena, clauses, quick=quick)

        var vars = Dict[VarId, Bool]()
        var syms = Dict[SymId, Bool]()
        for i in range(len(clauses)):
            ref cl = clauses[i]
            for j in range(len(cl)):
                ref lit = cl[j]
                if not arena.is_app(lit.atom):
                    return RCF_UNKNOWN
                var psym = arena.nodes[Int(lit.atom)].sym
                if psym != SYM_LE and psym != SYM_EQ:
                    return RCF_UNKNOWN
                if not arena.is_pure_poly_term(lit.atom):
                    return RCF_UNKNOWN
                arena.collect_vars(lit.atom, vars)
                arena.collect_ground_syms(lit.atom, syms)

        self.stats.queries += 1
        self.stats.smt_calls += 1
        var ctx = self._get_z3_ctx()
        var n_total = len(vars) + len(syms)
        var tac = self._get_z3_tactic(n_total <= 1, quick=quick)
        var eff_tlim = self.tlimit_ms if self.tlimit_ms > 0 else 250
        if quick and eff_tlim > 100:
            eff_tlim = 100
        var solver = tac.try_for(eff_tlim).to_solver()
        solver.set_timeout_ms(eff_tlim)
        if self.rlimit > 0:
            solver.set_rlimit(self.rlimit)

        var sym_list = List[SymId](capacity=len(syms))
        for sid in syms:
            sym_list.append(sid)
        var inject_pi = (SYM_PI in syms)
        var const_map = self._mk_z3_const_map(ctx, solver, sym_list, inject_pi, tight_pi=False)
        var var_map = Dict[VarId, Z3Ast]()
        for vid in vars:
            var_map[vid] = ctx.mk_real_const(String("v_", Int(vid)))

        for i in range(len(clauses)):
            ref cl = clauses[i]
            if len(cl) == 0:
                return RCF_UNSAT
            var z3_lits = List[Z3Ast](capacity=len(cl))
            for j in range(len(cl)):
                ref lit = cl[j]
                var psym = arena.nodes[Int(lit.atom)].sym
                var lt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 0), ctx, const_map, var_map)
                var rt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 1), ctx, const_map, var_map)
                if not lt_opt or not rt_opt:
                    self.stats.smt_unknowns += 1
                    return RCF_UNKNOWN
                var atom_t = ctx.mk_le(lt_opt.value(), rt_opt.value()) if psym == SYM_LE else ctx.mk_eq(lt_opt.value(), rt_opt.value())
                z3_lits.append(ctx.mk_not(atom_t) if lit.negated else atom_t)
            solver.assert_formula(z3_lits[0] if len(z3_lits) == 1 else ctx.mk_or(z3_lits))

        var t_smt0 = perf_counter_ns()
        var res = solver.check()
        self.stats.smt_ns += Int(perf_counter_ns() - t_smt0)
        if res.is_unsat():
            self.stats.smt_unsats += 1
            self.last_unsat_used_smt = True
            return RCF_UNSAT
        if res.is_sat():
            self.stats.smt_sats += 1
            return RCF_SAT
        self.stats.smt_unknowns += 1
        return RCF_UNKNOWN

    def algebraic_literal_deletion_ex(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        alg_clauses: List[List[Literal]],
        quick: Bool = True,
        ground_only: Bool = True,
    ) raises -> Tuple[List[Literal], Bool, Optional[Literal]]:
        """MetiTarski Algebraic Literal Deletion (`Resolution.sml:169`, `MetiTarski-jar.pdf` §4.2,
        `SplitStack.sml:999-1001`).

        Deletes the LARGEST algebraic literals first (`decreasingLitSize`):
        for each algebraic literal `L` in `lits` (ground when `ground_only=True`, or pure-poly
        when `ground_only=False`), if `L & ~(other alg lits) & alg_clauses` is UNSAT in RCF, delete `L`.
        Returns `(reduced_lits, any_deleted, first_unknown_lit)` where `first_unknown_lit` records
        the first algebraic literal whose quick RCF test returned `RCF_UNKNOWN` (speculative split candidate).
        """
        var cur = lits.copy()
        # Sort by decreasing atom size so the largest algebraic literals are tested/deleted first!
        for i in range(1, len(cur)):
            var key = cur[i].copy()
            var key_sz = Int(arena.nodes[Int(key.atom)].size)
            var j = i - 1
            while j >= 0 and Int(arena.nodes[Int(cur[j].atom)].size) < key_sz:
                cur[j + 1] = cur[j].copy()
                j -= 1
            cur[j + 1] = key^

        var deleted_any = False
        var first_unknown: Optional[Literal] = None
        var idx = 0
        while idx < len(cur):
            if not cur[idx].is_algebraic(arena, ground_only):
                idx += 1
                continue
            var query = List[List[Literal]](capacity=len(alg_clauses) + len(cur))
            for k in range(len(alg_clauses)):
                query.append(alg_clauses[k].copy())
            var target_unit: List[Literal] = [cur[idx]]
            query.append(target_unit^)
            for j in range(len(cur)):
                if j != idx and cur[j].is_algebraic(arena, ground_only):
                    var neg_unit: List[Literal] = [cur[j].negate()]
                    query.append(neg_unit^)
            var verdict = (
                self.check_sat(arena, query, quick=quick)
                if ground_only
                else self.check_sat_with_vars(arena, query, quick=quick)
            )
            if verdict == RCF_UNSAT:
                _ = cur.pop(idx)
                deleted_any = True
            else:
                if verdict == RCF_UNKNOWN and not first_unknown:
                    first_unknown = cur[idx]
                idx += 1
        return (cur^, deleted_any, first_unknown)

    def algebraic_literal_deletion(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        alg_clauses: List[List[Literal]],
        quick: Bool = True,
        ground_only: Bool = True,
    ) raises -> Tuple[List[Literal], Bool]:
        """MetiTarski Algebraic Literal Deletion (`Resolution.sml:169`). Returns `(reduced_lits, any_deleted)`."""
        var res = self.algebraic_literal_deletion_ex(
            arena, lits, alg_clauses, quick=quick, ground_only=ground_only
        )
        return (res[0].copy(), res[1])

    def algebraic_subsumption(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        alg_clauses: List[List[Literal]],
        quick: Bool = True,
        ground_only: Bool = True,
    ) raises -> Bool:
        """MetiTarski Algebraic Subsumption (`MetiTarski-jar.pdf` §4.3, `Resolution.sml:206`).

        Returns True iff the disjunction of algebraic literals in `lits` (ground when
        `ground_only=True`, or pure-poly when `ground_only=False`) already follows from
        `alg_clauses` (making the clause redundant).
        """
        var query = List[List[Literal]](capacity=len(alg_clauses) + len(lits))
        var alg_count = 0
        for i in range(len(lits)):
            if lits[i].is_algebraic(arena, ground_only):
                var neg_unit: List[Literal] = [lits[i].negate()]
                query.append(neg_unit^)
                alg_count += 1
        if alg_count == 0:
            return False
        for k in range(len(alg_clauses)):
            query.append(alg_clauses[k].copy())
        var verdict = (
            self.check_sat(arena, query, quick=quick)
            if ground_only
            else self.check_sat_with_vars(arena, query, quick=quick)
        )
        return verdict == RCF_UNSAT

    def _translate_term_with_vars(
        self,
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

    def check_univ_clause_false(
        mut self,
        mut arena: TermArena,
        lits: List[Literal],
        alg_clauses: List[List[Literal]],
    ) raises -> Bool:
        """Check whether a non-ground pure-polynomial clause `forall X. C(X, s)` contradicts `alg_clauses`.

        Used for existential conjectures (`? [X] : F` and `! [Y] : ? [X] : F`):
          - If `C(X)` has NO Skolem constants (only variables + rationals/pi), test `~C(X)` in `qfnra-nlsat`
            (treating `X` as existential consts): SAT means `forall X. C(X)` is FALSE -> refutation!
          - If `C(X, s)` also contains Skolem constants `s`, assert `alg_clauses` AND
            `(forall ((X Real) ...) C(X, s))` in Z3 `NRA`: UNSAT -> refutation!
        """
        self.last_unsat_used_smt = False
        if len(lits) == 0:
            return True

        var vars = Dict[VarId, Bool]()
        var syms = Dict[SymId, Bool]()
        var has_skolem = False
        for i in range(len(lits)):
            ref lit = lits[i]
            if not arena.is_app(lit.atom):
                return False
            var psym = arena.nodes[Int(lit.atom)].sym
            if psym != SYM_LE and psym != SYM_EQ:
                return False
            if not arena.is_pure_poly_term(lit.atom):
                return False
            var stack: List[TermId] = [arena.arg(lit.atom, 0), arena.arg(lit.atom, 1)]
            var seen = Dict[TermId, Bool]()
            while len(stack) > 0:
                var cur = stack.pop()
                if cur in seen:
                    continue
                seen[cur] = True
                ref node = arena.nodes[Int(cur)]
                if node.kind == KIND_RAT:
                    continue
                if node.kind == KIND_VAR:
                    vars[node.data] = True
                    continue
                var ar = Int(node.arity)
                if ar == 0:
                    syms[node.sym] = True
                    if node.sym != SYM_PI:
                        has_skolem = True
                    continue
                var s = node.sym
                if s != SYM_ADD and s != SYM_SUB and s != SYM_MUL and s != SYM_NEG and s != SYM_POW:
                    return False
                var st = Int(node.data)
                for k in range(ar):
                    stack.append(arena.arg_pool[st + k])

        if len(vars) == 0:
            return False

        self.stats.smt_calls += 1
        var ctx = self._get_z3_ctx()

        if not has_skolem and SYM_PI not in syms:
            # Pure-variable clause `forall X. (L1 | ... | Lk)` without `pi` is FALSE iff
            # `~L1 & ... & ~Lk` is SAT! (When `SYM_PI in syms`, `pi` is fixed, NOT existential,
            # so we must route to the universal-UNSAT path below!)
            var tac = self._get_z3_tactic(len(vars) == 1)
            var u_tlim = self.tlimit_ms if self.tlimit_ms > 0 else 250
            var solver = tac.try_for(u_tlim).to_solver()
            solver.set_timeout_ms(u_tlim)
            if self.rlimit > 0:
                solver.set_rlimit(self.rlimit)
            var const_map = Dict[SymId, Z3Ast]()
            var var_map = Dict[VarId, Z3Ast]()
            for vid in vars:
                var_map[vid] = ctx.mk_real_const(String("v_", Int(vid)))
            for i in range(len(lits)):
                ref lit = lits[i]
                var psym = arena.nodes[Int(lit.atom)].sym
                var lt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 0), ctx, const_map, var_map)
                var rt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 1), ctx, const_map, var_map)
                if not lt_opt or not rt_opt:
                    self.stats.smt_unknowns += 1
                    return False
                var atom_t = ctx.mk_le(lt_opt.value(), rt_opt.value()) if psym == SYM_LE else ctx.mk_eq(lt_opt.value(), rt_opt.value())
                # Assert negation of `lit`: if `lit.negated` then `atom_t`, else `NOT atom_t`.
                var neg_t = atom_t if lit.negated else ctx.mk_not(atom_t)
                solver.assert_formula(neg_t)
            var t_smt0 = perf_counter_ns()
            var res = solver.check()
            self.stats.smt_ns += Int(perf_counter_ns() - t_smt0)
            if res.is_sat():
                self.stats.smt_sats += 1
                self.last_unsat_used_smt = True
                return True
            if res.is_unsat():
                self.stats.smt_unsats += 1
                return False
            self.stats.smt_unknowns += 1
            return False

        # Mixed Skolem / `pi` + variable clause: assert `alg_clauses`, `c_pi in (pi_lo, pi_hi)`,
        # AND `(forall ((X Real) ...) C(X, s, c_pi))` in Z3 `NRA`.
        for i in range(len(alg_clauses)):
            ref cl = alg_clauses[i]
            for j in range(len(cl)):
                arena.collect_ground_syms(cl[j].atom, syms)

        var solver = Z3Solver(ctx)
        var q_tlim = self.tlimit_ms if (self.tlimit_ms > 0 and self.tlimit_ms < 500) else 500
        solver.set_timeout_ms(q_tlim)
        if self.rlimit > 0:
            solver.set_rlimit(self.rlimit)
        solver.set_seed(0)

        var sym_list = List[SymId](capacity=len(syms))
        for sid in syms:
            sym_list.append(sid)
        var inject_pi_u = (SYM_PI in syms)
        var const_map = self._mk_z3_const_map(ctx, solver, sym_list, inject_pi_u, tight_pi=True)

        var var_map = Dict[VarId, Z3Ast]()
        var bvars = List[Z3Ast]()
        for vid in vars:
            var bv = ctx.mk_real_const(String("q_", Int(vid)))
            var_map[vid] = bv
            bvars.append(bv)

        # Assert ground algebraic clauses.
        var assert_rc = self._assert_ground_clauses_z3(arena, ctx, solver, alg_clauses, const_map)
        if assert_rc == 1:
            return True
        if assert_rc == 2:
            return False

        # Build `(forall ((q_0 Real) ...) (or L1 ... Lk))`.
        var body_lits = List[Z3Ast](capacity=len(lits))
        for i in range(len(lits)):
            ref lit = lits[i]
            var psym = arena.nodes[Int(lit.atom)].sym
            var lt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 0), ctx, const_map, var_map)
            var rt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 1), ctx, const_map, var_map)
            if not lt_opt or not rt_opt:
                self.stats.smt_unknowns += 1
                return False
            var atom_t = ctx.mk_le(lt_opt.value(), rt_opt.value()) if psym == SYM_LE else ctx.mk_eq(lt_opt.value(), rt_opt.value())
            body_lits.append(ctx.mk_not(atom_t) if lit.negated else atom_t)
        var body = body_lits[0] if len(body_lits) == 1 else ctx.mk_or(body_lits)
        solver.assert_formula(ctx.mk_forall(bvars, body))

        var t_smt0 = perf_counter_ns()
        var res = solver.check()
        self.stats.smt_ns += Int(perf_counter_ns() - t_smt0)
        if res.is_unsat():
            self.stats.smt_unsats += 1
            self.last_unsat_used_smt = True
            return True
        if res.is_sat():
            self.stats.smt_sats += 1
            return False
        self.stats.smt_unknowns += 1
        return False

    def is_univ_poly_clause(self, arena: TermArena, lits: List[Literal]) -> Bool:
        """True iff `lits` is a non-ground pure-polynomial clause (contains >= 1 variable, no special fns/div)."""
        if len(lits) == 0:
            return False
        var has_var = False
        for i in range(len(lits)):
            ref lit = lits[i]
            if not arena.is_app(lit.atom):
                return False
            var psym = arena.nodes[Int(lit.atom)].sym
            if psym != SYM_LE and psym != SYM_EQ:
                return False
            if not arena.is_pure_poly_term(lit.atom):
                return False
            var stack: List[TermId] = [arena.arg(lit.atom, 0), arena.arg(lit.atom, 1)]
            var seen = Dict[TermId, Bool]()
            while len(stack) > 0:
                var cur = stack.pop()
                if cur in seen:
                    continue
                seen[cur] = True
                ref node = arena.nodes[Int(cur)]
                if node.kind == KIND_RAT:
                    continue
                if node.kind == KIND_VAR:
                    has_var = True
                    continue
                var ar = Int(node.arity)
                if ar == 0:
                    continue
                var s = node.sym
                if s != SYM_ADD and s != SYM_SUB and s != SYM_MUL and s != SYM_NEG and s != SYM_POW:
                    return False
                var st = Int(node.data)
                for k in range(ar):
                    stack.append(arena.arg_pool[st + k])
        return has_var

    def check_univ_clauses_false(
        mut self,
        mut arena: TermArena,
        univ_clauses: List[List[Literal]],
        alg_clauses: List[List[Literal]],
    ) raises -> Bool:
        """Multi-clause quantified `NRA` refutation for `X1-*` / `X2-*` existential conjectures:
        asserts all `alg_clauses` AND `forall X_i. C_i(X_i, s)` for every `C_i` in `univ_clauses`.
        """
        self.last_unsat_used_smt = False
        if len(univ_clauses) == 0:
            return False
        if len(univ_clauses) == 1:
            return self.check_univ_clause_false(arena, univ_clauses[0], alg_clauses)

        var syms = Dict[SymId, Bool]()
        for i in range(len(alg_clauses)):
            ref cl = alg_clauses[i]
            for j in range(len(cl)):
                arena.collect_ground_syms(cl[j].atom, syms)
        for ci in range(len(univ_clauses)):
            ref ucl = univ_clauses[ci]
            for j in range(len(ucl)):
                arena.collect_ground_syms(ucl[j].atom, syms)

        self.stats.smt_calls += 1
        var ctx = self._get_z3_ctx()
        var solver = Z3Solver(ctx)
        var q_tlim = self.tlimit_ms if (self.tlimit_ms > 0 and self.tlimit_ms < 500) else 500
        solver.set_timeout_ms(q_tlim)
        if self.rlimit > 0:
            solver.set_rlimit(self.rlimit)
        solver.set_seed(0)

        var sym_list = List[SymId](capacity=len(syms))
        for sid in syms:
            sym_list.append(sid)
        var inject_pi_u = (SYM_PI in syms)
        var const_map = self._mk_z3_const_map(ctx, solver, sym_list, inject_pi_u, tight_pi=True)

        var assert_rc = self._assert_ground_clauses_z3(arena, ctx, solver, alg_clauses, const_map)
        if assert_rc == 1:
            return True
        if assert_rc == 2:
            return False

        for ci in range(len(univ_clauses)):
            ref ucl = univ_clauses[ci]
            if len(ucl) == 0:
                return True
            var vars = Dict[VarId, Bool]()
            for j in range(len(ucl)):
                if not arena.is_app(ucl[j].atom) or Int(arena.nodes[Int(ucl[j].atom)].arity) != 2:
                    return False
                var psym_chk = arena.nodes[Int(ucl[j].atom)].sym
                if psym_chk != SYM_LE and psym_chk != SYM_EQ:
                    return False
                arena.collect_vars(ucl[j].atom, vars)
            var var_map = Dict[VarId, Z3Ast]()
            var bvars = List[Z3Ast]()
            for vid in vars:
                var bv = ctx.mk_real_const(String("q_", ci, "_", Int(vid)))
                var_map[vid] = bv
                bvars.append(bv)
            var body_lits = List[Z3Ast](capacity=len(ucl))
            for j in range(len(ucl)):
                ref lit = ucl[j]
                var psym = arena.nodes[Int(lit.atom)].sym
                var lt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 0), ctx, const_map, var_map)
                var rt_opt = self._translate_term_with_vars(arena, arena.arg(lit.atom, 1), ctx, const_map, var_map)
                if not lt_opt or not rt_opt:
                    self.stats.smt_unknowns += 1
                    return False
                var atom_t = ctx.mk_le(lt_opt.value(), rt_opt.value()) if psym == SYM_LE else ctx.mk_eq(lt_opt.value(), rt_opt.value())
                body_lits.append(ctx.mk_not(atom_t) if lit.negated else atom_t)
            var body = body_lits[0] if len(body_lits) == 1 else ctx.mk_or(body_lits)
            if len(bvars) > 0:
                solver.assert_formula(ctx.mk_forall(bvars, body))
            else:
                solver.assert_formula(body)

        var t_smt0 = perf_counter_ns()
        var res = solver.check()
        self.stats.smt_ns += Int(perf_counter_ns() - t_smt0)
        if res.is_unsat():
            self.stats.smt_unsats += 1
            self.last_unsat_used_smt = True
            return True
        if res.is_sat():
            self.stats.smt_sats += 1
            return False
        self.stats.smt_unknowns += 1
        return False
