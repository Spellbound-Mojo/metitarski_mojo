"""Shared iterative formula AST (`FNode`), NNF+CNF lowering (`formula_to_cnf`),
exact rational string parsing (`parse_exact_rational`), and exact `Rational -> Float64` conversion.

Used by `api.mojo`, `tptp.mojo`, `smt2.mojo`, `refute.mojo`, and `univar_cad.mojo`
so formula lowering and numeric parsing live in one place.
"""

from std.collections import Dict
from std.math import isnan, isinf
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId, VarId, Subst,
    SYM_LGEN, SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX,
)
from .clause import Literal
from .axioms import AxiomDef


struct ParsedProblem(Copyable, Movable):
    """Complete parsed MetiTarski TPTP/SMT-LIB2 problem including included `.ax` axioms and warnings."""

    var name: String
    var goal_clauses: List[List[Literal]]
    var axioms: List[AxiomDef]
    var has_explicit_axioms: Bool
    var warnings: List[String]
    var subgoal_clauses: List[List[List[Literal]]]
    """Independent subgoal CNF clause lists produced by `split_goal_formula` (`Tptp.sml:1601`).
    Empty when the conjecture did not split into multiple independent subgoals.
    """

    def __init__(
        out self,
        name: String,
        var goal_clauses: List[List[Literal]],
        var axioms: List[AxiomDef],
        has_explicit_axioms: Bool,
        var warnings: List[String] = List[String](),
        var subgoal_clauses: List[List[List[Literal]]] = List[List[List[Literal]]](),
    ):
        self.name = name
        self.goal_clauses = goal_clauses^
        self.axioms = axioms^
        self.has_explicit_axioms = has_explicit_axioms
        self.warnings = warnings^
        self.subgoal_clauses = subgoal_clauses^

    def __init__(out self, *, copy: Self):
        self.name = copy.name
        self.goal_clauses = copy.goal_clauses.copy()
        self.axioms = copy.axioms.copy()
        self.has_explicit_axioms = copy.has_explicit_axioms
        self.warnings = copy.warnings.copy()
        self.subgoal_clauses = copy.subgoal_clauses.copy()


def lookup_builtin_fn_sym(name: String) -> Optional[SymId]:
    """Map a built-in special-function or predicate name to its canonical `SymId`, or `None`."""
    if name == "exp":
        return SYM_EXP
    if name == "ln":
        return SYM_LN
    if name == "log":
        return SYM_LOG
    if name == "sin":
        return SYM_SIN
    if name == "cos":
        return SYM_COS
    if name == "tan":
        return SYM_TAN
    if name == "arcsin":
        return SYM_ARCSIN
    if name == "arccos":
        return SYM_ARCCOS
    if name == "arctan":
        return SYM_ARCTAN
    if name == "sinh":
        return SYM_SINH
    if name == "cosh":
        return SYM_COSH
    if name == "tanh":
        return SYM_TANH
    if name == "sqrt":
        return SYM_SQRT
    if name == "cbrt":
        return SYM_CBRT
    if name == "nthrt":
        return SYM_NTHRT
    if name == "abs":
        return SYM_ABS
    if name == "min":
        return SYM_MIN
    if name == "max":
        return SYM_MAX
    if name == "lgen":
        return SYM_LGEN
    return None


def builtin_fn_arity(sym: SymId) -> Int:
    """Return the exact expected arity for any `SymId` returned by `lookup_builtin_fn_sym`."""
    if sym == SYM_MIN or sym == SYM_MAX or sym == SYM_NTHRT:
        return 2
    if sym == SYM_LGEN:
        return 3
    return 1


comptime FM_LIT: UInt8 = 0
comptime FM_NOT: UInt8 = 1
comptime FM_AND: UInt8 = 2
comptime FM_OR: UInt8 = 3
comptime FM_IMP: UInt8 = 4
comptime FM_IFF: UInt8 = 5
comptime FM_TRUE: UInt8 = 6
comptime FM_FALSE: UInt8 = 7
comptime FM_FORALL: UInt8 = 8
comptime FM_EXISTS: UInt8 = 9


struct FNode(Copyable, Movable):
    """Node in an iterative first-order formula arena (supports quantifiers)."""

    var kind: UInt8
    var left: Int
    var right: Int
    var lit: Literal
    var qvar_id: VarId
    var qvar_name: String

    def __init__(
        out self,
        kind: UInt8,
        left: Int,
        right: Int,
        lit: Literal,
        qvar_id: VarId = 0,
        qvar_name: String = "",
    ):
        self.kind = kind
        self.left = left
        self.right = right
        self.lit = lit
        self.qvar_id = qvar_id
        self.qvar_name = qvar_name

    def __init__(out self, *, copy: Self):
        self.kind = copy.kind
        self.left = copy.left
        self.right = copy.right
        self.lit = copy.lit
        self.qvar_id = copy.qvar_id
        self.qvar_name = copy.qvar_name


def parse_exact_rational(text: String) raises -> Rational:
    """Parse an exact integer, decimal, scientific, or fraction string into `apn_mojo.Rational`.

    Supports `"42"`, `"-7"`, `"3.15"`, `".1"`, `"-0.25"`, `"1e-5"`, `"2.5e+2"`, and `"22/7"`.
    """
    var s = String(text.strip())
    if s.byte_length() == 0:
        raise Error("metitarski: empty numeric literal string")

    var slash = s.find("/")
    if slash >= 0:
        var num_s = String(s[byte=:slash].strip())
        var den_s = String(s[byte=slash + 1:].strip())
        if num_s.byte_length() == 0 or den_s.byte_length() == 0:
            raise Error(String("metitarski: invalid fraction literal '", text, "'"))
        var num = Integer(num_s)
        var den = Integer(den_s)
        if den == Integer(0):
            raise Error(String("metitarski: zero denominator in fraction literal '", text, "'"))
        return Rational(num, den)

    var b = s.as_bytes()
    var n = len(b)
    var i = 0
    var neg = False
    if b[i] == UInt8(ord("-")):
        neg = True
        i += 1
    elif b[i] == UInt8(ord("+")):
        i += 1
    if i >= n:
        raise Error(String("metitarski: invalid numeric literal '", text, "'"))

    var digits = String()
    var frac_digits = 0
    var seen_dot = False
    while i < n and b[i] != UInt8(ord("e")) and b[i] != UInt8(ord("E")):
        var c = b[i]
        if c == UInt8(ord(".")):
            if seen_dot:
                raise Error(String("metitarski: multiple decimal points in '", text, "'"))
            seen_dot = True
        elif c >= UInt8(ord("0")) and c <= UInt8(ord("9")):
            digits += chr(Int(c))
            if seen_dot:
                frac_digits += 1
        else:
            raise Error(String("metitarski: unexpected character in numeric literal '", text, "'"))
        i += 1

    if digits.byte_length() == 0:
        raise Error(String("metitarski: no digits in numeric literal '", text, "'"))

    var exp10 = -frac_digits
    if i < n and (b[i] == UInt8(ord("e")) or b[i] == UInt8(ord("E"))):
        i += 1
        var esign = 1
        if i < n and b[i] == UInt8(ord("-")):
            esign = -1
            i += 1
        elif i < n and b[i] == UInt8(ord("+")):
            i += 1
        if i >= n:
            raise Error(String("metitarski: missing exponent digits in '", text, "'"))
        var ev = 0
        while i < n:
            var c = b[i]
            if c < UInt8(ord("0")) or c > UInt8(ord("9")):
                raise Error(String("metitarski: invalid exponent in '", text, "'"))
            if ev > 10_000:
                raise Error(String("metitarski: exponent out of range in '", text, "'"))
            ev = ev * 10 + Int(c - UInt8(ord("0")))
            i += 1
        exp10 += esign * ev

    if exp10 > 10_000 or exp10 < -10_000:
        raise Error(String("metitarski: exponent out of range in '", text, "'"))

    var mantissa = Integer(digits)
    if neg:
        mantissa = -mantissa
    var abs_e = exp10 if exp10 >= 0 else -exp10
    var p = Integer(1)
    var base = Integer(10)
    var e = abs_e
    while e > 0:
        if (e & 1) != 0:
            p = p * base
        e >>= 1
        if e > 0:
            base = base * base
    if exp10 >= 0:
        return Rational(mantissa * p, Integer(1))
    return Rational(mantissa, p)


def int_to_f64(a: Integer) -> Optional[Float64]:
    """Convert an arbitrary-precision `Integer` to finite `Float64`, or `None` on overflow."""
    try:
        return Float64(Int(a))
    except:
        try:
            var v = Float64(String(a))
            if isnan(v) or isinf(v):
                return None
            return v
        except:
            return None


def rational_to_f64(r: Rational) -> Optional[Float64]:
    """Convert an exact `Rational` to finite `Float64`, or `None` if infinite/NaN."""
    var nf = int_to_f64(r.numerator())
    var df = int_to_f64(r.denominator())
    if not nf or not df or df.value() == 0.0:
        return None
    var v = nf.value() / df.value()
    if isnan(v) or isinf(v):
        return None
    return v


def _distribute_or(
    a: List[List[Literal]],
    b: List[List[Literal]],
    mut out: List[List[Literal]],
    max_clauses: Int = 512,
    max_clause_lits: Int = 4096,
) raises:
    if len(a) > 0 and len(b) > 0 and (len(a) > max_clauses or len(b) > max_clauses or len(out) + len(a) * len(b) > max_clauses):
        raise Error("metitarski: formula CNF expansion exceeded clause limit")
    for i in range(len(a)):
        for j in range(len(b)):
            var cl = List[Literal](capacity=len(a[i]) + len(b[j]))
            var seen_lit = Dict[UInt64, Bool]()
            var taut = False
            for k in range(len(a[i])):
                var lit = a[i][k]
                var lk = (UInt64(lit.atom) << 1) | UInt64(1 if lit.negated else 0)
                var nk = lk ^ UInt64(1)
                if nk in seen_lit:
                    taut = True
                    break
                if lk not in seen_lit:
                    seen_lit[lk] = True
                    cl.append(lit)
            if taut:
                continue
            for k in range(len(b[j])):
                var lit = b[j][k]
                var lk = (UInt64(lit.atom) << 1) | UInt64(1 if lit.negated else 0)
                var nk = lk ^ UInt64(1)
                if nk in seen_lit:
                    taut = True
                    break
                if lk not in seen_lit:
                    seen_lit[lk] = True
                    cl.append(lit)
            if taut:
                continue
            if len(cl) > max_clause_lits:
                raise Error("metitarski: formula CNF clause exceeded literal width limit")
            out.append(cl^)


struct _NnfFrame(Copyable, Movable):
    var nid: Int
    var neg: Bool
    var mode: UInt8  # 0=expand, 1=and, 2=or, 3=iff_pos, 4=iff_neg, 5=memo_store
    var env_epoch: Int
    var env_univ: List[TermId]
    var subst: Subst

    def __init__(
        out self,
        nid: Int,
        neg: Bool,
        mode: UInt8,
        var env_univ: List[TermId],
        var subst: Subst,
        env_epoch: Int = 0,
    ):
        self.nid = nid
        self.neg = neg
        self.mode = mode
        self.env_epoch = env_epoch
        self.env_univ = env_univ^
        self.subst = subst^

    def __init__(out self, *, copy: Self):
        self.nid = copy.nid
        self.neg = copy.neg
        self.mode = copy.mode
        self.env_epoch = copy.env_epoch
        self.env_univ = copy.env_univ.copy()
        self.subst = copy.subst.copy()


def _collect_clauses_vars(
    mut arena: TermArena,
    clauses: List[List[Literal]],
) -> List[TermId]:
    """Collect sorted distinct free variable `TermId`s appearing in `clauses`."""
    var vmap = Dict[VarId, Bool]()
    for i in range(len(clauses)):
        for j in range(len(clauses[i])):
            arena.collect_vars(clauses[i][j].atom, vmap)
    var vids = List[VarId](capacity=len(vmap))
    for v in vmap.keys():
        vids.append(v)
    # Insertion sort for deterministic predicate argument order.
    for i in range(1, len(vids)):
        var key = vids[i]
        var j = i - 1
        while j >= 0 and vids[j] > key:
            vids[j + 1] = vids[j]
            j -= 1
        vids[j + 1] = key
    var out = List[TermId](capacity=len(vids))
    for i in range(len(vids)):
        out.append(arena.mk_var(vids[i]))
    return out^


def _collect_fnode_free_vars(
    arena: TermArena,
    nodes: List[FNode],
    root: Int,
) -> Dict[VarId, Bool]:
    """Iteratively collect all free `VarId`s occurring in formula DAG `root` in O(|V| + |E|)."""
    var memo = Dict[Int, List[VarId]]()
    var work: List[Tuple[Int, Bool]] = [(root, False)]
    while len(work) > 0:
        var top = work.pop()
        var nid = top[0]
        var post = top[1]
        if nid < 0 or nid >= len(nodes) or nid in memo:
            continue
        ref nd = nodes[nid]
        if nd.kind == FM_LIT:
            var lvars = Dict[VarId, Bool]()
            arena.collect_vars(nd.lit.atom, lvars)
            var vl = List[VarId](capacity=len(lvars))
            for v in lvars:
                vl.append(v)
            memo[nid] = vl^
        elif nd.kind == FM_TRUE or nd.kind == FM_FALSE:
            memo[nid] = List[VarId]()
        elif nd.kind == FM_NOT:
            if not post:
                work.append((nid, True))
                if nd.left >= 0 and nd.left not in memo:
                    work.append((nd.left, False))
            else:
                memo[nid] = memo.get(nd.left).or_else(List[VarId]()).copy()
        elif nd.kind == FM_FORALL or nd.kind == FM_EXISTS:
            if not post:
                work.append((nid, True))
                if nd.left >= 0 and nd.left not in memo:
                    work.append((nd.left, False))
            else:
                var child = memo.get(nd.left).or_else(List[VarId]())
                var filtered = List[VarId](capacity=len(child))
                for i in range(len(child)):
                    if child[i] != nd.qvar_id:
                        filtered.append(child[i])
                memo[nid] = filtered^
        elif nd.kind == FM_AND or nd.kind == FM_OR or nd.kind == FM_IMP or nd.kind == FM_IFF:
            if not post:
                work.append((nid, True))
                if nd.right >= 0 and nd.right not in memo:
                    work.append((nd.right, False))
                if nd.left >= 0 and nd.left not in memo:
                    work.append((nd.left, False))
            else:
                var lv = memo.get(nd.left).or_else(List[VarId]())
                var rv = memo.get(nd.right).or_else(List[VarId]())
                var seen_v = Dict[VarId, Bool]()
                var merged = List[VarId](capacity=len(lv) + len(rv))
                for i in range(len(lv)):
                    if lv[i] not in seen_v:
                        seen_v[lv[i]] = True
                        merged.append(lv[i])
                for i in range(len(rv)):
                    if rv[i] not in seen_v:
                        seen_v[rv[i]] = True
                        merged.append(rv[i])
                memo[nid] = merged^
        else:
            memo[nid] = List[VarId]()
    var out = Dict[VarId, Bool]()
    var rv_root = memo.get(root).or_else(List[VarId]())
    for i in range(len(rv_root)):
        out[rv_root[i]] = True
    return out^


struct _SplitGoalFrame(Copyable, Movable):
    var nid: Int
    var pol: Bool
    var asms: List[Int]
    var wrappers: List[Tuple[VarId, String, List[Int]]]

    def __init__(
        out self,
        nid: Int,
        pol: Bool,
        var asms: List[Int],
        var wrappers: List[Tuple[VarId, String, List[Int]]],
    ):
        self.nid = nid
        self.pol = pol
        self.asms = asms^
        self.wrappers = wrappers^

    def __init__(out self, *, copy: Self):
        self.nid = copy.nid
        self.pol = copy.pol
        self.asms = copy.asms.copy()
        self.wrappers = List[Tuple[VarId, String, List[Int]]](capacity=len(copy.wrappers))
        for i in range(len(copy.wrappers)):
            self.wrappers.append((copy.wrappers[i][0], copy.wrappers[i][1], copy.wrappers[i][2].copy()))


def _wrap_asms(mut nodes: List[FNode], asms: List[Int], goal: Int) -> Int:
    """Wrap `goal` in `(A1 & ... & Ak) => goal` (`Formula.sml:580-581` `add_asms`)."""
    if len(asms) == 0:
        return goal
    var dummy = Literal(False, 0)
    var conj = asms[0]
    for i in range(1, len(asms)):
        nodes.append(FNode(FM_AND, conj, asms[i], dummy))
        conj = len(nodes) - 1
    nodes.append(FNode(FM_IMP, conj, goal, dummy))
    return len(nodes) - 1


def split_goal_formula(mut nodes: List[FNode], root: Int) -> List[Int]:
    """Strictly iterative port of MetiTarski 2.4 `Formula.sml:585-609` (`splitGoal`):
    decompose a top-level conjecture into independent subgoal formula roots
    (e.g., `! [X] : (A & B)` -> `[! [X] : A, ! [X] : (A => B)]`, `A <=> B` -> `[A => B, B => A]`).
    """
    var dummy = Literal(False, 0)
    var out = List[Int]()
    var work = List[_SplitGoalFrame]()
    work.append(_SplitGoalFrame(root, True, List[Int](), List[Tuple[VarId, String, List[Int]]]()))

    while len(work) > 0:
        var fr = work.pop()
        var nd = nodes[fr.nid].copy()
        if fr.pol:
            if nd.kind == FM_TRUE:
                continue
            elif nd.kind == FM_NOT:
                work.append(_SplitGoalFrame(nd.left, False, fr.asms.copy(), fr.wrappers.copy()))
                continue
            elif nd.kind == FM_AND:
                var asms2 = fr.asms.copy()
                asms2.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, True, asms2^, fr.wrappers.copy()))
                work.append(_SplitGoalFrame(nd.left, True, fr.asms.copy(), fr.wrappers.copy()))
                continue
            elif nd.kind == FM_OR:
                nodes.append(FNode(FM_NOT, nd.left, -1, dummy))
                var nl = len(nodes) - 1
                var asms2 = fr.asms.copy()
                asms2.append(nl)
                work.append(_SplitGoalFrame(nd.right, True, asms2^, fr.wrappers.copy()))
                continue
            elif nd.kind == FM_IMP:
                var asms2 = fr.asms.copy()
                asms2.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, True, asms2^, fr.wrappers.copy()))
                continue
            elif nd.kind == FM_IFF:
                var asms_r = fr.asms.copy()
                asms_r.append(nd.right)
                work.append(_SplitGoalFrame(nd.left, True, asms_r^, fr.wrappers.copy()))
                var asms_l = fr.asms.copy()
                asms_l.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, True, asms_l^, fr.wrappers.copy()))
                continue
            elif nd.kind == FM_FORALL:
                var wr = List[Tuple[VarId, String, List[Int]]](capacity=len(fr.wrappers) + 1)
                for i in range(len(fr.wrappers)):
                    wr.append((fr.wrappers[i][0], fr.wrappers[i][1], fr.wrappers[i][2].copy()))
                wr.append((nd.qvar_id, nd.qvar_name, fr.asms.copy()))
                work.append(_SplitGoalFrame(nd.left, True, List[Int](), wr^))
                continue
        else:
            if nd.kind == FM_FALSE:
                continue
            elif nd.kind == FM_NOT:
                work.append(_SplitGoalFrame(nd.left, True, fr.asms.copy(), fr.wrappers.copy()))
                continue
            elif nd.kind == FM_AND:
                var asms2 = fr.asms.copy()
                asms2.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, False, asms2^, fr.wrappers.copy()))
                continue
            elif nd.kind == FM_OR:
                nodes.append(FNode(FM_NOT, nd.left, -1, dummy))
                var nl = len(nodes) - 1
                var asms2 = fr.asms.copy()
                asms2.append(nl)
                work.append(_SplitGoalFrame(nd.right, False, asms2^, fr.wrappers.copy()))
                work.append(_SplitGoalFrame(nd.left, False, fr.asms.copy(), fr.wrappers.copy()))
                continue
            elif nd.kind == FM_IMP:
                var asms2 = fr.asms.copy()
                asms2.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, False, asms2^, fr.wrappers.copy()))
                work.append(_SplitGoalFrame(nd.left, True, fr.asms.copy(), fr.wrappers.copy()))
                continue
            elif nd.kind == FM_IFF:
                # `~(A <=> B)` is equivalent to `(A => ~B) & (~A => B)`.
                var asms_l = fr.asms.copy()
                asms_l.append(nd.left)
                work.append(_SplitGoalFrame(nd.right, False, asms_l^, fr.wrappers.copy()))
                nodes.append(FNode(FM_NOT, nd.left, -1, dummy))
                var nl = len(nodes) - 1
                var asms_nl = fr.asms.copy()
                asms_nl.append(nl)
                work.append(_SplitGoalFrame(nd.right, True, asms_nl^, fr.wrappers.copy()))
                continue
            elif nd.kind == FM_EXISTS:
                var wr = List[Tuple[VarId, String, List[Int]]](capacity=len(fr.wrappers) + 1)
                for i in range(len(fr.wrappers)):
                    wr.append((fr.wrappers[i][0], fr.wrappers[i][1], fr.wrappers[i][2].copy()))
                wr.append((nd.qvar_id, nd.qvar_name, fr.asms.copy()))
                work.append(_SplitGoalFrame(nd.left, False, List[Int](), wr^))
                continue

        # Unsplittable leaf: wrap with local assumptions and enclosing universal binders.
        var leaf = fr.nid
        if not fr.pol:
            nodes.append(FNode(FM_NOT, leaf, -1, dummy))
            leaf = len(nodes) - 1
        var cur = _wrap_asms(nodes, fr.asms, leaf)
        var wi = len(fr.wrappers) - 1
        while wi >= 0:
            var qvid = fr.wrappers[wi][0]
            var qname = fr.wrappers[wi][1]
            nodes.append(FNode(FM_FORALL, cur, -1, dummy, qvid, qname))
            cur = len(nodes) - 1
            cur = _wrap_asms(nodes, fr.wrappers[wi][2], cur)
            wi -= 1
        out.append(cur)

    if len(out) == 0:
        nodes.append(FNode(FM_TRUE, -1, -1, dummy))
        out.append(len(nodes) - 1)
    return out^


def skolemize_and_cnf(
    mut arena: TermArena,
    nodes: List[FNode],
    root: Int,
    negate_root: Bool,
    max_clauses: Int = 512,
    tseitin_threshold: Int = 32,
) raises -> List[List[Literal]]:
    """Strictly iterative polarity-aware NNF + Skolemization (with Skolem functions
    `skoY(X1..Xk)` for alternating quantifiers) + Plaisted-Greenbaum definitional CNF
    fallback (`Normalize.sml`).
    """
    var dummy = Literal(False, 0)
    # Pass 1: Iterative top-down polarity-aware NNF + Skolemization with `(nid, neg, env_epoch)` DAG memoization.
    # Produces a quantifier-free NNF DAG in `nnf_nodes` using only LIT/TRUE/FALSE/AND/OR.
    var nnf_nodes = List[FNode]()
    var nnf_vals = List[Int]()
    var nnf_memo = Dict[String, Int]()
    var next_epoch = 1
    var work = List[_NnfFrame]()
    work.append(_NnfFrame(root, negate_root, 0, List[TermId](), Subst(), 0))

    while len(work) > 0:
        var fr = work.pop()
        var mkey = String(fr.nid, ":", 1 if fr.neg else 0, ":", fr.env_epoch)
        if fr.mode != 0:
            var out_nid: Int
            if fr.mode == 5:
                out_nid = nnf_vals[len(nnf_vals) - 1]
                nnf_memo[mkey] = out_nid
                continue
            elif fr.mode == 1 or fr.mode == 2:
                var rn = nnf_vals.pop()
                var ln = nnf_vals.pop()
                if ln == rn:
                    out_nid = ln
                else:
                    nnf_nodes.append(FNode(FM_AND if fr.mode == 1 else FM_OR, ln, rn, dummy))
                    out_nid = len(nnf_nodes) - 1
            elif fr.mode == 3:
                # Positive IFF: (~A | B) & (A | ~B)
                var nr = nnf_vals.pop()
                var pr = nnf_vals.pop()
                var nl = nnf_vals.pop()
                var pl = nnf_vals.pop()
                nnf_nodes.append(FNode(FM_OR, nl, pr, dummy))
                var c1 = len(nnf_nodes) - 1
                nnf_nodes.append(FNode(FM_OR, pl, nr, dummy))
                var c2 = len(nnf_nodes) - 1
                nnf_nodes.append(FNode(FM_AND, c1, c2, dummy))
                out_nid = len(nnf_nodes) - 1
            else:
                # Negative IFF: (A | B) & (~A | ~B)
                var nr = nnf_vals.pop()
                var pr = nnf_vals.pop()
                var nl = nnf_vals.pop()
                var pl = nnf_vals.pop()
                nnf_nodes.append(FNode(FM_OR, pl, pr, dummy))
                var c1 = len(nnf_nodes) - 1
                nnf_nodes.append(FNode(FM_OR, nl, nr, dummy))
                var c2 = len(nnf_nodes) - 1
                nnf_nodes.append(FNode(FM_AND, c1, c2, dummy))
                out_nid = len(nnf_nodes) - 1
            nnf_memo[mkey] = out_nid
            nnf_vals.append(out_nid)
            continue

        if mkey in nnf_memo:
            nnf_vals.append(nnf_memo[mkey])
            continue

        ref nd = nodes[fr.nid]
        if nd.kind == FM_LIT:
            var atom = nd.lit.atom
            if not fr.subst.is_empty():
                atom = arena.apply_subst(atom, fr.subst)
            var lit = Literal(not nd.lit.negated if fr.neg else nd.lit.negated, atom)
            nnf_nodes.append(FNode(FM_LIT, -1, -1, lit))
            var out_nid = len(nnf_nodes) - 1
            nnf_memo[mkey] = out_nid
            nnf_vals.append(out_nid)
        elif nd.kind == FM_TRUE:
            nnf_nodes.append(FNode(FM_FALSE if fr.neg else FM_TRUE, -1, -1, dummy))
            var out_nid = len(nnf_nodes) - 1
            nnf_memo[mkey] = out_nid
            nnf_vals.append(out_nid)
        elif nd.kind == FM_FALSE:
            nnf_nodes.append(FNode(FM_TRUE if fr.neg else FM_FALSE, -1, -1, dummy))
            var out_nid = len(nnf_nodes) - 1
            nnf_memo[mkey] = out_nid
            nnf_vals.append(out_nid)
        elif nd.kind == FM_NOT:
            work.append(_NnfFrame(fr.nid, fr.neg, UInt8(5), List[TermId](), Subst(), fr.env_epoch))
            work.append(_NnfFrame(nd.left, not fr.neg, 0, fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
        elif nd.kind == FM_FORALL or nd.kind == FM_EXISTS:
            # Universal iff (FORALL under positive polarity) or (EXISTS under negative polarity).
            var is_univ = (nd.kind == FM_FORALL and not fr.neg) or (nd.kind == FM_EXISTS and fr.neg)
            var body_fvs = _collect_fnode_free_vars(arena, nodes, nd.left)
            var child_env = fr.env_univ.copy()
            var child_subst = fr.subst.copy()
            if nd.qvar_id not in body_fvs:
                # Vacuous quantifier (miniscoping): drop binder without allocating vars/Skolems.
                work.append(_NnfFrame(fr.nid, fr.neg, UInt8(5), List[TermId](), Subst(), fr.env_epoch))
                work.append(_NnfFrame(nd.left, fr.neg, UInt8(0), child_env^, child_subst^, fr.env_epoch))
            elif is_univ:
                var uv = arena.mk_var(arena.fresh_var())
                child_subst.bind(nd.qvar_id, uv)
                child_env.append(uv)
                var cep = next_epoch
                next_epoch += 1
                work.append(_NnfFrame(fr.nid, fr.neg, UInt8(5), List[TermId](), Subst(), fr.env_epoch))
                work.append(_NnfFrame(nd.left, fr.neg, UInt8(0), child_env^, child_subst^, cep))
            else:
                # Miniscoped outer Skolemization (`Normalize.sml`): restrict Skolem function
                # arguments strictly to enclosing universal variables AND any unbound free
                # `KIND_VAR`s occurring in `nd.left` (implicitly universally quantified in `.ax`!).
                var used_uvs = Dict[TermId, Bool]()
                var free_unbound = List[VarId]()
                for fv in body_fvs:
                    if fv == nd.qvar_id:
                        continue
                    var bnd = fr.subst.get(fv)
                    if case .Some(bt) = bnd:
                        var bvars = Dict[VarId, Bool]()
                        arena.collect_vars(bt, bvars)
                        for bv in bvars:
                            used_uvs[arena.mk_var(bv)] = True
                    else:
                        free_unbound.append(fv)
                # Sort unbound free `VarId`s deterministically.
                for ui in range(1, len(free_unbound)):
                    var key = free_unbound[ui]
                    var uj = ui - 1
                    while uj >= 0 and free_unbound[uj] > key:
                        free_unbound[uj + 1] = free_unbound[uj]
                        uj -= 1
                    free_unbound[uj + 1] = key
                var needed_env = List[TermId](capacity=len(child_env) + len(free_unbound))
                var added_env = Dict[TermId, Bool]()
                for ei in range(len(child_env)):
                    if child_env[ei] in used_uvs and child_env[ei] not in added_env:
                        added_env[child_env[ei]] = True
                        needed_env.append(child_env[ei])
                for ui in range(len(free_unbound)):
                    var fvt = arena.mk_var(free_unbound[ui])
                    if fvt not in added_env:
                        added_env[fvt] = True
                        needed_env.append(fvt)
                var hint = nd.qvar_name if nd.qvar_name.byte_length() > 0 else "x"
                if len(needed_env) == 0:
                    child_subst.bind(nd.qvar_id, arena.fresh_skolem(hint))
                else:
                    var sk_fn = arena.fresh_skolem_fn(hint)
                    child_subst.bind(nd.qvar_id, arena.mk_app(sk_fn, needed_env))
                var cep = next_epoch
                next_epoch += 1
                work.append(_NnfFrame(fr.nid, fr.neg, UInt8(5), List[TermId](), Subst(), fr.env_epoch))
                work.append(_NnfFrame(nd.left, fr.neg, UInt8(0), child_env^, child_subst^, cep))
        elif nd.kind == FM_AND or nd.kind == FM_OR or nd.kind == FM_IMP:
            var is_conj: Bool
            var neg_l: Bool
            var neg_r: Bool
            if nd.kind == FM_AND:
                is_conj = not fr.neg
                neg_l = fr.neg
                neg_r = fr.neg
            elif nd.kind == FM_OR:
                is_conj = fr.neg
                neg_l = fr.neg
                neg_r = fr.neg
            else:
                is_conj = fr.neg
                neg_l = not fr.neg
                neg_r = fr.neg
            var cmode = UInt8(1) if is_conj else UInt8(2)
            work.append(_NnfFrame(fr.nid, fr.neg, cmode, List[TermId](), Subst(), fr.env_epoch))
            work.append(_NnfFrame(nd.right, neg_r, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
            work.append(_NnfFrame(nd.left, neg_l, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
        elif nd.kind == FM_IFF:
            var imode = UInt8(4) if fr.neg else UInt8(3)
            work.append(_NnfFrame(fr.nid, fr.neg, imode, List[TermId](), Subst(), fr.env_epoch))
            work.append(_NnfFrame(nd.right, True, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
            work.append(_NnfFrame(nd.right, False, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
            work.append(_NnfFrame(nd.left, True, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))
            work.append(_NnfFrame(nd.left, False, UInt8(0), fr.env_univ.copy(), fr.subst.copy(), fr.env_epoch))

    var nnf_root = nnf_vals.pop()

    # Count in-degrees across the reachable NNF DAG so shared multi-clause nodes are hoisted once via Tseitin.
    var in_deg = List[Int](capacity=len(nnf_nodes))
    for _ in range(len(nnf_nodes)):
        in_deg.append(0)
    var deg_seen = Dict[Int, Bool]()
    var deg_work: List[Int] = [nnf_root]
    while len(deg_work) > 0:
        var dnid = deg_work.pop()
        if dnid in deg_seen:
            continue
        deg_seen[dnid] = True
        ref dnd = nnf_nodes[dnid]
        if dnd.kind == FM_AND or dnd.kind == FM_OR:
            if dnd.left >= 0:
                in_deg[dnd.left] += 1
                deg_work.append(dnd.left)
            if dnd.right >= 0 and dnd.right != dnd.left:
                in_deg[dnd.right] += 1
                deg_work.append(dnd.right)

    # Pass 2: Iterative NNF DAG -> CNF with memoization & Plaisted-Greenbaum Tseitin definitional CNF.
    var cnf_work: List[Tuple[Int, Bool]] = [(nnf_root, False)]
    var cnf_results = List[List[List[Literal]]]()
    var cnf_memo = Dict[Int, List[List[Literal]]]()
    var def_clauses = List[List[Literal]]()
    var def_counter = 0

    while len(cnf_work) > 0:
        var item = cnf_work.pop()
        var nid = item[0]
        var combine = item[1]
        ref nd = nnf_nodes[nid]

        if not combine and nid in cnf_memo:
            cnf_results.append(cnf_memo[nid].copy())
            continue

        if nd.kind == FM_LIT:
            var cl: List[Literal] = [nd.lit]
            var cnf = List[List[Literal]]()
            cnf.append(cl^)
            cnf_memo[nid] = cnf.copy()
            cnf_results.append(cnf^)
        elif nd.kind == FM_TRUE:
            var empty_cnf = List[List[Literal]]()
            cnf_memo[nid] = empty_cnf.copy()
            cnf_results.append(empty_cnf^)
        elif nd.kind == FM_FALSE:
            var cnf = List[List[Literal]]()
            cnf.append(List[Literal]())
            cnf_memo[nid] = cnf.copy()
            cnf_results.append(cnf^)
        elif nd.kind == FM_AND:
            if not combine:
                if nd.left == nd.right:
                    cnf_work.append((nd.left, False))
                else:
                    cnf_work.append((nid, True))
                    cnf_work.append((nd.right, False))
                    cnf_work.append((nd.left, False))
            else:
                var right_cnf = cnf_results.pop()
                var left_cnf = cnf_results.pop()
                for i in range(len(right_cnf)):
                    left_cnf.append(right_cnf[i].copy())
                if in_deg[nid] >= 2 and len(left_cnf) >= 2:
                    var free_vars = _collect_clauses_vars(arena, left_cnf)
                    while String("def_cnf_", def_counter) in arena.sym_to_id:
                        def_counter += 1
                    var def_sym = arena.intern_sym(String("def_cnf_", def_counter))
                    def_counter += 1
                    var def_atom = arena.mk_app(def_sym, free_vars)
                    var neg_def = Literal(True, def_atom)
                    var pos_def = Literal(False, def_atom)
                    for i in range(len(left_cnf)):
                        var dc = List[Literal](capacity=len(left_cnf[i]) + 1)
                        dc.append(neg_def)
                        for j in range(len(left_cnf[i])):
                            dc.append(left_cnf[i][j])
                        def_clauses.append(dc^)
                    var unit_cl: List[Literal] = [pos_def]
                    var hoisted = List[List[Literal]]()
                    hoisted.append(unit_cl^)
                    cnf_memo[nid] = hoisted.copy()
                    cnf_results.append(hoisted^)
                else:
                    cnf_memo[nid] = left_cnf.copy()
                    cnf_results.append(left_cnf^)
        elif nd.kind == FM_OR:
            if not combine:
                if nd.left == nd.right:
                    cnf_work.append((nd.left, False))
                else:
                    cnf_work.append((nid, True))
                    cnf_work.append((nd.right, False))
                    cnf_work.append((nd.left, False))
            else:
                var right_cnf = cnf_results.pop()
                var left_cnf = cnf_results.pop()
                var nl_c = len(left_cnf)
                var nr_c = len(right_cnf)
                var exceeds_tseitin = (nl_c > 1 and nr_c > 1 and (nl_c > tseitin_threshold or nr_c > tseitin_threshold or nl_c * nr_c > tseitin_threshold))
                var res_cnf: List[List[Literal]]
                if exceeds_tseitin:
                    # Plaisted-Greenbaum definitional CNF: hoist the larger side `H` via
                    # `def_cnf_k(free_vars(H)) => H` at top level and return `def_cnf_k | K`.
                    var hoist_left = nl_c >= nr_c
                    var hoist = left_cnf.copy() if hoist_left else right_cnf.copy()
                    var keep = right_cnf.copy() if hoist_left else left_cnf.copy()
                    var free_vars = _collect_clauses_vars(arena, hoist)
                    while String("def_cnf_", def_counter) in arena.sym_to_id:
                        def_counter += 1
                    var def_sym = arena.intern_sym(String("def_cnf_", def_counter))
                    def_counter += 1
                    var def_atom = arena.mk_app(def_sym, free_vars)
                    var neg_def = Literal(True, def_atom)
                    var pos_def = Literal(False, def_atom)
                    for i in range(len(hoist)):
                        var dc = List[Literal](capacity=len(hoist[i]) + 1)
                        dc.append(neg_def)
                        for j in range(len(hoist[i])):
                            dc.append(hoist[i][j])
                        def_clauses.append(dc^)
                    var out = List[List[Literal]](capacity=len(keep))
                    for i in range(len(keep)):
                        var kc = List[Literal](capacity=len(keep[i]) + 1)
                        kc.append(pos_def)
                        for j in range(len(keep[i])):
                            kc.append(keep[i][j])
                        out.append(kc^)
                    res_cnf = out^
                else:
                    if nl_c > 0 and nr_c > 0 and (nl_c > max_clauses or nr_c > max_clauses or nl_c * nr_c > max_clauses):
                        raise Error("formula CNF expansion exceeded clause limit")
                    var out = List[List[Literal]](capacity=nl_c * nr_c)
                    _distribute_or(left_cnf, right_cnf, out, max_clauses)
                    res_cnf = out^
                var should_hoist_shared = (
                    in_deg[nid] >= 2
                    and (len(res_cnf) >= 2 or (len(res_cnf) == 1 and len(res_cnf[0]) >= 4))
                )
                if should_hoist_shared:
                    var free_vars = _collect_clauses_vars(arena, res_cnf)
                    while String("def_cnf_", def_counter) in arena.sym_to_id:
                        def_counter += 1
                    var def_sym = arena.intern_sym(String("def_cnf_", def_counter))
                    def_counter += 1
                    var def_atom = arena.mk_app(def_sym, free_vars)
                    var neg_def = Literal(True, def_atom)
                    var pos_def = Literal(False, def_atom)
                    for i in range(len(res_cnf)):
                        var dc = List[Literal](capacity=len(res_cnf[i]) + 1)
                        dc.append(neg_def)
                        for j in range(len(res_cnf[i])):
                            dc.append(res_cnf[i][j])
                        def_clauses.append(dc^)
                    var unit_cl: List[Literal] = [pos_def]
                    var hoisted = List[List[Literal]]()
                    hoisted.append(unit_cl^)
                    cnf_memo[nid] = hoisted.copy()
                    cnf_results.append(hoisted^)
                else:
                    cnf_memo[nid] = res_cnf.copy()
                    cnf_results.append(res_cnf^)

    var final_cnf = cnf_results.pop()
    for i in range(len(def_clauses)):
        final_cnf.append(def_clauses[i].copy())
    return final_cnf^


def formula_to_cnf(
    nodes: List[FNode],
    root: Int,
    negate_root: Bool,
    max_clauses: Int = 512,
) raises -> List[List[Literal]]:
    """Iterative NNF + distributive CNF lowering for `FNode` formula DAGs with memoization & OOM guards."""
    var work: List[Tuple[Int, Bool, Bool]] = [(root, negate_root, False)]
    var results = List[List[List[Literal]]]()
    var memo = Dict[Int, List[List[Literal]]]()

    while len(work) > 0:
        var item = work.pop()
        var nid = item[0]
        var neg = item[1]
        var combine = item[2]
        var mkey = (nid << 1) | (1 if neg else 0)
        if not combine and mkey in memo:
            results.append(memo[mkey].copy())
            continue
        ref nd = nodes[nid]

        if nd.kind == FM_LIT:
            var l = nd.lit.negate() if neg else nd.lit
            var cl: List[Literal] = [l]
            var cnf = List[List[Literal]]()
            cnf.append(cl^)
            memo[mkey] = cnf.copy()
            results.append(cnf^)
        elif nd.kind == FM_TRUE:
            var cnf = List[List[Literal]]()
            if neg:
                cnf.append(List[Literal]())
            memo[mkey] = cnf.copy()
            results.append(cnf^)
        elif nd.kind == FM_FALSE:
            var cnf = List[List[Literal]]()
            if not neg:
                cnf.append(List[Literal]())
            memo[mkey] = cnf.copy()
            results.append(cnf^)
        elif nd.kind == FM_NOT:
            if not combine:
                work.append((nid, neg, True))
                work.append((nd.left, not neg, False))
            else:
                var child_cnf = results[len(results) - 1].copy()
                memo[mkey] = child_cnf^
        elif nd.kind == FM_AND or nd.kind == FM_OR or nd.kind == FM_IMP:
            var is_conj: Bool
            var neg_l: Bool
            var neg_r: Bool
            if nd.kind == FM_AND:
                is_conj = not neg
                neg_l = neg
                neg_r = neg
            elif nd.kind == FM_OR:
                is_conj = neg
                neg_l = neg
                neg_r = neg
            else:
                is_conj = neg
                neg_l = not neg
                neg_r = neg
            if not combine:
                if nd.left == nd.right and neg_l == neg_r:
                    work.append((nid, neg, True))
                    work.append((nd.left, neg_l, False))
                else:
                    work.append((nid, neg, True))
                    work.append((nd.right, neg_r, False))
                    work.append((nd.left, neg_l, False))
            else:
                if nd.left == nd.right and neg_l == neg_r:
                    var single_cnf = results[len(results) - 1].copy()
                    memo[mkey] = single_cnf^
                else:
                    var right_cnf = results.pop()
                    var left_cnf = results.pop()
                    if is_conj:
                        if len(left_cnf) + len(right_cnf) > max_clauses:
                            raise Error("formula CNF expansion exceeded clause limit")
                        for i in range(len(right_cnf)):
                            left_cnf.append(right_cnf[i].copy())
                        memo[mkey] = left_cnf.copy()
                        results.append(left_cnf^)
                    else:
                        var nl_c = len(left_cnf)
                        var nr_c = len(right_cnf)
                        if nl_c > 0 and nr_c > 0 and (nl_c > max_clauses or nr_c > max_clauses or nl_c * nr_c > max_clauses):
                            raise Error("formula CNF expansion exceeded clause limit")
                        var out = List[List[Literal]](capacity=nl_c * nr_c)
                        _distribute_or(left_cnf, right_cnf, out, max_clauses)
                        memo[mkey] = out.copy()
                        results.append(out^)
        elif nd.kind == FM_IFF:
            if not combine:
                work.append((nid, neg, True))
                work.append((nd.right, True, False))
                work.append((nd.right, False, False))
                work.append((nd.left, True, False))
                work.append((nd.left, False, False))
            else:
                var nr = results.pop()
                var pr = results.pop()
                var nl = results.pop()
                var pl = results.pop()
                var out = List[List[Literal]]()
                if not neg:
                    _distribute_or(nl, pr, out, max_clauses)
                    _distribute_or(pl, nr, out, max_clauses)
                else:
                    _distribute_or(pl, pr, out, max_clauses)
                    _distribute_or(nl, nr, out, max_clauses)
                memo[mkey] = out.copy()
                results.append(out^)
        else:
            raise Error("formula_to_cnf: quantifiers require skolemize_and_cnf")
    return results.pop()
