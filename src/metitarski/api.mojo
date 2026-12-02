"""High-level Mojo expression, formula, and proving API for MetiTarski Mojo.

Provides an ergonomic, zero-global-state Mojo interface: create an explicit
`Context`, declare real variables with `Real("x", ctx)` or `Reals("x y", ctx)`,
compose exact arithmetic and special-function inequalities using natural
operators (`+`, `-`, `*`, `/`, `**`, `<=`, `<`, `>=`, `>`), and prove them
directly in process with `prove(...)` or stateful `Solver` — no TPTP string
parsing needed.
"""

from std.collections import Dict
from std.memory import ArcPointer
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
)
from .clause import (
    Literal, Clause,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION, INF_SPLIT, INF_CASE_SPLIT,
    INF_SUBST, INF_RESOLVE, INF_REFL, INF_EQUALITY,
)
from .axioms import AxiomDef
from .rcf import RCFEngine
from .refute import preflight_refute
from .prover import Prover, ProverConfig, ProveResult, prove_staged


# Internal formula AST node tags (strictly iterative CNF lowering & formatting).
comptime _FM_LIT: UInt8 = 0
comptime _FM_NOT: UInt8 = 1
comptime _FM_AND: UInt8 = 2
comptime _FM_OR: UInt8 = 3
comptime _FM_IMP: UInt8 = 4
comptime _FM_IFF: UInt8 = 5
comptime _FM_TRUE: UInt8 = 6
comptime _FM_FALSE: UInt8 = 7


@fieldwise_init
struct _FormulaNode(Copyable, Movable):
    var kind: UInt8
    var left: Int
    var right: Int
    var lit: Literal


struct _ContextOwner(Movable):
    var arena: TermArena
    var fnodes: List[_FormulaNode]
    var skolem_vars: Dict[String, TermId]
    var exist_vars: Dict[String, TermId]
    var axiom_vars: Dict[String, TermId]
    var sym_to_user_name: Dict[SymId, String]

    def __init__(out self) raises:
        self.arena = TermArena()
        self.fnodes = List[_FormulaNode]()
        self.skolem_vars = Dict[String, TermId]()
        self.exist_vars = Dict[String, TermId]()
        self.axiom_vars = Dict[String, TermId]()
        self.sym_to_user_name = Dict[SymId, String]()

    def push_fnode(mut self, kind: UInt8, left: Int, right: Int, lit: Literal) -> Int:
        self.fnodes.append(_FormulaNode(kind, left, right, lit))
        return len(self.fnodes) - 1


def _split_names(names: String) -> List[String]:
    var out = List[String]()
    for part in names.split():
        var s = String(part)
        if s.byte_length() > 0:
            out.append(s)
    return out^


def _same_owner(a: ArcPointer[_ContextOwner], b: ArcPointer[_ContextOwner]) -> Bool:
    return a.ptr() == b.ptr()


def _parse_exact_rational(text: String) raises -> Rational:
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
            ev = ev * 10 + Int(c - UInt8(ord("0")))
            i += 1
        exp10 += esign * ev

    var mantissa = Integer(digits)
    if neg:
        mantissa = -mantissa
    var ten = Integer(10)
    if exp10 >= 0:
        var p = Integer(1)
        for _ in range(exp10):
            p = p * ten
        return Rational(mantissa * p, Integer(1))
    var p = Integer(1)
    for _ in range(-exp10):
        p = p * ten
    return Rational(mantissa, p)


def _formula_to_cnf(nodes: List[_FormulaNode], root: Int, negate_root: Bool) raises -> List[List[Literal]]:
    """Iterative NNF + distributive CNF lowering for `Formula` trees."""
    var work: List[Tuple[Int, Bool, Bool]] = [(root, negate_root, False)]
    var results = List[List[List[Literal]]]()

    while len(work) > 0:
        var item = work.pop()
        var nid = item[0]
        var neg = item[1]
        var combine = item[2]
        ref nd = nodes[nid]

        if nd.kind == _FM_LIT:
            var l = nd.lit.negate() if neg else nd.lit
            var cl: List[Literal] = [l]
            var cnf = List[List[Literal]]()
            cnf.append(cl^)
            results.append(cnf^)
        elif nd.kind == _FM_TRUE:
            var cnf = List[List[Literal]]()
            if neg:
                cnf.append(List[Literal]())
            results.append(cnf^)
        elif nd.kind == _FM_FALSE:
            var cnf = List[List[Literal]]()
            if not neg:
                cnf.append(List[Literal]())
            results.append(cnf^)
        elif nd.kind == _FM_NOT:
            work.append((nd.left, not neg, False))
        elif nd.kind == _FM_AND or nd.kind == _FM_OR or nd.kind == _FM_IMP:
            var is_conj: Bool
            var neg_l: Bool
            var neg_r: Bool
            if nd.kind == _FM_AND:
                is_conj = not neg
                neg_l = neg
                neg_r = neg
            elif nd.kind == _FM_OR:
                is_conj = neg
                neg_l = neg
                neg_r = neg
            else:
                is_conj = neg
                neg_l = not neg
                neg_r = neg
            if not combine:
                work.append((nid, neg, True))
                work.append((nd.right, neg_r, False))
                work.append((nd.left, neg_l, False))
            else:
                var right_cnf = results.pop()
                var left_cnf = results.pop()
                if is_conj:
                    for i in range(len(right_cnf)):
                        left_cnf.append(right_cnf[i].copy())
                    results.append(left_cnf^)
                else:
                    if len(left_cnf) * len(right_cnf) > 512:
                        raise Error("metitarski: formula CNF expansion exceeded 512 clauses")
                    var out = List[List[Literal]](capacity=len(left_cnf) * len(right_cnf))
                    for i in range(len(left_cnf)):
                        for j in range(len(right_cnf)):
                            var cl = left_cnf[i].copy()
                            for k in range(len(right_cnf[j])):
                                cl.append(right_cnf[j][k])
                            out.append(cl^)
                    results.append(out^)
        elif nd.kind == _FM_IFF:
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
                    if len(nl) * len(pr) + len(pl) * len(nr) > 512:
                        raise Error("metitarski: formula CNF expansion exceeded 512 clauses")
                    for i in range(len(nl)):
                        for j in range(len(pr)):
                            var cl = nl[i].copy()
                            for k in range(len(pr[j])):
                                cl.append(pr[j][k])
                            out.append(cl^)
                    for i in range(len(pl)):
                        for j in range(len(nr)):
                            var cl = pl[i].copy()
                            for k in range(len(nr[j])):
                                cl.append(nr[j][k])
                            out.append(cl^)
                else:
                    if len(pl) * len(pr) + len(nl) * len(nr) > 512:
                        raise Error("metitarski: formula CNF expansion exceeded 512 clauses")
                    for i in range(len(pl)):
                        for j in range(len(pr)):
                            var cl = pl[i].copy()
                            for k in range(len(pr[j])):
                                cl.append(pr[j][k])
                            out.append(cl^)
                    for i in range(len(nl)):
                        for j in range(len(nr)):
                            var cl = nl[i].copy()
                            for k in range(len(nr[j])):
                                cl.append(nr[j][k])
                            out.append(cl^)
                results.append(out^)
    return results.pop()


def _format_literal(arena: TermArena, lit: Literal) -> String:
    var atom = lit.atom
    if arena.is_app(atom) and arena.nodes[Int(atom)].arity == 2:
        var sym = arena.nodes[Int(atom)].sym
        var a = arena.format_term(arena.arg(atom, 0))
        var b = arena.format_term(arena.arg(atom, 1))
        if sym == SYM_LE:
            return String(b, " < ", a) if lit.negated else String(a, " <= ", b)
        if sym == SYM_EQ:
            return String(a, " != ", b) if lit.negated else String(a, " = ", b)
    if lit.negated:
        return String("~", arena.format_term(atom))
    return arena.format_term(atom)


def _format_formula(arena: TermArena, nodes: List[_FormulaNode], root: Int) -> String:
    """Strictly iterative human-readable formatter for `Formula` trees."""
    var work: List[Tuple[Int, Bool]] = [(root, False)]
    var results = List[String]()
    while len(work) > 0:
        var item = work.pop()
        var nid = item[0]
        var combine = item[1]
        ref nd = nodes[nid]
        if nd.kind == _FM_LIT:
            results.append(_format_literal(arena, nd.lit))
        elif nd.kind == _FM_TRUE:
            results.append("true")
        elif nd.kind == _FM_FALSE:
            results.append("false")
        elif nd.kind == _FM_NOT:
            if not combine:
                work.append((nid, True))
                work.append((nd.left, False))
            else:
                var inner = results.pop()
                results.append(String("~(", inner, ")"))
        else:
            if not combine:
                work.append((nid, True))
                work.append((nd.right, False))
                work.append((nd.left, False))
            else:
                var rs = results.pop()
                var ls = results.pop()
                var op: String
                if nd.kind == _FM_AND:
                    op = " & "
                elif nd.kind == _FM_OR:
                    op = " | "
                elif nd.kind == _FM_IMP:
                    op = " => "
                else:
                    op = " <=> "
                results.append(String("(", ls, op, rs, ")"))
    return results.pop()


def _rule_name(rule: UInt8) -> String:
    if rule == INF_AXIOM:
        return "AXIOM"
    if rule == INF_ASSUME:
        return "ASSUME"
    if rule == INF_ARITH:
        return "ARITH"
    if rule == INF_DECISION:
        return "DECISION"
    if rule == INF_SPLIT:
        return "SPLIT"
    if rule == INF_CASE_SPLIT:
        return "CASE_SPLIT"
    if rule == INF_SUBST:
        return "SUBST"
    if rule == INF_RESOLVE:
        return "RESOLVE"
    if rule == INF_REFL:
        return "REFL"
    if rule == INF_EQUALITY:
        return "EQUALITY"
    return String("RULE_", Int(rule))


struct Context(Copyable, ImplicitlyCopyable, Movable):
    """Reference-counted owner of a `TermArena` and formula store for high-level Mojo expressions.

    Every `Expr` and `Formula` keeps its owning `Context` alive automatically,
    so there is no hidden global state. Multiple `prove(...)` calls can reuse
    the same `Context` and variables cleanly.
    """

    var _owner: ArcPointer[_ContextOwner]

    def __init__(out self) raises:
        """Create a fresh proving context with an empty `TermArena`."""
        self._owner = ArcPointer(_ContextOwner())

    def __init__(out self, owner: ArcPointer[_ContextOwner]):
        """Wrap an existing context owner handle."""
        self._owner = owner

    def __init__(out self, *, copy: Self):
        """Copy-construct a shared handle to the same context."""
        self._owner = copy._owner

    def real(self, name: String) -> Expr:
        """Declare or look up a universally quantified real variable `name`."""
        var existing = self._owner[].skolem_vars.get(name)
        if case .Some(tid) = existing:
            return Expr(self._owner, tid)
        var tid = self._owner[].arena.fresh_skolem(name)
        self._owner[].skolem_vars[name] = tid
        var sid = self._owner[].arena.nodes[Int(tid)].sym
        self._owner[].sym_to_user_name[sid] = name
        return Expr(self._owner, tid)

    def exists_real(self, name: String) -> Expr:
        """Declare or look up an existentially quantified real variable `name`."""
        var existing = self._owner[].exist_vars.get(name)
        if case .Some(tid) = existing:
            return Expr(self._owner, tid)
        var tid = self._owner[].arena.mk_var_named(String("Q_", name))
        self._owner[].exist_vars[name] = tid
        return Expr(self._owner, tid)

    def axiom_var(self, name: String) -> Expr:
        """Declare or look up a universally quantified variable `name` for use inside user-defined axioms."""
        var existing = self._owner[].axiom_vars.get(name)
        if case .Some(tid) = existing:
            return Expr(self._owner, tid)
        var tid = self._owner[].arena.mk_var_named(String("AX_", name))
        self._owner[].axiom_vars[name] = tid
        return Expr(self._owner, tid)

    def function(self, name: String) -> Func:
        """Declare a callable user-defined function symbol `name` bound to this context."""
        var sid = self._owner[].arena.intern_sym(name)
        return Func(self._owner, sid, name)

    def val(self, n: Int) raises -> Expr:
        """Create an exact integer constant expression."""
        return Expr(self._owner, self._owner[].arena.mk_int(n))

    def val(self, n: Integer) -> Expr:
        """Create an exact arbitrary-precision `apn_mojo.Integer` constant expression."""
        return Expr(self._owner, self._owner[].arena.mk_rat(Rational(n)))

    def val(self, r: Rational) -> Expr:
        """Create an exact arbitrary-precision `apn_mojo.Rational` constant expression."""
        return Expr(self._owner, self._owner[].arena.mk_rat(r))

    def val(self, text: String) raises -> Expr:
        """Parse an exact integer, decimal, scientific, or fraction string (e.g. `"3.15"`, `".1"`, `"22/7"`)."""
        return Expr(self._owner, self._owner[].arena.mk_rat(_parse_exact_rational(text)))

    def rat(self, num: Int, den: Int) raises -> Expr:
        """Create an exact rational fraction expression `num / den`."""
        return Expr(self._owner, self._owner[].arena.mk_frac(num, den))

    def arena(self) -> ref [self._owner[].arena] TermArena:
        """Borrow a mutable reference to this context's underlying `TermArena` for low-level interoperability."""
        return self._owner[].arena

    def pi(self) -> Expr:
        """Return the symbolic real constant `pi`."""
        return Expr(self._owner, self._owner[].arena.mk_const(SYM_PI))

    def bool_val(self, v: Bool) -> Formula:
        """Return the constant Boolean formula `$true` or `$false`."""
        var dummy = Literal(False, 0)
        var kind = _FM_TRUE if v else _FM_FALSE
        var fid = self._owner[].push_fnode(kind, -1, -1, dummy)
        return Formula(self._owner, fid)

    def format_proof(self, res: ProveResult) -> String:
        """Format the active refutation proof cone from `res` as a human-readable multi-line string."""
        return format_proof(self, res)

    def func(self, name: String, *args: Expr) raises -> Expr:
        """Apply a user-defined function symbol `name` to positional `Expr` arguments."""
        var tids = List[TermId](capacity=len(args))
        for i in range(len(args)):
            if not _same_owner(self._owner, args[i]._owner):
                raise Error("metitarski: cannot combine Expr values from different Contexts")
            tids.append(args[i]._tid)
        var sid = self._owner[].arena.intern_sym(name)
        return Expr(self._owner, self._owner[].arena.mk_app(sid, tids))


struct Func(Copyable, ImplicitlyCopyable, Movable, Writable):
    """Callable handle for a user-defined real-valued function symbol (e.g. `var f = Function("f", ctx); f(x)`)."""

    var _owner: ArcPointer[_ContextOwner]
    var _sym: SymId
    var _name: String

    def __init__(out self, owner: ArcPointer[_ContextOwner], sym: SymId, name: String):
        """Wrap an interned function symbol owned by `owner`."""
        self._owner = owner
        self._sym = sym
        self._name = name

    def __init__(out self, *, copy: Self):
        """Copy-construct a `Func` handle."""
        self._owner = copy._owner
        self._sym = copy._sym
        self._name = copy._name

    def name(self) -> String:
        """Return this function's symbol name."""
        return self._name

    def sym_id(self) -> SymId:
        """Return the underlying `SymId` in the context's `TermArena`."""
        return self._sym

    def ctx(self) -> Context:
        """Return the `Context` owning this function symbol."""
        return Context(self._owner)

    def write_to(self, mut writer: Some[Writer]):
        """Write this function's name to `writer`."""
        writer.write(self._name)

    def __call__(self, *args: Expr) raises -> Expr:
        """Apply this function symbol to positional `Expr` arguments."""
        var tids = List[TermId](capacity=len(args))
        for i in range(len(args)):
            if not _same_owner(self._owner, args[i]._owner):
                raise Error("metitarski: Func argument belongs to a different Context")
            tids.append(args[i]._tid)
        return Expr(self._owner, self._owner[].arena.mk_app(self._sym, tids))

    def __call__(self, args: List[Expr]) raises -> Expr:
        """Apply this function symbol to a `List[Expr]` of arguments."""
        var tids = List[TermId](capacity=len(args))
        for i in range(len(args)):
            if not _same_owner(self._owner, args[i]._owner):
                raise Error("metitarski: Func argument belongs to a different Context")
            tids.append(args[i]._tid)
        return Expr(self._owner, self._owner[].arena.mk_app(self._sym, tids))


struct Expr(Copyable, ImplicitlyCopyable, Movable, Equatable, Writable):
    """Real-valued expression handle supporting natural arithmetic and inequality operators."""

    var _owner: ArcPointer[_ContextOwner]
    var _tid: TermId

    def __init__(out self, owner: ArcPointer[_ContextOwner], tid: TermId):
        """Wrap an interned `TermId` owned by `owner`."""
        self._owner = owner
        self._tid = tid

    def __init__(out self, *, copy: Self):
        """Copy-construct an `Expr` handle."""
        self._owner = copy._owner
        self._tid = copy._tid

    def ctx(self) -> Context:
        """Return the `Context` owning this expression."""
        return Context(self._owner)

    def term_id(self) -> TermId:
        """Return the underlying hash-consed `TermId` inside the context's `TermArena`."""
        return self._tid

    def const_sym_id(self) -> Optional[SymId]:
        """Return the `SymId` if this expression is a 0-ary symbol/Skolem constant, or `None`."""
        ref arena = self._owner[].arena
        if arena.is_app(self._tid) and arena.nodes[Int(self._tid)].arity == 0:
            return arena.nodes[Int(self._tid)].sym
        return None

    def __eq__(self, other: Self) -> Bool:
        """Structural identity of two `Expr` handles (use `.eq(other)` or `Eq(a, b)` for logical equality)."""
        return _same_owner(self._owner, other._owner) and self._tid == other._tid

    def _check_same_ctx(self, other: Expr) raises:
        if not _same_owner(self._owner, other._owner):
            raise Error("metitarski: cannot combine Expr values from different Contexts")

    def _from_int(self, n: Int) raises -> Expr:
        return Expr(self._owner, self._owner[].arena.mk_int(n))

    def _from_integer(self, n: Integer) -> Expr:
        return Expr(self._owner, self._owner[].arena.mk_rat(Rational(n)))

    def _from_rational(self, r: Rational) -> Expr:
        return Expr(self._owner, self._owner[].arena.mk_rat(r))

    def _mk_bin(self, sym: SymId, other: Expr) raises -> Expr:
        self._check_same_ctx(other)
        return Expr(self._owner, self._owner[].arena.mk_binary(sym, self._tid, other._tid))

    def _mk_lit_formula(self, negated: Bool, sym: SymId, lhs: TermId, rhs: TermId) -> Formula:
        var atom = self._owner[].arena.mk_binary(sym, lhs, rhs)
        var fid = self._owner[].push_fnode(_FM_LIT, -1, -1, Literal(negated, atom))
        return Formula(self._owner, fid)

    def write_to(self, mut writer: Some[Writer]):
        """Format this expression using `TermArena.format_term`."""
        writer.write(self._owner[].arena.format_term(self._tid))

    # --- Unary arithmetic ---

    def __neg__(self) -> Expr:
        """Unary negation `-self`."""
        return Expr(self._owner, self._owner[].arena.mk_unary(SYM_NEG, self._tid))

    def __pos__(self) -> Expr:
        """Unary plus `+self`."""
        return self

    # --- Addition ---

    def __add__(self, other: Expr) raises -> Expr:
        """Add two real expressions `self + other`."""
        return self._mk_bin(SYM_ADD, other)

    def __add__(self, other: Int) raises -> Expr:
        """Add an exact `Int` literal `self + other`."""
        return self + self._from_int(other)

    def __radd__(self, other: Int) raises -> Expr:
        """Reflected addition `other + self` with an `Int` literal on the left."""
        return self._from_int(other) + self

    def __add__(self, other: Integer) raises -> Expr:
        """Add an exact `apn_mojo.Integer` literal."""
        return self + self._from_integer(other)

    def __radd__(self, other: Integer) raises -> Expr:
        """Reflected addition with an `apn_mojo.Integer` on the left."""
        return self._from_integer(other) + self

    def __add__(self, other: Rational) raises -> Expr:
        """Add an exact `apn_mojo.Rational` literal."""
        return self + self._from_rational(other)

    def __radd__(self, other: Rational) raises -> Expr:
        """Reflected addition with an `apn_mojo.Rational` on the left."""
        return self._from_rational(other) + self

    # --- Subtraction ---

    def __sub__(self, other: Expr) raises -> Expr:
        """Subtract two real expressions `self - other`."""
        return self._mk_bin(SYM_SUB, other)

    def __sub__(self, other: Int) raises -> Expr:
        """Subtract an exact `Int` literal `self - other`."""
        return self - self._from_int(other)

    def __rsub__(self, other: Int) raises -> Expr:
        """Reflected subtraction `other - self` with an `Int` literal on the left."""
        return self._from_int(other) - self

    def __sub__(self, other: Integer) raises -> Expr:
        """Subtract an exact `apn_mojo.Integer` literal."""
        return self - self._from_integer(other)

    def __rsub__(self, other: Integer) raises -> Expr:
        """Reflected subtraction with an `apn_mojo.Integer` on the left."""
        return self._from_integer(other) - self

    def __sub__(self, other: Rational) raises -> Expr:
        """Subtract an exact `apn_mojo.Rational` literal."""
        return self - self._from_rational(other)

    def __rsub__(self, other: Rational) raises -> Expr:
        """Reflected subtraction with an `apn_mojo.Rational` on the left."""
        return self._from_rational(other) - self

    # --- Multiplication ---

    def __mul__(self, other: Expr) raises -> Expr:
        """Multiply two real expressions `self * other`."""
        return self._mk_bin(SYM_MUL, other)

    def __mul__(self, other: Int) raises -> Expr:
        """Multiply by an exact `Int` literal `self * other`."""
        return self * self._from_int(other)

    def __rmul__(self, other: Int) raises -> Expr:
        """Reflected multiplication `other * self` with an `Int` literal on the left."""
        return self._from_int(other) * self

    def __mul__(self, other: Integer) raises -> Expr:
        """Multiply by an exact `apn_mojo.Integer` literal."""
        return self * self._from_integer(other)

    def __rmul__(self, other: Integer) raises -> Expr:
        """Reflected multiplication with an `apn_mojo.Integer` on the left."""
        return self._from_integer(other) * self

    def __mul__(self, other: Rational) raises -> Expr:
        """Multiply by an exact `apn_mojo.Rational` literal."""
        return self * self._from_rational(other)

    def __rmul__(self, other: Rational) raises -> Expr:
        """Reflected multiplication with an `apn_mojo.Rational` on the left."""
        return self._from_rational(other) * self

    # --- Division ---

    def __truediv__(self, other: Expr) raises -> Expr:
        """Divide two real expressions `self / other`."""
        return self._mk_bin(SYM_DIV, other)

    def __truediv__(self, other: Int) raises -> Expr:
        """Divide by an exact `Int` literal `self / other`."""
        return self / self._from_int(other)

    def __rtruediv__(self, other: Int) raises -> Expr:
        """Reflected division `other / self` with an `Int` literal on the left."""
        return self._from_int(other) / self

    def __truediv__(self, other: Integer) raises -> Expr:
        """Divide by an exact `apn_mojo.Integer` literal."""
        return self / self._from_integer(other)

    def __rtruediv__(self, other: Integer) raises -> Expr:
        """Reflected division with an `apn_mojo.Integer` on the left."""
        return self._from_integer(other) / self

    def __truediv__(self, other: Rational) raises -> Expr:
        """Divide by an exact `apn_mojo.Rational` literal."""
        return self / self._from_rational(other)

    def __rtruediv__(self, other: Rational) raises -> Expr:
        """Reflected division with an `apn_mojo.Rational` on the left."""
        return self._from_rational(other) / self

    # --- Exponentiation ---

    def __pow__(self, other: Expr) raises -> Expr:
        """Exponentiate `self ** other`."""
        return self._mk_bin(SYM_POW, other)

    def __pow__(self, other: Int) raises -> Expr:
        """Raise `self` to an exact `Int` power `self ** other`."""
        return self ** self._from_int(other)

    def __rpow__(self, other: Int) raises -> Expr:
        """Reflected exponentiation `other ** self`."""
        return self._from_int(other) ** self

    def __pow__(self, other: Integer) raises -> Expr:
        """Raise `self` to an exact `apn_mojo.Integer` power."""
        return self ** self._from_integer(other)

    def __rpow__(self, other: Integer) raises -> Expr:
        """Reflected exponentiation with an `apn_mojo.Integer` base."""
        return self._from_integer(other) ** self

    def __pow__(self, other: Rational) raises -> Expr:
        """Raise `self` to an exact `apn_mojo.Rational` power."""
        return self ** self._from_rational(other)

    def __rpow__(self, other: Rational) raises -> Expr:
        """Reflected exponentiation with an `apn_mojo.Rational` base."""
        return self._from_rational(other) ** self

    # --- Inequalities & equalities ---

    def __le__(self, other: Expr) raises -> Formula:
        """Build the formula `self <= other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(False, SYM_LE, self._tid, other._tid)

    def __le__(self, other: Int) raises -> Formula:
        """Build the formula `self <= other` against an `Int` literal."""
        return self <= self._from_int(other)

    def __le__(self, other: Integer) raises -> Formula:
        """Build the formula `self <= other` against an `apn_mojo.Integer`."""
        return self <= self._from_integer(other)

    def __le__(self, other: Rational) raises -> Formula:
        """Build the formula `self <= other` against an `apn_mojo.Rational`."""
        return self <= self._from_rational(other)

    def __ge__(self, other: Expr) raises -> Formula:
        """Build the formula `self >= other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(False, SYM_LE, other._tid, self._tid)

    def __ge__(self, other: Int) raises -> Formula:
        """Build the formula `self >= other` against an `Int` literal."""
        return self >= self._from_int(other)

    def __ge__(self, other: Integer) raises -> Formula:
        """Build the formula `self >= other` against an `apn_mojo.Integer`."""
        return self >= self._from_integer(other)

    def __ge__(self, other: Rational) raises -> Formula:
        """Build the formula `self >= other` against an `apn_mojo.Rational`."""
        return self >= self._from_rational(other)

    def __lt__(self, other: Expr) raises -> Formula:
        """Build the strict inequality `self < other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(True, SYM_LE, other._tid, self._tid)

    def __lt__(self, other: Int) raises -> Formula:
        """Build the strict inequality `self < other` against an `Int` literal."""
        return self < self._from_int(other)

    def __lt__(self, other: Integer) raises -> Formula:
        """Build the strict inequality `self < other` against an `apn_mojo.Integer`."""
        return self < self._from_integer(other)

    def __lt__(self, other: Rational) raises -> Formula:
        """Build the strict inequality `self < other` against an `apn_mojo.Rational`."""
        return self < self._from_rational(other)

    def __gt__(self, other: Expr) raises -> Formula:
        """Build the strict inequality `self > other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(True, SYM_LE, self._tid, other._tid)

    def __gt__(self, other: Int) raises -> Formula:
        """Build the strict inequality `self > other` against an `Int` literal."""
        return self > self._from_int(other)

    def __gt__(self, other: Integer) raises -> Formula:
        """Build the strict inequality `self > other` against an `apn_mojo.Integer`."""
        return self > self._from_integer(other)

    def __gt__(self, other: Rational) raises -> Formula:
        """Build the strict inequality `self > other` against an `apn_mojo.Rational`."""
        return self > self._from_rational(other)

    def eq(self, other: Expr) raises -> Formula:
        """Build the logical equality formula `self = other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(False, SYM_EQ, self._tid, other._tid)

    def eq(self, other: Int) raises -> Formula:
        """Build the logical equality formula `self = other` against an `Int` literal."""
        return self.eq(self._from_int(other))

    def eq(self, other: Integer) raises -> Formula:
        """Build the logical equality formula `self = other` against an `apn_mojo.Integer`."""
        return self.eq(self._from_integer(other))

    def eq(self, other: Rational) raises -> Formula:
        """Build the logical equality formula `self = other` against an `apn_mojo.Rational`."""
        return self.eq(self._from_rational(other))

    def ne(self, other: Expr) raises -> Formula:
        """Build the logical disequality formula `self != other`."""
        self._check_same_ctx(other)
        return self._mk_lit_formula(True, SYM_EQ, self._tid, other._tid)

    def ne(self, other: Int) raises -> Formula:
        """Build the logical disequality formula `self != other` against an `Int` literal."""
        return self.ne(self._from_int(other))

    def ne(self, other: Integer) raises -> Formula:
        """Build the logical disequality formula `self != other` against an `apn_mojo.Integer`."""
        return self.ne(self._from_integer(other))

    def ne(self, other: Rational) raises -> Formula:
        """Build the logical disequality formula `self != other` against an `apn_mojo.Rational`."""
        return self.ne(self._from_rational(other))

    def between(
        self,
        lo: Expr,
        hi: Expr,
        lo_closed: Bool = True,
        hi_closed: Bool = True,
    ) raises -> Formula:
        """Build an interval membership formula `lo <= self <= hi` (or strict endpoints)."""
        var lo_f = (self >= lo) if lo_closed else (self > lo)
        var hi_f = (self <= hi) if hi_closed else (self < hi)
        return lo_f & hi_f

    def between(
        self,
        lo: Int,
        hi: Int,
        lo_closed: Bool = True,
        hi_closed: Bool = True,
    ) raises -> Formula:
        """Build an interval membership formula with exact `Int` endpoints."""
        return self.between(self._from_int(lo), self._from_int(hi), lo_closed, hi_closed)

    def between(
        self,
        lo: Rational,
        hi: Rational,
        lo_closed: Bool = True,
        hi_closed: Bool = True,
    ) raises -> Formula:
        """Build an interval membership formula with exact `apn_mojo.Rational` endpoints."""
        return self.between(self._from_rational(lo), self._from_rational(hi), lo_closed, hi_closed)

    def between(
        self,
        lo: String,
        hi: String,
        lo_closed: Bool = True,
        hi_closed: Bool = True,
    ) raises -> Formula:
        """Build an interval membership formula with exact decimal/fraction string endpoints (e.g. `x.between(".1", ".5")`)."""
        return self.between(
            self._from_rational(_parse_exact_rational(lo)),
            self._from_rational(_parse_exact_rational(hi)),
            lo_closed,
            hi_closed,
        )


struct Formula(Copyable, ImplicitlyCopyable, Movable, Writable):
    """First-order real-inequality formula built from `Expr` comparisons and Boolean connectives."""

    var _owner: ArcPointer[_ContextOwner]
    var _fid: Int

    def __init__(out self, owner: ArcPointer[_ContextOwner], fid: Int):
        """Wrap an internal formula node owned by `owner`."""
        self._owner = owner
        self._fid = fid

    def __init__(out self, *, copy: Self):
        """Copy-construct a `Formula` handle."""
        self._owner = copy._owner
        self._fid = copy._fid

    def ctx(self) -> Context:
        """Return the `Context` owning this formula."""
        return Context(self._owner)

    def _check_same_ctx(self, other: Formula) raises:
        if not _same_owner(self._owner, other._owner):
            raise Error("metitarski: cannot combine Formula values from different Contexts")

    def write_to(self, mut writer: Some[Writer]):
        """Format this formula into human-readable infix notation."""
        writer.write(_format_formula(self._owner[].arena, self._owner[].fnodes, self._fid))

    def __invert__(self) -> Formula:
        """Logical negation `~self`."""
        var dummy = Literal(False, 0)
        var fid = self._owner[].push_fnode(_FM_NOT, self._fid, -1, dummy)
        return Formula(self._owner, fid)

    def __and__(self, other: Formula) raises -> Formula:
        """Logical conjunction `self & other`."""
        self._check_same_ctx(other)
        var dummy = Literal(False, 0)
        var fid = self._owner[].push_fnode(_FM_AND, self._fid, other._fid, dummy)
        return Formula(self._owner, fid)

    def __or__(self, other: Formula) raises -> Formula:
        """Logical disjunction `self | other`."""
        self._check_same_ctx(other)
        var dummy = Literal(False, 0)
        var fid = self._owner[].push_fnode(_FM_OR, self._fid, other._fid, dummy)
        return Formula(self._owner, fid)

    def to_clauses(self, negate: Bool = True) raises -> List[List[Literal]]:
        """Lower this formula (or its negation when `negate=True`) into CNF clauses."""
        return _formula_to_cnf(self._owner[].fnodes, self._fid, negate)


# ---------------------------------------------------------------------------
# Variables, user functions, axioms, constants, and logical combinators
# ---------------------------------------------------------------------------


def Real(name: String, ctx: Context) -> Expr:
    """Create (or look up) a universally quantified real variable named `name`."""
    return ctx.real(name)


def Reals(names: String, ctx: Context) -> List[Expr]:
    """Create whitespace-separated universally quantified real variables (e.g. `Reals("x y z", ctx)`)."""
    var parts = _split_names(names)
    var out = List[Expr](capacity=len(parts))
    for i in range(len(parts)):
        out.append(ctx.real(parts[i]))
    return out^


def ExistsReal(name: String, ctx: Context) -> Expr:
    """Create (or look up) an existentially quantified real variable named `name`."""
    return ctx.exists_real(name)


def AxiomVar(name: String, ctx: Context) -> Expr:
    """Create (or look up) a universally quantified variable `name` for use in user-defined axioms."""
    return ctx.axiom_var(name)


def AxiomVars(names: String, ctx: Context) -> List[Expr]:
    """Create whitespace-separated universally quantified axiom variables (e.g. `AxiomVars("u v", ctx)`)."""
    var parts = _split_names(names)
    var out = List[Expr](capacity=len(parts))
    for i in range(len(parts)):
        out.append(ctx.axiom_var(parts[i]))
    return out^


def Function(name: String, ctx: Context) -> Func:
    """Declare a callable user-defined function symbol `name` in `ctx`."""
    return ctx.function(name)


def Axiom(name: String, formula: Formula) raises -> List[AxiomDef]:
    """Compile a positive `Formula` (over `AxiomVar` variables, e.g. `Eq(f(u), ...)` or a Horn clause) into `AxiomDef` clauses named `name`."""
    var cnf = formula.to_clauses(negate=False)
    var out = List[AxiomDef](capacity=len(cnf))
    for i in range(len(cnf)):
        var ax_name = name if len(cnf) == 1 else String(name, "_", i)
        out.append(AxiomDef(ax_name, cnf[i].copy()))
    return out^


def LowerBoundAxiom(
    name: String,
    fn_expr: Expr,
    bound: Expr,
    cond: List[Formula] = List[Formula](),
) raises -> List[AxiomDef]:
    """Build MetiTarski Horn lower-bound axioms `cond => (bound <= fn_expr)` (both `<=` and `<` forms)."""
    fn_expr._check_same_ctx(bound)
    var y = fn_expr.ctx().axiom_var("__MT_BOUND_Y")
    var f_le = Implies(y <= bound, y <= fn_expr)
    var f_lt = Implies(y < bound, y < fn_expr)
    if len(cond) > 0:
        var guard = And(cond)
        f_le = Implies(guard, f_le)
        f_lt = Implies(guard, f_lt)
    var out = Axiom(String(name, "_le"), f_le)
    var lt_defs = Axiom(String(name, "_lt"), f_lt)
    for i in range(len(lt_defs)):
        out.append(lt_defs[i].copy())
    return out^


def UpperBoundAxiom(
    name: String,
    fn_expr: Expr,
    bound: Expr,
    cond: List[Formula] = List[Formula](),
) raises -> List[AxiomDef]:
    """Build MetiTarski Horn upper-bound axioms `cond => (fn_expr <= bound)` (both `<=` and `<` forms)."""
    fn_expr._check_same_ctx(bound)
    var y = fn_expr.ctx().axiom_var("__MT_BOUND_Y")
    var f_le = Implies(bound <= y, fn_expr <= y)
    var f_lt = Implies(bound < y, fn_expr < y)
    if len(cond) > 0:
        var guard = And(cond)
        f_le = Implies(guard, f_le)
        f_lt = Implies(guard, f_lt)
    var out = Axiom(String(name, "_le"), f_le)
    var lt_defs = Axiom(String(name, "_lt"), f_lt)
    for i in range(len(lt_defs)):
        out.append(lt_defs[i].copy())
    return out^


def RealVal(n: Int, ctx: Context) raises -> Expr:
    """Create an exact integer constant expression in `ctx`."""
    return ctx.val(n)


def RealVal(n: Integer, ctx: Context) -> Expr:
    """Create an exact arbitrary-precision `apn_mojo.Integer` constant expression in `ctx`."""
    return ctx.val(n)


def RealVal(r: Rational, ctx: Context) -> Expr:
    """Create an exact `apn_mojo.Rational` constant expression in `ctx`."""
    return ctx.val(r)


def RealVal(text: String, ctx: Context) raises -> Expr:
    """Create an exact rational constant from a decimal, scientific, or fraction string (e.g. `"3.15"`, `"22/7"`)."""
    return ctx.val(text)


def RatVal(num: Int, den: Int, ctx: Context) raises -> Expr:
    """Create an exact rational fraction expression `num / den` in `ctx`."""
    return ctx.rat(num, den)


def pi(ctx: Context) -> Expr:
    """Return the symbolic real constant `pi` in `ctx`."""
    return ctx.pi()


def Not(f: Formula) -> Formula:
    """Logical negation of `f`."""
    return ~f


def And(*items: Formula) raises -> Formula:
    """Logical conjunction of one or more positional `Formula` arguments (`And(a, b, c, ...)`)."""
    if len(items) == 0:
        raise Error("metitarski: And() requires at least one Formula")
    var acc = items[0]
    for i in range(1, len(items)):
        acc = acc & items[i]
    return acc


def And(items: List[Formula]) raises -> Formula:
    """Logical conjunction of a non-empty list of formulas."""
    if len(items) == 0:
        raise Error("metitarski: And() requires at least one Formula")
    var acc = items[0]
    for i in range(1, len(items)):
        acc = acc & items[i]
    return acc


def Or(*items: Formula) raises -> Formula:
    """Logical disjunction of one or more positional `Formula` arguments (`Or(a, b, c, ...)`)."""
    if len(items) == 0:
        raise Error("metitarski: Or() requires at least one Formula")
    var acc = items[0]
    for i in range(1, len(items)):
        acc = acc | items[i]
    return acc


def Or(items: List[Formula]) raises -> Formula:
    """Logical disjunction of a non-empty list of formulas."""
    if len(items) == 0:
        raise Error("metitarski: Or() requires at least one Formula")
    var acc = items[0]
    for i in range(1, len(items)):
        acc = acc | items[i]
    return acc


def Implies(premise: Formula, conclusion: Formula) raises -> Formula:
    """Logical implication `premise => conclusion`."""
    premise._check_same_ctx(conclusion)
    var dummy = Literal(False, 0)
    var fid = premise._owner[].push_fnode(_FM_IMP, premise._fid, conclusion._fid, dummy)
    return Formula(premise._owner, fid)


def Iff(lhs: Formula, rhs: Formula) raises -> Formula:
    """Logical biconditional `lhs <=> rhs`."""
    lhs._check_same_ctx(rhs)
    var dummy = Literal(False, 0)
    var fid = lhs._owner[].push_fnode(_FM_IFF, lhs._fid, rhs._fid, dummy)
    return Formula(lhs._owner, fid)


def Eq(lhs: Expr, rhs: Expr) raises -> Formula:
    """Logical equality formula `lhs = rhs`."""
    return lhs.eq(rhs)


def Eq(lhs: Expr, rhs: Int) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `Int` literal."""
    return lhs.eq(rhs)


def Eq(lhs: Int, rhs: Expr) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `Int` literal on the left."""
    return rhs._from_int(lhs).eq(rhs)


def Eq(lhs: Expr, rhs: Integer) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `apn_mojo.Integer`."""
    return lhs.eq(rhs)


def Eq(lhs: Integer, rhs: Expr) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `apn_mojo.Integer` on the left."""
    return rhs._from_integer(lhs).eq(rhs)


def Eq(lhs: Expr, rhs: Rational) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `apn_mojo.Rational`."""
    return lhs.eq(rhs)


def Eq(lhs: Rational, rhs: Expr) raises -> Formula:
    """Logical equality formula `lhs = rhs` with an `apn_mojo.Rational` on the left."""
    return rhs._from_rational(lhs).eq(rhs)


def Ne(lhs: Expr, rhs: Expr) raises -> Formula:
    """Logical disequality formula `lhs != rhs`."""
    return lhs.ne(rhs)


def Ne(lhs: Expr, rhs: Int) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `Int` literal."""
    return lhs.ne(rhs)


def Ne(lhs: Int, rhs: Expr) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `Int` literal on the left."""
    return rhs._from_int(lhs).ne(rhs)


def Ne(lhs: Expr, rhs: Integer) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `apn_mojo.Integer`."""
    return lhs.ne(rhs)


def Ne(lhs: Integer, rhs: Expr) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `apn_mojo.Integer` on the left."""
    return rhs._from_integer(lhs).ne(rhs)


def Ne(lhs: Expr, rhs: Rational) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `apn_mojo.Rational`."""
    return lhs.ne(rhs)


def Ne(lhs: Rational, rhs: Expr) raises -> Formula:
    """Logical disequality formula `lhs != rhs` with an `apn_mojo.Rational` on the left."""
    return rhs._from_rational(lhs).ne(rhs)


def Le(lhs: Expr, rhs: Expr) raises -> Formula:
    """Inequality `lhs <= rhs`."""
    return lhs <= rhs


def Le(lhs: Expr, rhs: Int) raises -> Formula:
    """Inequality `lhs <= rhs` with an `Int` literal."""
    return lhs <= rhs


def Le(lhs: Int, rhs: Expr) raises -> Formula:
    """Inequality `lhs <= rhs` with an `Int` literal on the left (symmetric helper for Mojo's non-reflected `<=`)."""
    return rhs >= lhs


def Le(lhs: Expr, rhs: Rational) raises -> Formula:
    """Inequality `lhs <= rhs` with an `apn_mojo.Rational`."""
    return lhs <= rhs


def Le(lhs: Rational, rhs: Expr) raises -> Formula:
    """Inequality `lhs <= rhs` with an `apn_mojo.Rational` on the left."""
    return rhs >= lhs


def Lt(lhs: Expr, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs < rhs`."""
    return lhs < rhs


def Lt(lhs: Expr, rhs: Int) raises -> Formula:
    """Strict inequality `lhs < rhs` with an `Int` literal."""
    return lhs < rhs


def Lt(lhs: Int, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs < rhs` with an `Int` literal on the left."""
    return rhs > lhs


def Lt(lhs: Expr, rhs: Rational) raises -> Formula:
    """Strict inequality `lhs < rhs` with an `apn_mojo.Rational`."""
    return lhs < rhs


def Lt(lhs: Rational, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs < rhs` with an `apn_mojo.Rational` on the left."""
    return rhs > lhs


def Ge(lhs: Expr, rhs: Expr) raises -> Formula:
    """Inequality `lhs >= rhs`."""
    return lhs >= rhs


def Ge(lhs: Expr, rhs: Int) raises -> Formula:
    """Inequality `lhs >= rhs` with an `Int` literal."""
    return lhs >= rhs


def Ge(lhs: Int, rhs: Expr) raises -> Formula:
    """Inequality `lhs >= rhs` with an `Int` literal on the left."""
    return rhs <= lhs


def Ge(lhs: Expr, rhs: Rational) raises -> Formula:
    """Inequality `lhs >= rhs` with an `apn_mojo.Rational`."""
    return lhs >= rhs


def Ge(lhs: Rational, rhs: Expr) raises -> Formula:
    """Inequality `lhs >= rhs` with an `apn_mojo.Rational` on the left."""
    return rhs <= lhs


def Gt(lhs: Expr, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs > rhs`."""
    return lhs > rhs


def Gt(lhs: Expr, rhs: Int) raises -> Formula:
    """Strict inequality `lhs > rhs` with an `Int` literal."""
    return lhs > rhs


def Gt(lhs: Int, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs > rhs` with an `Int` literal on the left."""
    return rhs < lhs


def Gt(lhs: Expr, rhs: Rational) raises -> Formula:
    """Strict inequality `lhs > rhs` with an `apn_mojo.Rational`."""
    return lhs > rhs


def Gt(lhs: Rational, rhs: Expr) raises -> Formula:
    """Strict inequality `lhs > rhs` with an `apn_mojo.Rational` on the left."""
    return rhs < lhs


# ---------------------------------------------------------------------------
# Special functions
# ---------------------------------------------------------------------------


def _mk_unary_expr(sym: SymId, x: Expr) -> Expr:
    return Expr(x._owner, x._owner[].arena.mk_unary(sym, x._tid))


def exp(x: Expr) -> Expr:
    """Exponential function `exp(x)`."""
    return _mk_unary_expr(SYM_EXP, x)


def ln(x: Expr) -> Expr:
    """Natural logarithm `ln(x)`."""
    return _mk_unary_expr(SYM_LN, x)


def log(x: Expr) -> Expr:
    """Base-10 logarithm `log(x)` (as in MetiTarski 2.4; use `ln(x)` for natural log)."""
    return _mk_unary_expr(SYM_LOG, x)


def sin(x: Expr) -> Expr:
    """Sine `sin(x)`."""
    return _mk_unary_expr(SYM_SIN, x)


def cos(x: Expr) -> Expr:
    """Cosine `cos(x)`."""
    return _mk_unary_expr(SYM_COS, x)


def tan(x: Expr) -> Expr:
    """Tangent `tan(x)`."""
    return _mk_unary_expr(SYM_TAN, x)


def arcsin(x: Expr) -> Expr:
    """Inverse sine `arcsin(x)`."""
    return _mk_unary_expr(SYM_ARCSIN, x)


def arccos(x: Expr) -> Expr:
    """Inverse cosine `arccos(x)`."""
    return _mk_unary_expr(SYM_ARCCOS, x)


def arctan(x: Expr) -> Expr:
    """Inverse tangent `arctan(x)`."""
    return _mk_unary_expr(SYM_ARCTAN, x)


def sinh(x: Expr) -> Expr:
    """Hyperbolic sine `sinh(x)`."""
    return _mk_unary_expr(SYM_SINH, x)


def cosh(x: Expr) -> Expr:
    """Hyperbolic cosine `cosh(x)`."""
    return _mk_unary_expr(SYM_COSH, x)


def tanh(x: Expr) -> Expr:
    """Hyperbolic tangent `tanh(x)`."""
    return _mk_unary_expr(SYM_TANH, x)


def sqrt(x: Expr) -> Expr:
    """Square root `sqrt(x)`."""
    return _mk_unary_expr(SYM_SQRT, x)


def cbrt(x: Expr) -> Expr:
    """Cube root `cbrt(x)`."""
    return _mk_unary_expr(SYM_CBRT, x)


def nthrt(n: Expr, x: Expr) raises -> Expr:
    """Principal `n`-th root `nthrt(n, x)`."""
    return n._mk_bin(SYM_NTHRT, x)


def nthrt(n: Int, x: Expr) raises -> Expr:
    """Principal `n`-th root `nthrt(n, x)` with an integer root degree `n`."""
    return x._from_int(n)._mk_bin(SYM_NTHRT, x)


def Abs(x: Expr) -> Expr:
    """Absolute value `abs(x)` (capitalized to avoid shadowing Mojo's built-in `abs`)."""
    return _mk_unary_expr(SYM_ABS, x)


def Min(a: Expr, b: Expr) raises -> Expr:
    """Minimum `min(a, b)` (capitalized to avoid shadowing Mojo's built-in `min`)."""
    return a._mk_bin(SYM_MIN, b)


def Min(a: Expr, b: Int) raises -> Expr:
    """Minimum `min(a, b)` against an `Int` literal."""
    return a._mk_bin(SYM_MIN, a._from_int(b))


def Min(a: Int, b: Expr) raises -> Expr:
    """Minimum `min(a, b)` with an `Int` literal on the left."""
    return b._from_int(a)._mk_bin(SYM_MIN, b)


def Min(a: Expr, b: Integer) raises -> Expr:
    """Minimum `min(a, b)` against an `apn_mojo.Integer`."""
    return a._mk_bin(SYM_MIN, a._from_integer(b))


def Min(a: Integer, b: Expr) raises -> Expr:
    """Minimum `min(a, b)` with an `apn_mojo.Integer` on the left."""
    return b._from_integer(a)._mk_bin(SYM_MIN, b)


def Min(a: Expr, b: Rational) raises -> Expr:
    """Minimum `min(a, b)` against an `apn_mojo.Rational`."""
    return a._mk_bin(SYM_MIN, a._from_rational(b))


def Min(a: Rational, b: Expr) raises -> Expr:
    """Minimum `min(a, b)` with an `apn_mojo.Rational` on the left."""
    return b._from_rational(a)._mk_bin(SYM_MIN, b)


def Max(a: Expr, b: Expr) raises -> Expr:
    """Maximum `max(a, b)` (capitalized to avoid shadowing Mojo's built-in `max`)."""
    return a._mk_bin(SYM_MAX, b)


def Max(a: Expr, b: Int) raises -> Expr:
    """Maximum `max(a, b)` against an `Int` literal."""
    return a._mk_bin(SYM_MAX, a._from_int(b))


def Max(a: Int, b: Expr) raises -> Expr:
    """Maximum `max(a, b)` with an `Int` literal on the left."""
    return b._from_int(a)._mk_bin(SYM_MAX, b)


def Max(a: Expr, b: Integer) raises -> Expr:
    """Maximum `max(a, b)` against an `apn_mojo.Integer`."""
    return a._mk_bin(SYM_MAX, a._from_integer(b))


def Max(a: Integer, b: Expr) raises -> Expr:
    """Maximum `max(a, b)` with an `apn_mojo.Integer` on the left."""
    return b._from_integer(a)._mk_bin(SYM_MAX, b)


def Max(a: Expr, b: Rational) raises -> Expr:
    """Maximum `max(a, b)` against an `apn_mojo.Rational`."""
    return a._mk_bin(SYM_MAX, a._from_rational(b))


def Max(a: Rational, b: Expr) raises -> Expr:
    """Maximum `max(a, b)` with an `apn_mojo.Rational` on the left."""
    return b._from_rational(a)._mk_bin(SYM_MAX, b)


# ---------------------------------------------------------------------------
# High-level proving, RCF satisfiability, counterexamples, proof formatting, and `Solver`
# ---------------------------------------------------------------------------


def build_goal_clauses(
    claim: Formula,
    assume: List[Formula] = List[Formula](),
) raises -> List[List[Literal]]:
    """Lower positive `assume` hypotheses and negated `claim` into CNF clauses ready for `Prover` or `MetiTarskiEngine`."""
    var clauses = List[List[Literal]]()
    for i in range(len(assume)):
        claim._check_same_ctx(assume[i])
        var hyp_cnf = assume[i].to_clauses(negate=False)
        for j in range(len(hyp_cnf)):
            clauses.append(hyp_cnf[j].copy())
    var neg_claim = claim.to_clauses(negate=True)
    for j in range(len(neg_claim)):
        clauses.append(neg_claim[j].copy())
    return clauses^


def _formulas_to_positive_clauses(formulas: List[Formula]) raises -> List[List[Literal]]:
    var clauses = List[List[Literal]]()
    for i in range(len(formulas)):
        if i > 0:
            formulas[0]._check_same_ctx(formulas[i])
        var cnf = formulas[i].to_clauses(negate=False)
        for j in range(len(cnf)):
            clauses.append(cnf[j].copy())
    return clauses^


def check_sat(mut rcf: RCFEngine, formulas: List[Formula]) raises -> UInt8:
    """Check algebraic satisfiability of a conjunction of `Formula` constraints using an existing `RCFEngine`.

    Returns `RCF_SAT`, `RCF_UNSAT`, or `RCF_UNKNOWN` while preserving `rcf`'s `ModelHistory`, caches, and stats.
    """
    if len(formulas) == 0:
        raise Error("metitarski: check_sat() requires at least one Formula")
    var clauses = _formulas_to_positive_clauses(formulas)
    return rcf.check_sat(formulas[0]._owner[].arena, clauses)


def check_sat(formulas: List[Formula]) raises -> UInt8:
    """Check algebraic satisfiability of a conjunction of `Formula` constraints with a fresh `RCFEngine`."""
    var rcf = RCFEngine()
    return check_sat(rcf, formulas)


def refute(
    claim: Formula,
    assume: List[Formula] = List[Formula](),
    max_samples: Int = 256,
) raises -> Optional[Dict[String, Float64]]:
    """Search for a concrete numerical counterexample refuting `claim` under `assume`.

    Returns `Some(assignment)` mapping each declared variable name (e.g. `"x"`) to a
    strict counterexample value, or `None` if no counterexample was found within `max_samples`.
    """
    var clauses = build_goal_clauses(claim, assume)
    ref owner = claim._owner[]
    var raw_opt = preflight_refute(owner.arena, clauses, max_samples=max_samples)
    if case .Some(raw) = raw_opt:
        var out = Dict[String, Float64]()
        for entry in raw.items():
            var sid = entry.key
            var uname_opt = owner.sym_to_user_name.get(sid)
            var name = uname_opt.or_else(owner.arena.sym_names[Int(sid)])
            out[name] = entry.value
        return out^
    return None


def format_proof(ctx: Context, res: ProveResult) -> String:
    """Format the extracted refutation proof cone of `res` as a human-readable multi-line string."""
    if not res.is_proved():
        return String("<not proved: status=", Int(res.status), ">")
    var cone = res.proof.extract_cone(res.proof_root)
    if len(cone) == 0:
        return "<empty proof>"
    ref arena = ctx._owner[].arena
    var out = String()
    for i in range(len(cone)):
        ref st = cone[i]
        if i > 0:
            out += "\n"
        var cl = Clause(0, st.conclusion.copy())
        out += String("[", Int(st.id), "] ", _rule_name(st.rule))
        if st.note.byte_length() > 0:
            out += String("(", st.note, ")")
        if len(st.parents) > 0:
            out += " from ["
            for p in range(len(st.parents)):
                if p > 0:
                    out += ", "
                out += String(Int(st.parents[p]))
            out += "]"
        out += String(" : ", cl.format(arena))
    return out^


struct Solver(Copyable, Movable):
    """Stateful assumption- and axiom-stack prover (`assume`/`add`, `add_axiom`, `push`, `pop`, `prove`, `check_sat`, `refute`).

    Accumulates hypotheses with `assume(...)` (or `add(...)`) and optional
    universally quantified axioms with `add_axiom(...)`, supports scoped
    `push()`/`pop()` frames, and proves, refutes, or checks satisfiability
    against the active context without mutating earlier frames.
    """

    var _ctx: Context
    var _config: ProverConfig
    var _assumptions: List[Formula]
    var _axioms: List[AxiomDef]
    var _scopes: List[Int]
    var _axiom_scopes: List[Int]

    def __init__(out self, ctx: Context, config: ProverConfig = ProverConfig()):
        """Create a stateful `Solver` tied to `ctx` with optional `ProverConfig`."""
        self._ctx = ctx
        self._config = config.copy()
        self._assumptions = List[Formula]()
        self._axioms = List[AxiomDef]()
        self._scopes = List[Int]()
        self._axiom_scopes = List[Int]()

    def __init__(out self, *, copy: Self):
        """Copy-construct a `Solver` including its current assumption and axiom stacks."""
        self._ctx = copy._ctx
        self._config = copy._config.copy()
        self._assumptions = copy._assumptions.copy()
        self._axioms = copy._axioms.copy()
        self._scopes = copy._scopes.copy()
        self._axiom_scopes = copy._axiom_scopes.copy()

    def ctx(self) -> Context:
        """Return the `Context` bound to this solver."""
        return self._ctx

    def assume(mut self, hyp: Formula) raises:
        """Add a hypothesis `hyp` to the active assumption list."""
        if not _same_owner(self._ctx._owner, hyp._owner):
            raise Error("metitarski: Solver.assume() formula belongs to a different Context")
        self._assumptions.append(hyp)

    def add(mut self, hyp: Formula) raises:
        """Alias for `assume(hyp)`."""
        self.assume(hyp)

    def add_axiom(mut self, name: String, formula: Formula) raises:
        """Add a universally quantified user axiom (built with `AxiomVar` variables) to this solver."""
        if not _same_owner(self._ctx._owner, formula._owner):
            raise Error("metitarski: Solver.add_axiom() formula belongs to a different Context")
        var defs = Axiom(name, formula)
        for i in range(len(defs)):
            self._axioms.append(defs[i].copy())

    def add_axioms(mut self, axioms: List[AxiomDef]):
        """Append pre-built `AxiomDef` clauses to this solver."""
        for i in range(len(axioms)):
            self._axioms.append(axioms[i].copy())

    def add_lower_bound(
        mut self,
        name: String,
        fn_expr: Expr,
        bound: Expr,
        cond: List[Formula] = List[Formula](),
    ) raises:
        """Add a Horn lower-bound axiom `cond => (bound <= fn_expr)` (both `<=` and `<` forms) to this solver."""
        if not _same_owner(self._ctx._owner, fn_expr._owner):
            raise Error("metitarski: Solver.add_lower_bound() expression belongs to a different Context")
        self.add_axioms(LowerBoundAxiom(name, fn_expr, bound, cond))

    def add_upper_bound(
        mut self,
        name: String,
        fn_expr: Expr,
        bound: Expr,
        cond: List[Formula] = List[Formula](),
    ) raises:
        """Add a Horn upper-bound axiom `cond => (fn_expr <= bound)` (both `<=` and `<` forms) to this solver."""
        if not _same_owner(self._ctx._owner, fn_expr._owner):
            raise Error("metitarski: Solver.add_upper_bound() expression belongs to a different Context")
        self.add_axioms(UpperBoundAxiom(name, fn_expr, bound, cond))

    def push(mut self):
        """Save the current assumption and axiom stack depths for a subsequent `pop()`."""
        self._scopes.append(len(self._assumptions))
        self._axiom_scopes.append(len(self._axioms))

    def pop(mut self) raises:
        """Restore assumptions and axioms to the most recent `push()` frame."""
        if len(self._scopes) == 0:
            raise Error("metitarski: Solver.pop() called with no matching push()")
        var target = self._scopes.pop()
        while len(self._assumptions) > target:
            _ = self._assumptions.pop()
        var ax_target = self._axiom_scopes.pop()
        while len(self._axioms) > ax_target:
            _ = self._axioms.pop()

    def reset(mut self):
        """Clear all assumptions, user axioms, and saved scope frames."""
        self._assumptions.clear()
        self._axioms.clear()
        self._scopes.clear()
        self._axiom_scopes.clear()

    def num_assumptions(self) -> Int:
        """Return the number of currently active assumptions."""
        return len(self._assumptions)

    def num_axioms(self) -> Int:
        """Return the number of currently active user axiom clauses."""
        return len(self._axioms)

    def assumptions(self) -> List[Formula]:
        """Return a copy of the currently active assumptions."""
        return self._assumptions.copy()

    def axioms(self) -> List[AxiomDef]:
        """Return a copy of the currently active user axiom clauses."""
        return self._axioms.copy()

    def to_clauses(self, claim: Formula) raises -> List[List[Literal]]:
        """Build the negated-conjecture CNF clauses combining all active assumptions with `~claim`."""
        if not _same_owner(self._ctx._owner, claim._owner):
            raise Error("metitarski: Solver claim belongs to a different Context")
        return build_goal_clauses(claim, self._assumptions)

    def check_sat(self, mut rcf: RCFEngine) raises -> UInt8:
        """Check algebraic satisfiability of the solver's active assumptions using `rcf`."""
        return check_sat(rcf, self._assumptions)

    def check_sat(self) raises -> UInt8:
        """Check algebraic satisfiability of the solver's active assumptions with a fresh `RCFEngine`."""
        return check_sat(self._assumptions)

    def refute(self, claim: Formula, max_samples: Int = 256) raises -> Optional[Dict[String, Float64]]:
        """Search for a numerical counterexample refuting `claim` under all active assumptions."""
        if not _same_owner(self._ctx._owner, claim._owner):
            raise Error("metitarski: Solver.refute() claim belongs to a different Context")
        return refute(claim, assume=self._assumptions, max_samples=max_samples)

    def prove(self, claim: Formula, staged: Bool = False) raises -> ProveResult:
        """Prove `claim` under all active assumptions and user axioms using this solver's `ProverConfig`."""
        if not _same_owner(self._ctx._owner, claim._owner):
            raise Error("metitarski: Solver.prove() claim belongs to a different Context")
        return prove(
            claim,
            assume=self._assumptions,
            axioms=self._axioms,
            config=self._config,
            staged=staged,
        )

    def prove_staged(self, claim: Formula) raises -> ProveResult:
        """Prove `claim` under all active assumptions and user axioms using two-stage Tier-0/Tier-1 search."""
        return self.prove(claim, staged=True)


def prove(
    claim: Formula,
    assume: List[Formula] = List[Formula](),
    axioms: List[AxiomDef] = List[AxiomDef](),
    config: ProverConfig = ProverConfig(),
    staged: Bool = False,
) raises -> ProveResult:
    """Prove a universally quantified real inequality `claim` under optional `assume` hypotheses and `axioms`.

    Negates `claim` (and asserts each hypothesis in `assume` positively),
    auto-includes the required special-function bound axioms plus any user
    `axioms`, and runs either single-pass `Prover.prove` (default) or two-stage
    Tier-0/Tier-1 search (`staged=True`).
    """
    var clauses = build_goal_clauses(claim, assume)

    if staged:
        var s0 = config.max_given if config.max_given < 80 else 80
        if len(axioms) == 0:
            return prove_staged(
                claim._owner[].arena,
                clauses,
                stage0_given=s0,
                stage1_given=config.max_given,
                rcf_tlimit_ms=config.rcf_tlimit_ms,
            )
        var p0 = Prover(
            ProverConfig(
                max_given=s0,
                max_clauses=2000,
                rcf_rlimit=80_000,
                rcf_tlimit_ms=config.rcf_tlimit_ms,
                axiom_tier=0,
                max_split_depth=6,
                use_splitting=True,
                use_preflight_refute=True,
            )
        )
        var r0 = p0.prove(claim._owner[].arena, clauses, extra_axioms=axioms)
        if r0.is_proved() or r0.is_counterexample():
            return r0^
        var p1 = Prover(
            ProverConfig(
                max_given=config.max_given,
                max_clauses=4500,
                rcf_rlimit=150_000,
                rcf_tlimit_ms=config.rcf_tlimit_ms * 2,
                axiom_tier=1,
                max_split_depth=12,
                use_splitting=True,
                use_preflight_refute=False,
            )
        )
        return p1.prove(claim._owner[].arena, clauses, extra_axioms=axioms)
    var prover = Prover(config)
    return prover.prove(claim._owner[].arena, clauses, extra_axioms=axioms)
