"""Shared iterative formula AST (`FNode`), NNF+CNF lowering (`formula_to_cnf`),
exact rational string parsing (`parse_exact_rational`), and exact `Rational -> Float64` conversion.

Used by `api.mojo`, `tptp.mojo`, `smt2.mojo`, `refute.mojo`, and `univar_cad.mojo`
so formula lowering and numeric parsing live in one place.
"""

from std.math import isnan, isinf
from apn_mojo import Integer, Rational
from .term import (
    SymId,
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

    def __init__(
        out self,
        name: String,
        var goal_clauses: List[List[Literal]],
        var axioms: List[AxiomDef],
        has_explicit_axioms: Bool,
        var warnings: List[String] = List[String](),
    ):
        self.name = name
        self.goal_clauses = goal_clauses^
        self.axioms = axioms^
        self.has_explicit_axioms = has_explicit_axioms
        self.warnings = warnings^

    def __init__(out self, *, copy: Self):
        self.name = copy.name
        self.goal_clauses = copy.goal_clauses.copy()
        self.axioms = copy.axioms.copy()
        self.has_explicit_axioms = copy.has_explicit_axioms
        self.warnings = copy.warnings.copy()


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


comptime FM_LIT: UInt8 = 0
comptime FM_NOT: UInt8 = 1
comptime FM_AND: UInt8 = 2
comptime FM_OR: UInt8 = 3
comptime FM_IMP: UInt8 = 4
comptime FM_IFF: UInt8 = 5
comptime FM_TRUE: UInt8 = 6
comptime FM_FALSE: UInt8 = 7


@fieldwise_init
struct FNode(Copyable, Movable):
    """Node in an iterative first-order propositional formula arena."""

    var kind: UInt8
    var left: Int
    var right: Int
    var lit: Literal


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
) raises:
    if len(out) + len(a) * len(b) > max_clauses:
        raise Error("metitarski: formula CNF expansion exceeded clause limit")
    for i in range(len(a)):
        for j in range(len(b)):
            var cl = a[i].copy()
            for k in range(len(b[j])):
                cl.append(b[j][k])
            out.append(cl^)


def formula_to_cnf(
    nodes: List[FNode],
    root: Int,
    negate_root: Bool,
    max_clauses: Int = 512,
) raises -> List[List[Literal]]:
    """Iterative NNF + distributive CNF lowering for `FNode` formula trees."""
    var work: List[Tuple[Int, Bool, Bool]] = [(root, negate_root, False)]
    var results = List[List[List[Literal]]]()

    while len(work) > 0:
        var item = work.pop()
        var nid = item[0]
        var neg = item[1]
        var combine = item[2]
        ref nd = nodes[nid]

        if nd.kind == FM_LIT:
            var l = nd.lit.negate() if neg else nd.lit
            var cl: List[Literal] = [l]
            var cnf = List[List[Literal]]()
            cnf.append(cl^)
            results.append(cnf^)
        elif nd.kind == FM_TRUE:
            var cnf = List[List[Literal]]()
            if neg:
                cnf.append(List[Literal]())
            results.append(cnf^)
        elif nd.kind == FM_FALSE:
            var cnf = List[List[Literal]]()
            if not neg:
                cnf.append(List[Literal]())
            results.append(cnf^)
        elif nd.kind == FM_NOT:
            work.append((nd.left, not neg, False))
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
                    var out = List[List[Literal]](capacity=len(left_cnf) * len(right_cnf))
                    _distribute_or(left_cnf, right_cnf, out, max_clauses)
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
                results.append(out^)
    return results.pop()
