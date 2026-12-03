"""Faithful iterative TPTP FOF/CNF/Axiom parser for MetiTarski 2.4 `.tptp` & `.ax` files.

Supports the full MetiTarski 2.4 TPTP dialect across all 885 problems and all 51 `.ax` files:
- `% ...` line comments and `/* ... */` block comments
- `include('Axioms/...').` file loading (deduplicated)
- `fof(name, conjecture|axiom, formula).` and `cnf(name, axiom|negated_conjecture, clause).`
- Quantifiers `! [X, Y] : F` and `? [X, Y] : F` (with polarity-aware Skolem vs free-variable binding)
- Connectives `~`, `&`, `|`, `=>`, `<=>`
- Comparisons `<=`, `<`, `>=`, `>`, `=`, `!=`
- MetiTarski interval membership `t : (= a, b =)`, `t : ( a, b )`, `t : (= a, b )`, `t : ( a, b =)`
- `lgen(R, A, B)` expansion into exact `<=` (`R=0`) and `<` (`R=1`) clauses
- Exact decimal/scientific rationals including leading-dot `.22`, `3.15`, `1e-5`, `2.5e+2`
- Arithmetic `+`, `-`, `*`, `/`, `^` with MetiTarski's precedence (`-X^2 == -(X^2)`)
"""

from std.collections import Dict
from apn_mojo import Integer, Rational
from .term import (
    TermArena, TermId, SymId,
    KIND_VAR, KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
)
from .clause import (
    Literal, MTProof, ProofId, NO_PROOF,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_DECISION,
    INF_SPLIT, INF_CASE_SPLIT, INF_SUBST, INF_RESOLVE, INF_REFL, INF_EQUALITY,
)
from .axioms import AxiomDef


# Token kinds.
comptime TOK_EOF: UInt8 = 0
comptime TOK_IDENT: UInt8 = 1
comptime TOK_NUM: UInt8 = 2
comptime TOK_STRING: UInt8 = 3
comptime TOK_LPAREN: UInt8 = 4
comptime TOK_RPAREN: UInt8 = 5
comptime TOK_LBRACK: UInt8 = 6
comptime TOK_RBRACK: UInt8 = 7
comptime TOK_COMMA: UInt8 = 8
comptime TOK_DOT: UInt8 = 9
comptime TOK_COLON: UInt8 = 10
comptime TOK_BANG: UInt8 = 11     # !
comptime TOK_QUEST: UInt8 = 12    # ?
comptime TOK_TILDE: UInt8 = 13    # ~
comptime TOK_AMP: UInt8 = 14      # &
comptime TOK_PIPE: UInt8 = 15     # |
comptime TOK_IMPLIES: UInt8 = 16  # =>
comptime TOK_IFF: UInt8 = 17      # <=>
comptime TOK_LE: UInt8 = 18       # <=
comptime TOK_LT: UInt8 = 19       # <
comptime TOK_GE: UInt8 = 20       # >=
comptime TOK_GT: UInt8 = 21       # >
comptime TOK_EQ: UInt8 = 22       # =
comptime TOK_NEQ: UInt8 = 23      # !=
comptime TOK_PLUS: UInt8 = 24     # +
comptime TOK_MINUS: UInt8 = 25    # -
comptime TOK_STAR: UInt8 = 26     # *
comptime TOK_SLASH: UInt8 = 27    # /
comptime TOK_CARET: UInt8 = 28    # ^


@fieldwise_init
struct _Token(Copyable, Movable):
    var kind: UInt8
    var text: String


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


def _is_alpha(c: UInt8) -> Bool:
    return (c >= UInt8(ord("a")) and c <= UInt8(ord("z"))) or (c >= UInt8(ord("A")) and c <= UInt8(ord("Z"))) or c == UInt8(ord("_"))


def _is_upper(c: UInt8) -> Bool:
    return c >= UInt8(ord("A")) and c <= UInt8(ord("Z"))


def _is_digit(c: UInt8) -> Bool:
    return c >= UInt8(ord("0")) and c <= UInt8(ord("9"))


def _is_alnum(c: UInt8) -> Bool:
    return _is_alpha(c) or _is_digit(c)


def _is_space(c: UInt8) -> Bool:
    return c == UInt8(ord(" ")) or c == UInt8(ord("\t")) or c == UInt8(ord("\n")) or c == UInt8(ord("\r"))


def _slice_str(bytes: Span[UInt8, _], start: Int, end: Int) -> String:
    var out = String()
    for i in range(start, end):
        out += chr(Int(bytes[i]))
    return out^


def _tokenize(src: String) raises -> List[_Token]:
    var toks = List[_Token]()
    var b = src.as_bytes()
    var n = len(b)
    var i = 0
    while i < n:
        var c = b[i]
        if _is_space(c):
            i += 1
            continue
        if c == UInt8(ord("%")):
            while i < n and b[i] != UInt8(ord("\n")):
                i += 1
            continue
        if c == UInt8(ord("/")) and i + 1 < n and b[i + 1] == UInt8(ord("*")):
            i += 2
            while i + 1 < n and not (b[i] == UInt8(ord("*")) and b[i + 1] == UInt8(ord("/"))):
                i += 1
            i += 2
            continue
        if c == UInt8(ord("'")):
            var start = i + 1
            i += 1
            while i < n and b[i] != UInt8(ord("'")):
                i += 1
            toks.append(_Token(TOK_STRING, _slice_str(b, start, i)))
            if i < n:
                i += 1
            continue
        # Number: digits OR leading `.digits`, optional `.digits`, optional `e/E [+-]? digits`
        if _is_digit(c) or (c == UInt8(ord(".")) and i + 1 < n and _is_digit(b[i + 1])):
            var start = i
            if c == UInt8(ord(".")):
                i += 1
                while i < n and _is_digit(b[i]):
                    i += 1
            else:
                while i < n and _is_digit(b[i]):
                    i += 1
                if i < n and b[i] == UInt8(ord(".")) and i + 1 < n and _is_digit(b[i + 1]):
                    i += 1
                    while i < n and _is_digit(b[i]):
                        i += 1
            if i < n and (b[i] == UInt8(ord("e")) or b[i] == UInt8(ord("E"))):
                var save = i
                i += 1
                if i < n and (b[i] == UInt8(ord("+")) or b[i] == UInt8(ord("-"))):
                    i += 1
                if i < n and _is_digit(b[i]):
                    while i < n and _is_digit(b[i]):
                        i += 1
                else:
                    i = save
            var raw = _slice_str(b, start, i)
            if raw.startswith("."):
                raw = String("0", raw)
            toks.append(_Token(TOK_NUM, raw^))
            continue
        if _is_alpha(c) or c == UInt8(ord("$")):
            var start = i
            i += 1
            while i < n and _is_alnum(b[i]):
                i += 1
            toks.append(_Token(TOK_IDENT, _slice_str(b, start, i)))
            continue
        if c == UInt8(ord("<")) and i + 2 < n and b[i + 1] == UInt8(ord("=")) and b[i + 2] == UInt8(ord(">")):
            toks.append(_Token(TOK_IFF, "<=>"))
            i += 3
            continue
        if c == UInt8(ord("=")) and i + 1 < n and b[i + 1] == UInt8(ord(">")):
            toks.append(_Token(TOK_IMPLIES, "=>"))
            i += 2
            continue
        if c == UInt8(ord("<")) and i + 1 < n and b[i + 1] == UInt8(ord("=")):
            toks.append(_Token(TOK_LE, "<="))
            i += 2
            continue
        if c == UInt8(ord(">")) and i + 1 < n and b[i + 1] == UInt8(ord("=")):
            toks.append(_Token(TOK_GE, ">="))
            i += 2
            continue
        if c == UInt8(ord("!")) and i + 1 < n and b[i + 1] == UInt8(ord("=")):
            toks.append(_Token(TOK_NEQ, "!="))
            i += 2
            continue
        if c == UInt8(ord("(")):
            toks.append(_Token(TOK_LPAREN, "("))
        elif c == UInt8(ord(")")):
            toks.append(_Token(TOK_RPAREN, ")"))
        elif c == UInt8(ord("[")):
            toks.append(_Token(TOK_LBRACK, "["))
        elif c == UInt8(ord("]")):
            toks.append(_Token(TOK_RBRACK, "]"))
        elif c == UInt8(ord(",")):
            toks.append(_Token(TOK_COMMA, ","))
        elif c == UInt8(ord(".")):
            toks.append(_Token(TOK_DOT, "."))
        elif c == UInt8(ord(":")):
            toks.append(_Token(TOK_COLON, ":"))
        elif c == UInt8(ord("!")):
            toks.append(_Token(TOK_BANG, "!"))
        elif c == UInt8(ord("?")):
            toks.append(_Token(TOK_QUEST, "?"))
        elif c == UInt8(ord("~")):
            toks.append(_Token(TOK_TILDE, "~"))
        elif c == UInt8(ord("&")):
            toks.append(_Token(TOK_AMP, "&"))
        elif c == UInt8(ord("|")):
            toks.append(_Token(TOK_PIPE, "|"))
        elif c == UInt8(ord("<")):
            toks.append(_Token(TOK_LT, "<"))
        elif c == UInt8(ord(">")):
            toks.append(_Token(TOK_GT, ">"))
        elif c == UInt8(ord("=")):
            toks.append(_Token(TOK_EQ, "="))
        elif c == UInt8(ord("+")):
            toks.append(_Token(TOK_PLUS, "+"))
        elif c == UInt8(ord("-")):
            toks.append(_Token(TOK_MINUS, "-"))
        elif c == UInt8(ord("*")):
            toks.append(_Token(TOK_STAR, "*"))
        elif c == UInt8(ord("/")):
            toks.append(_Token(TOK_SLASH, "/"))
        elif c == UInt8(ord("^")):
            toks.append(_Token(TOK_CARET, "^"))
        else:
            raise Error(String("TPTP lexer: unexpected character '", chr(Int(c)), "'"))
        i += 1
    toks.append(_Token(TOK_EOF, ""))
    return toks^


def _parse_rational(text: String) raises -> Rational:
    """Parse exact decimal/scientific string (e.g. `3.15`, `1e-5`) into `apn_mojo.Rational`."""
    var b = text.as_bytes()
    var n = len(b)
    var i = 0
    var int_digits = String()
    var frac_digits = 0
    var in_frac = False
    while i < n and b[i] != UInt8(ord("e")) and b[i] != UInt8(ord("E")):
        if b[i] == UInt8(ord(".")):
            in_frac = True
        else:
            int_digits += chr(Int(b[i]))
            if in_frac:
                frac_digits += 1
        i += 1
    var exp10 = -frac_digits
    if i < n and (b[i] == UInt8(ord("e")) or b[i] == UInt8(ord("E"))):
        i += 1
        var esign = 1
        if i < n and b[i] == UInt8(ord("-")):
            esign = -1
            i += 1
        elif i < n and b[i] == UInt8(ord("+")):
            i += 1
        var eval_exp = 0
        while i < n:
            eval_exp = eval_exp * 10 + Int(b[i] - UInt8(ord("0")))
            i += 1
        exp10 += esign * eval_exp

    var mantissa = Integer(int_digits)
    var ten = Integer(10)
    if exp10 >= 0:
        var p = Integer(1)
        for _ in range(exp10):
            p = p * ten
        return Rational(mantissa * p, Integer(1))
    else:
        var p = Integer(1)
        for _ in range(-exp10):
            p = p * ten
        return Rational(mantissa, p)


# Formula AST arena (flat, strictly iterative).
comptime FM_LIT: UInt8 = 0
comptime FM_NOT: UInt8 = 1
comptime FM_AND: UInt8 = 2
comptime FM_OR: UInt8 = 3
comptime FM_IMP: UInt8 = 4
comptime FM_IFF: UInt8 = 5
comptime FM_TRUE: UInt8 = 6
comptime FM_FALSE: UInt8 = 7


@fieldwise_init
struct _FNode(Copyable, Movable):
    var kind: UInt8
    var left: Int
    var right: Int
    var lit: Literal


def _lookup_fn_sym(name: String) -> Optional[SymId]:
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


# Operator markers for iterative shunting-yard term parser.
comptime TOP_ADD: UInt8 = 1
comptime TOP_SUB: UInt8 = 2
comptime TOP_MUL: UInt8 = 3
comptime TOP_DIV: UInt8 = 4
comptime TOP_NEG: UInt8 = 5    # unary minus (precedence 25, BELOW `^` = 30!)
comptime TOP_POW: UInt8 = 6    # `^` (precedence 30, right-assoc)
comptime TOP_LPAREN: UInt8 = 7
comptime TOP_CALL: UInt8 = 8


def _term_op_prec(op: UInt8) -> Int:
    if op == TOP_ADD or op == TOP_SUB:
        return 10
    if op == TOP_MUL or op == TOP_DIV:
        return 20
    if op == TOP_NEG:
        return 25
    if op == TOP_POW:
        return 30
    return 0


def _term_op_is_right(op: UInt8) -> Bool:
    return op == TOP_POW or op == TOP_NEG


def _apply_term_op(mut arena: TermArena, op: UInt8, mut vals: List[TermId]) raises:
    if op == TOP_NEG:
        if len(vals) < 1:
            raise Error("TPTP term parser: missing operand for unary '-'")
        var a = vals.pop()
        vals.append(arena.mk_unary(SYM_NEG, a))
    else:
        if len(vals) < 2:
            raise Error("TPTP term parser: missing binary operand")
        var b = vals.pop()
        var a = vals.pop()
        if op == TOP_ADD:
            vals.append(arena.mk_binary(SYM_ADD, a, b))
        elif op == TOP_SUB:
            vals.append(arena.mk_binary(SYM_SUB, a, b))
        elif op == TOP_MUL:
            vals.append(arena.mk_binary(SYM_MUL, a, b))
        elif op == TOP_DIV:
            vals.append(arena.mk_binary(SYM_DIV, a, b))
        elif op == TOP_POW:
            vals.append(arena.mk_binary(SYM_POW, a, b))


def _parse_term(
    mut arena: TermArena,
    toks: List[_Token],
    mut pos: Int,
    bindings: Dict[String, TermId],
    free_upper_as_var: Bool = False,
    reject_free_upper: Bool = False,
) raises -> TermId:
    """Iterative Shunting-yard parser for a single TPTP arithmetic term."""
    var vals = List[TermId]()
    var ops = List[UInt8]()
    var call_syms = List[SymId]()
    var call_arities = List[Int]()
    var expect_operand = True
    var depth = 0

    while pos < len(toks):
        var k = toks[pos].kind
        if expect_operand:
            if k == TOK_NUM:
                vals.append(arena.mk_rat(_parse_rational(toks[pos].text)))
                pos += 1
                expect_operand = False
            elif k == TOK_MINUS:
                ops.append(TOP_NEG)
                pos += 1
            elif k == TOK_PLUS:
                pos += 1
            elif k == TOK_LPAREN:
                ops.append(TOP_LPAREN)
                depth += 1
                pos += 1
            elif k == TOK_IDENT:
                var name = toks[pos].text
                pos += 1
                if pos < len(toks) and toks[pos].kind == TOK_LPAREN:
                    var sym_opt = _lookup_fn_sym(name)
                    var sym = sym_opt.value() if sym_opt else arena.intern_sym(name)
                    ops.append(TOP_CALL)
                    call_syms.append(sym)
                    call_arities.append(1)
                    depth += 1
                    pos += 1  # consume `(`
                else:
                    if name == "pi":
                        vals.append(arena.mk_const(SYM_PI))
                    elif name in bindings:
                        vals.append(bindings[name])
                    elif name.byte_length() > 0 and _is_upper(name.as_bytes()[0]):
                        if reject_free_upper:
                            raise Error(
                                String(
                                    "TPTP FOF free variable '",
                                    name,
                                    "': free variables are not allowed in FOF, please explicitly quantify them.",
                                )
                            )
                        if free_upper_as_var:
                            vals.append(arena.mk_var_named(String("AX_", name)))
                        else:
                            var s = arena.intern_sym(name, is_skolem=True)
                            vals.append(arena.mk_const(s))
                    else:
                        var s = arena.intern_sym(name, is_skolem=True)
                        vals.append(arena.mk_const(s))
                    expect_operand = False
            else:
                raise Error(String("TPTP term parser: unexpected token '", toks[pos].text, "'"))
        else:
            if k == TOK_PLUS or k == TOK_MINUS or k == TOK_STAR or k == TOK_SLASH or k == TOK_CARET:
                var op: UInt8
                if k == TOK_PLUS:
                    op = TOP_ADD
                elif k == TOK_MINUS:
                    op = TOP_SUB
                elif k == TOK_STAR:
                    op = TOP_MUL
                elif k == TOK_SLASH:
                    op = TOP_DIV
                else:
                    op = TOP_POW
                var prec = _term_op_prec(op)
                var right_assoc = _term_op_is_right(op)
                while len(ops) > 0:
                    var top = ops[len(ops) - 1]
                    if top == TOP_LPAREN or top == TOP_CALL:
                        break
                    var tp = _term_op_prec(top)
                    if tp > prec or (tp == prec and not right_assoc):
                        _ = ops.pop()
                        _apply_term_op(arena, top, vals)
                    else:
                        break
                ops.append(op)
                pos += 1
                expect_operand = True
            elif k == TOK_COMMA and depth > 0:
                while len(ops) > 0 and ops[len(ops) - 1] != TOP_CALL and ops[len(ops) - 1] != TOP_LPAREN:
                    _apply_term_op(arena, ops.pop(), vals)
                if len(ops) == 0 or ops[len(ops) - 1] != TOP_CALL:
                    break
                call_arities[len(call_arities) - 1] += 1
                pos += 1
                expect_operand = True
            elif k == TOK_RPAREN and depth > 0:
                while len(ops) > 0 and ops[len(ops) - 1] != TOP_LPAREN and ops[len(ops) - 1] != TOP_CALL:
                    _apply_term_op(arena, ops.pop(), vals)
                if len(ops) == 0:
                    break
                var opener = ops.pop()
                depth -= 1
                pos += 1
                if opener == TOP_CALL:
                    var sym = call_syms.pop()
                    var ar = call_arities.pop()
                    var args = List[TermId](capacity=ar)
                    var base = len(vals) - ar
                    for j in range(ar):
                        args.append(vals[base + j])
                    for _ in range(ar):
                        _ = vals.pop()
                    vals.append(arena.mk_app(sym, args))
                expect_operand = False
            else:
                break

    while len(ops) > 0:
        var top = ops.pop()
        if top == TOP_LPAREN or top == TOP_CALL:
            raise Error("TPTP term parser: unbalanced '('")
        _apply_term_op(arena, top, vals)
    if len(vals) != 1:
        raise Error("TPTP term parser: invalid expression")
    return vals[0]


# Formula parser operator markers.
comptime FOP_IFF: UInt8 = 1
comptime FOP_IMP: UInt8 = 2
comptime FOP_OR: UInt8 = 3
comptime FOP_AND: UInt8 = 4
comptime FOP_NOT: UInt8 = 5
comptime FOP_LPAREN: UInt8 = 6


def _fop_prec(op: UInt8) -> Int:
    if op == FOP_IFF:
        return 10
    if op == FOP_IMP:
        return 20
    if op == FOP_OR:
        return 30
    if op == FOP_AND:
        return 40
    if op == FOP_NOT:
        return 50
    return 0


def _apply_fop(mut nodes: List[_FNode], op: UInt8, mut vals: List[Int]) raises:
    var dummy = Literal(False, 0)
    if op == FOP_NOT:
        var a = vals.pop()
        nodes.append(_FNode(FM_NOT, a, -1, dummy))
        vals.append(len(nodes) - 1)
    else:
        var b = vals.pop()
        var a = vals.pop()
        var kind: UInt8
        if op == FOP_AND:
            kind = FM_AND
        elif op == FOP_OR:
            kind = FM_OR
        elif op == FOP_IMP:
            kind = FM_IMP
        else:
            kind = FM_IFF
        nodes.append(_FNode(kind, a, b, dummy))
        vals.append(len(nodes) - 1)


def _is_cmp_tok(k: UInt8) -> Bool:
    return k == TOK_LE or k == TOK_LT or k == TOK_GE or k == TOK_GT or k == TOK_EQ or k == TOK_NEQ or k == TOK_COLON


def _looks_like_term_start(toks: List[_Token], pos: Int) -> Bool:
    """Look ahead past leading `(` to see if a comparison or `:` interval operator follows."""
    var i = pos
    var depth = 0
    while i < len(toks):
        var k = toks[i].kind
        if k == TOK_LPAREN:
            depth += 1
        elif k == TOK_RPAREN:
            if depth == 0:
                return False
            depth -= 1
        elif depth == 0:
            if _is_cmp_tok(k):
                return True
            if k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF or k == TOK_DOT or k == TOK_EOF:
                return False
        elif k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF or k == TOK_TILDE or k == TOK_BANG or k == TOK_QUEST:
            return False
        i += 1
    return False


def _parse_formula(
    mut arena: TermArena,
    toks: List[_Token],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
    mut nodes: List[_FNode],
    is_conjecture: Bool = True,
    free_upper_as_var: Bool = False,
    reject_free_upper: Bool = False,
    expand_interval: Bool = True,
) raises -> Int:
    """Iterative parser for a TPTP FOF/CNF formula (quantifiers, intervals, connectives, comparisons, lgen)."""
    var vals = List[Int]()
    var ops = List[UInt8]()
    var expect_operand = True
    var depth = 0
    var dummy = Literal(False, 0)

    while pos < len(toks):
        var k = toks[pos].kind
        if expect_operand:
            # Quantifiers: under negated conjecture, `!` -> Skolem constant, `?` -> free universal var;
            # under positive axiom, `!` -> free universal var, `?` -> Skolem constant!
            if k == TOK_BANG or k == TOK_QUEST:
                var is_univ = (k == TOK_BANG)
                var bind_skolem = is_univ if is_conjecture else (not is_univ)
                pos += 1
                if toks[pos].kind != TOK_LBRACK:
                    raise Error("TPTP parser: expected '[' after quantifier")
                pos += 1
                while pos < len(toks) and toks[pos].kind != TOK_RBRACK:
                    if toks[pos].kind == TOK_IDENT:
                        var vname = toks[pos].text
                        if bind_skolem:
                            bindings[vname] = arena.fresh_skolem(vname)
                        else:
                            bindings[vname] = arena.mk_var_named(String("Q_", vname))
                        pos += 1
                        if pos < len(toks) and toks[pos].kind == TOK_COMMA:
                            pos += 1
                    else:
                        raise Error("TPTP parser: expected variable name in quantifier list")
                if toks[pos].kind != TOK_RBRACK:
                    raise Error("TPTP parser: expected ']'")
                pos += 1
                if toks[pos].kind != TOK_COLON:
                    raise Error("TPTP parser: expected ':' after quantifier list")
                pos += 1
                continue
            if k == TOK_TILDE:
                ops.append(FOP_NOT)
                pos += 1
                continue
            if k == TOK_IDENT and toks[pos].text == "$true":
                nodes.append(_FNode(FM_TRUE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
                pos += 1
                expect_operand = False
                continue
            if k == TOK_IDENT and toks[pos].text == "$false":
                nodes.append(_FNode(FM_FALSE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
                pos += 1
                expect_operand = False
                continue
            # Predicate calls like `lgen(R, A, B)` or `interval(...)`!
            if k == TOK_IDENT and (toks[pos].text == "lgen" or toks[pos].text == "interval") and pos + 1 < len(toks) and toks[pos + 1].kind == TOK_LPAREN:
                var pred_term = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
                nodes.append(_FNode(FM_LIT, -1, -1, Literal(False, pred_term)))
                vals.append(len(nodes) - 1)
                expect_operand = False
                continue
            if k == TOK_LPAREN and not _looks_like_term_start(toks, pos):
                ops.append(FOP_LPAREN)
                depth += 1
                pos += 1
                continue

            # Parse an atomic comparison `lhs CMP rhs` OR MetiTarski interval `lhs : (= a, b =)`!
            var lhs = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
            if pos >= len(toks) or not _is_cmp_tok(toks[pos].kind):
                raise Error(String("TPTP parser: expected comparison operator, got '", toks[pos].text, "'"))
            var cmp = toks[pos].kind
            pos += 1

            if cmp == TOK_COLON:
                # MetiTarski interval syntax: `lhs : (= a, b =)` / `( a, b )` / `(= a, b )` / `( a, b =)`!
                if pos >= len(toks) or toks[pos].kind != TOK_LPAREN:
                    raise Error("TPTP parser: expected '(' after ':' for interval membership")
                pos += 1
                var lo_closed = False
                if pos < len(toks) and toks[pos].kind == TOK_EQ:
                    lo_closed = True
                    pos += 1
                var lo_t = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
                if pos >= len(toks) or toks[pos].kind != TOK_COMMA:
                    raise Error("TPTP parser: expected ',' inside interval")
                pos += 1
                var hi_t = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
                var hi_closed = False
                if pos < len(toks) and toks[pos].kind == TOK_EQ:
                    hi_closed = True
                    pos += 1
                if pos >= len(toks) or toks[pos].kind != TOK_RPAREN:
                    raise Error("TPTP parser: expected ')' closing interval")
                pos += 1
                if expand_interval:
                    var lo_lit = Literal(False, arena.mk_binary(SYM_LE, lo_t, lhs)) if lo_closed else Literal(True, arena.mk_binary(SYM_LE, lhs, lo_t))
                    var hi_lit = Literal(False, arena.mk_binary(SYM_LE, lhs, hi_t)) if hi_closed else Literal(True, arena.mk_binary(SYM_LE, hi_t, lhs))
                    nodes.append(_FNode(FM_LIT, -1, -1, lo_lit))
                    var lo_nid = len(nodes) - 1
                    nodes.append(_FNode(FM_LIT, -1, -1, hi_lit))
                    var hi_nid = len(nodes) - 1
                    nodes.append(_FNode(FM_AND, lo_nid, hi_nid, dummy))
                    vals.append(len(nodes) - 1)
                else:
                    # Faithful first-class `interval(r1, lo, r2, hi, x)` predicate (`general.ax`).
                    var r1 = arena.mk_int(0 if lo_closed else 1)
                    var r2 = arena.mk_int(0 if hi_closed else 1)
                    var iv_sym = arena.intern_sym("interval")
                    var iv_args: List[TermId] = [r1, lo_t, r2, hi_t, lhs]
                    nodes.append(_FNode(FM_LIT, -1, -1, Literal(False, arena.mk_app(iv_sym, iv_args))))
                    vals.append(len(nodes) - 1)
                expect_operand = False
                continue

            var rhs = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
            var lit: Literal
            if cmp == TOK_LE:
                lit = Literal(False, arena.mk_binary(SYM_LE, lhs, rhs))
            elif cmp == TOK_GE:
                lit = Literal(False, arena.mk_binary(SYM_LE, rhs, lhs))
            elif cmp == TOK_LT:
                lit = Literal(True, arena.mk_binary(SYM_LE, rhs, lhs))
            elif cmp == TOK_GT:
                lit = Literal(True, arena.mk_binary(SYM_LE, lhs, rhs))
            elif cmp == TOK_EQ:
                lit = Literal(False, arena.mk_binary(SYM_EQ, lhs, rhs))
            else:
                lit = Literal(True, arena.mk_binary(SYM_EQ, lhs, rhs))
            nodes.append(_FNode(FM_LIT, -1, -1, lit))
            vals.append(len(nodes) - 1)
            expect_operand = False
        else:
            if k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF:
                var op: UInt8
                if k == TOK_AMP:
                    op = FOP_AND
                elif k == TOK_PIPE:
                    op = FOP_OR
                elif k == TOK_IMPLIES:
                    op = FOP_IMP
                else:
                    op = FOP_IFF
                var prec = _fop_prec(op)
                var right_assoc = (op == FOP_IMP)
                while len(ops) > 0 and ops[len(ops) - 1] != FOP_LPAREN:
                    var top = ops[len(ops) - 1]
                    var tp = _fop_prec(top)
                    if tp > prec or (tp == prec and not right_assoc):
                        _apply_fop(nodes, ops.pop(), vals)
                    else:
                        break
                ops.append(op)
                pos += 1
                expect_operand = True
            elif k == TOK_RPAREN and depth > 0:
                while len(ops) > 0 and ops[len(ops) - 1] != FOP_LPAREN:
                    _apply_fop(nodes, ops.pop(), vals)
                if len(ops) == 0:
                    break
                _ = ops.pop()
                depth -= 1
                pos += 1
                expect_operand = False
            else:
                break

    while len(ops) > 0:
        var top = ops.pop()
        if top == FOP_LPAREN:
            raise Error("TPTP formula parser: unbalanced '('")
        _apply_fop(nodes, top, vals)
    if len(vals) != 1:
        raise Error("TPTP formula parser: invalid formula")
    return vals[0]


def _formula_to_cnf(nodes: List[_FNode], root: Int, negate_root: Bool) raises -> List[List[Literal]]:
    """Iterative NNF + distributive CNF conversion for MetiTarski formulas."""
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
                    if len(left_cnf) * len(right_cnf) > 512:
                        raise Error("TPTP CNF: clause blowup (>512 clauses)")
                    var out = List[List[Literal]](capacity=len(left_cnf) * len(right_cnf))
                    for i in range(len(left_cnf)):
                        for j in range(len(right_cnf)):
                            var cl = left_cnf[i].copy()
                            for k in range(len(right_cnf[j])):
                                cl.append(right_cnf[j][k])
                            out.append(cl^)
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


def _expand_lgen_clause(mut arena: TermArena, name: String, lits: List[Literal], mut out: List[AxiomDef]) raises:
    """Expand `lgen(R, A, B)` in a parsed `.ax` clause into exact `<=` (`R=0`) and `<` (`R=1`) clauses.

    Also skips redundant `lgen_*`/`interval_*` boilerplate axioms and fixes the known upstream
    `sinh_taylor_upper_bound_neg1` swapped-argument typo in MetiTarski 2.4's `sinh-upper.ax`.
    """
    if name.startswith("lgen_") or name.startswith("interval_"):
        return

    var has_var_lgen = False
    for i in range(len(lits)):
        var atom = lits[i].atom
        if arena.is_app(atom) and arena.nodes[Int(atom)].sym == SYM_LGEN and arena.nodes[Int(atom)].arity == 3:
            if not arena.is_rat(arena.arg(atom, 0)):
                has_var_lgen = True
                break

    # Fix known upstream typo in MetiTarski 2.4 `sinh-upper.ax`: `~lgen(R, Y, bound)` -> `~lgen(R, bound, Y)`.
    var fixed_lits = lits.copy()
    if name == "sinh_taylor_upper_bound_neg1":
        for i in range(len(fixed_lits)):
            var atom = fixed_lits[i].atom
            if fixed_lits[i].negated and arena.is_app(atom) and arena.nodes[Int(atom)].sym == SYM_LGEN:
                var r_arg = arena.arg(atom, 0)
                var a1 = arena.arg(atom, 1)
                var a2 = arena.arg(atom, 2)
                var args: List[TermId] = [r_arg, a2, a1]
                fixed_lits[i] = Literal(True, arena.mk_app(SYM_LGEN, args))

    if not has_var_lgen:
        var out_lits = List[Literal](capacity=len(fixed_lits))
        for i in range(len(fixed_lits)):
            var lit = fixed_lits[i]
            if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_LGEN and arena.nodes[Int(lit.atom)].arity == 3:
                var rv = arena.rat_value(arena.arg(lit.atom, 0))
                var a = arena.arg(lit.atom, 1)
                var b = arena.arg(lit.atom, 2)
                if rv.sign() == 0:
                    out_lits.append(Literal(lit.negated, arena.mk_binary(SYM_LE, a, b)))
                else:
                    out_lits.append(Literal(not lit.negated, arena.mk_binary(SYM_LE, b, a)))
            else:
                out_lits.append(lit)
        out.append(AxiomDef(name, out_lits^))
        return

    # Emit BOTH `R = 0` (`<=`) and `R = 1` (`<`, encoded as `~(b <= a)`)!
    var c_le = List[Literal](capacity=len(fixed_lits))
    var c_lt = List[Literal](capacity=len(fixed_lits))
    for i in range(len(fixed_lits)):
        var lit = fixed_lits[i]
        if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_LGEN and arena.nodes[Int(lit.atom)].arity == 3:
            var a = arena.arg(lit.atom, 1)
            var b = arena.arg(lit.atom, 2)
            c_le.append(Literal(lit.negated, arena.mk_binary(SYM_LE, a, b)))
            c_lt.append(Literal(not lit.negated, arena.mk_binary(SYM_LE, b, a)))
        else:
            c_le.append(lit)
            c_lt.append(lit)
    out.append(AxiomDef(String(name, "_le"), c_le^))
    out.append(AxiomDef(String(name, "_lt"), c_lt^))


def _dirname(path: String) -> String:
    var b = path.as_bytes()
    var last = -1
    for i in range(len(b)):
        if b[i] == UInt8(ord("/")):
            last = i
    if last <= 0:
        return "."
    return _slice_str(b, 0, last)


def _check_missing_includes(
    arena: TermArena,
    goal_clauses: List[List[Literal]],
    included_paths: List[String],
) -> List[String]:
    """MetiTarski 2.4 `metis.sml:1114` `warnOnMissingIncludes`: warn if special functions
    used in the conjecture lack corresponding `include('Axioms/...')` files.
    """
    var warnings = List[String]()
    if len(included_paths) == 0:
        return warnings^
    var used = Dict[SymId, Bool]()
    for ci in range(len(goal_clauses)):
        for li in range(len(goal_clauses[ci])):
            arena.collect_special_syms(goal_clauses[ci][li].atom, used)
    var pairs: List[Tuple[SymId, String]] = [
        (SYM_EXP, "exp"),
        (SYM_LN, "ln"),
        (SYM_LOG, "log"),
        (SYM_SIN, "sin"),
        (SYM_COS, "cos"),
        (SYM_TAN, "tan"),
        (SYM_ARCSIN, "arcsin"),
        (SYM_ARCCOS, "arccos"),
        (SYM_ARCTAN, "arctan"),
        (SYM_SINH, "sinh"),
        (SYM_COSH, "cosh"),
        (SYM_TANH, "tanh"),
        (SYM_SQRT, "sqrt"),
        (SYM_CBRT, "cbrt"),
        (SYM_ABS, "abs"),
        (SYM_PI, "pi"),
    ]
    for pi in range(len(pairs)):
        var sym = pairs[pi][0]
        var key = pairs[pi][1]
        if sym not in used:
            continue
        var covered = False
        for ii in range(len(included_paths)):
            if key in included_paths[ii]:
                covered = True
                break
        if not covered:
            warnings.append(String("Warning: conjecture uses '", key, "' but no matching Axiom file was included."))
    return warnings^


def _parse_tptp_stream(
    mut arena: TermArena,
    src: String,
    tptp_root: String,
    mut loaded_files: Dict[String, Bool],
    mut included_paths: List[String],
    mut goal_clauses: List[List[Literal]],
    mut axioms: List[AxiomDef],
    mut prob_name: String,
    mut found_conj: Bool,
    mut has_explicit_axioms: Bool,
    load_includes: Bool,
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
    is_included_file: Bool = False,
) raises:
    var toks = _tokenize(src)
    var pos = 0

    while pos < len(toks) and toks[pos].kind != TOK_EOF:
        if toks[pos].kind == TOK_IDENT and toks[pos].text == "include":
            pos += 1
            if toks[pos].kind != TOK_LPAREN:
                raise Error("TPTP parser: expected '(' after 'include'")
            pos += 1
            var rel_path = toks[pos].text
            pos += 1
            while pos < len(toks) and toks[pos].kind != TOK_DOT:
                pos += 1
            if pos < len(toks):
                pos += 1
            included_paths.append(rel_path)
            if load_includes and tptp_root.byte_length() > 0:
                var full = String(tptp_root, "/", rel_path)
                if full not in loaded_files:
                    loaded_files[full] = True
                    has_explicit_axioms = True
                    var ax_src: String
                    with open(full, "r") as f:
                        ax_src = f.read()
                    _parse_tptp_stream(
                        arena, ax_src, tptp_root, loaded_files, included_paths,
                        goal_clauses, axioms, prob_name, found_conj, has_explicit_axioms,
                        False, reject_free_fof_vars, expand_lgen, True,
                    )
            continue

        if toks[pos].kind == TOK_IDENT and (toks[pos].text == "fof" or toks[pos].text == "cnf"):
            var is_fof = (toks[pos].text == "fof")
            pos += 1
            if toks[pos].kind != TOK_LPAREN:
                raise Error("TPTP parser: expected '(' after 'fof'/'cnf'")
            pos += 1
            var name = toks[pos].text
            pos += 1
            if toks[pos].kind != TOK_COMMA:
                raise Error("TPTP parser: expected ',' after name")
            pos += 1
            var role = toks[pos].text
            pos += 1
            if toks[pos].kind != TOK_COMMA:
                raise Error("TPTP parser: expected ',' after role")
            pos += 1

            var is_conj = (role == "conjecture")
            var is_neg_conj = (role == "negated_conjecture")
            var bindings = Dict[String, TermId]()
            var nodes = List[_FNode]()
            var root = _parse_formula(
                arena, toks, pos, bindings, nodes,
                is_conjecture=is_conj,
                free_upper_as_var=(not is_conj and not is_neg_conj and (not is_fof or is_included_file)),
                reject_free_upper=(is_fof and not is_included_file and reject_free_fof_vars),
                expand_interval=expand_lgen,
            )
            if toks[pos].kind != TOK_RPAREN:
                raise Error(String("TPTP parser: expected ')' after formula, got '", toks[pos].text, "'"))
            pos += 1
            if toks[pos].kind != TOK_DOT:
                raise Error("TPTP parser: expected '.' after formula")
            pos += 1

            if is_conj or is_neg_conj:
                prob_name = name
                found_conj = True
                var cnf = _formula_to_cnf(nodes, root, is_conj)
                for i in range(len(cnf)):
                    goal_clauses.append(cnf[i].copy())
            else:
                has_explicit_axioms = True
                var cnf = _formula_to_cnf(nodes, root, False)
                for i in range(len(cnf)):
                    var is_ground_hyp = load_includes
                    if is_ground_hyp:
                        for li in range(len(cnf[i])):
                            if not arena.is_ground(cnf[i][li].atom):
                                is_ground_hyp = False
                                break
                    if is_ground_hyp:
                        goal_clauses.append(cnf[i].copy())
                    elif expand_lgen:
                        _expand_lgen_clause(arena, name, cnf[i], axioms)
                    else:
                        axioms.append(AxiomDef(name, cnf[i].copy()))
            continue

        raise Error(String("TPTP parser: unexpected top-level token '", toks[pos].text, "'"))


def parse_tptp_conjecture(
    mut arena: TermArena,
    src: String,
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
) raises -> Tuple[String, List[List[Literal]]]:
    """Parse an in-memory MetiTarski TPTP conjecture string (rejects free FOF variables by default)."""
    var loaded = Dict[String, Bool]()
    var included_paths = List[String]()
    var goal_clauses = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    _parse_tptp_stream(
        arena, src, "", loaded, included_paths, goal_clauses, axioms,
        prob_name, found_conj, has_ax, False, reject_free_fof_vars, expand_lgen,
    )
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in source")
    return (prob_name, goal_clauses^)


def parse_tptp_file(
    mut arena: TermArena,
    path: String,
    tptp_root: String = "",
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
) raises -> ParsedProblem:
    """Faithfully parse a MetiTarski `.tptp` file along with all its `include('Axioms/...')` & inline `cnf` axioms."""
    var root = tptp_root
    if root.byte_length() == 0:
        # Default: `<tptp_root>/Problems/<file>.tptp` -> `<tptp_root>`
        root = _dirname(_dirname(path))
    var src: String
    with open(path, "r") as f:
        src = f.read()
    var loaded = Dict[String, Bool]()
    loaded[path] = True
    var included_paths = List[String]()
    var goal_clauses = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    _parse_tptp_stream(
        arena, src, root, loaded, included_paths, goal_clauses, axioms,
        prob_name, found_conj, has_ax, True, reject_free_fof_vars, expand_lgen,
    )
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in file")
    var warns = _check_missing_includes(arena, goal_clauses, included_paths)
    return ParsedProblem(prob_name, goal_clauses^, axioms^, has_ax, warns^)


# ---------------------------------------------------------------------------
# Standard TSTP CNFRefutation formatter (`metis.sml` `--tstp`)
# ---------------------------------------------------------------------------


def _tstp_rule_name(rule: UInt8) -> String:
    if rule == INF_AXIOM:
        return "axiom"
    if rule == INF_ASSUME:
        return "negated_conjecture"
    if rule == INF_ARITH:
        return "arithmetic"
    if rule == INF_DECISION:
        return "decision"
    if rule == INF_SPLIT:
        return "split"
    if rule == INF_CASE_SPLIT:
        return "case_split"
    if rule == INF_SUBST:
        return "factor"
    if rule == INF_RESOLVE:
        return "resolve"
    if rule == INF_REFL:
        return "refl"
    if rule == INF_EQUALITY:
        return "paramodulate"
    return "inference"


def _format_tstp_literal(arena: TermArena, lit: Literal) -> String:
    var s = arena.format_term(lit.atom)
    if lit.negated:
        return String("~ (", s, ")")
    return s


def format_tstp_proof(
    arena: TermArena,
    problem_name: String,
    proof: MTProof,
    proof_root: ProofId,
) -> String:
    """Format an `MTProof` refutation cone in standard TSTP CNFRefutation syntax (`--tstp`)."""
    if proof_root == NO_PROOF:
        return String("% SZS status GaveUp for ", problem_name, "\n")
    var cone = proof.extract_cone(proof_root)
    var out = String(
        "% SZS status Theorem for ", problem_name, "\n",
        "% SZS output start CNFRefutation for ", problem_name, "\n",
    )
    for i in range(len(cone)):
        ref st = cone[i]
        var role = "plain"
        if st.rule == INF_AXIOM:
            role = "axiom"
        elif st.rule == INF_ASSUME:
            role = "negated_conjecture"
        var body = String("$false")
        if len(st.conclusion) > 0:
            body = String("(")
            for li in range(len(st.conclusion)):
                if li > 0:
                    body += " | "
                body += _format_tstp_literal(arena, st.conclusion[li])
            body += ")"
        var step_name = String("step_", Int(st.id))
        if len(st.parents) == 0:
            var src_tag = st.note if st.note.byte_length() > 0 else problem_name
            out += String("cnf(", step_name, ", ", role, ", ", body, ", file('", src_tag, "')).\n")
        else:
            var pstr = String("[")
            for pi in range(len(st.parents)):
                if pi > 0:
                    pstr += ", "
                pstr += String("step_", Int(st.parents[pi]))
            pstr += "]"
            var rname = _tstp_rule_name(st.rule)
            out += String(
                "cnf(", step_name, ", ", role, ", ", body,
                ", inference(", rname, ", [status(thm)], ", pstr, ")).\n",
            )
    out += String("% SZS output end CNFRefutation for ", problem_name, "\n")
    return out^


# ---------------------------------------------------------------------------
# Basic SMT-LIB2 (`.smt2`) reader & writer for real inequalities (`SMTLIB.sml`)
# ---------------------------------------------------------------------------


def _smt2_tokenize(src: String) -> List[String]:
    """Tokenize SMT-LIB2 S-expressions (`; ...` comments, `(`, `)`, atoms)."""
    var b = src.as_bytes()
    var n = len(b)
    var out = List[String]()
    var i = 0
    while i < n:
        var c = b[i]
        if _is_space(c):
            i += 1
            continue
        if c == UInt8(ord(";")):
            while i < n and b[i] != UInt8(ord("\n")):
                i += 1
            continue
        if c == UInt8(ord("(")):
            out.append("(")
            i += 1
            continue
        if c == UInt8(ord(")")):
            out.append(")")
            i += 1
            continue
        var st = i
        while i < n and not _is_space(b[i]) and b[i] != UInt8(ord("(")) and b[i] != UInt8(ord(")")) and b[i] != UInt8(ord(";")):
            i += 1
        out.append(_slice_str(b, st, i))
    return out^


def _smt2_skip_sexpr(toks: List[String], mut pos: Int) raises:
    if pos >= len(toks):
        return
    if toks[pos] != "(":
        pos += 1
        return
    var depth = 0
    while pos < len(toks):
        if toks[pos] == "(":
            depth += 1
        elif toks[pos] == ")":
            depth -= 1
            if depth == 0:
                pos += 1
                return
        pos += 1
    raise Error("SMT-LIB2 parser: unbalanced '('")


def _smt2_is_number(s: String) -> Bool:
    var b = s.as_bytes()
    if len(b) == 0:
        return False
    return _is_digit(b[0]) or (b[0] == UInt8(ord(".")) and len(b) > 1 and _is_digit(b[1]))


def _smt2_parse_term(
    mut arena: TermArena,
    toks: List[String],
    mut pos: Int,
    bindings: Dict[String, TermId],
) raises -> TermId:
    """Strictly iterative SMT-LIB2 term parser."""
    var frame_heads = List[String]()
    var frame_arg_starts = List[Int]()
    var vals = List[TermId]()

    while True:
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: unexpected EOF in term")
        var tok = toks[pos]
        if tok == ")":
            if len(frame_heads) == 0:
                raise Error("SMT-LIB2 parser: unexpected ')' in term")
            pos += 1
            var head = frame_heads.pop()
            var start = frame_arg_starts.pop()
            var n_args = len(vals) - start
            var args = List[TermId](capacity=n_args)
            for i in range(n_args):
                args.append(vals[start + i])
            for _ in range(n_args):
                _ = vals.pop()
            var res: TermId
            if head == "+":
                if len(args) == 0:
                    res = arena.mk_int(0)
                else:
                    var acc = args[0]
                    for i in range(1, len(args)):
                        acc = arena.mk_binary(SYM_ADD, acc, args[i])
                    res = acc
            elif head == "-":
                if len(args) == 1:
                    res = arena.mk_unary(SYM_NEG, args[0])
                elif len(args) >= 2:
                    var acc = args[0]
                    for i in range(1, len(args)):
                        acc = arena.mk_binary(SYM_SUB, acc, args[i])
                    res = acc
                else:
                    raise Error("SMT-LIB2 parser: '-' requires >= 1 argument")
            elif head == "*":
                if len(args) == 0:
                    res = arena.mk_int(1)
                else:
                    var acc = args[0]
                    for i in range(1, len(args)):
                        acc = arena.mk_binary(SYM_MUL, acc, args[i])
                    res = acc
            elif head == "/" and len(args) == 2:
                res = arena.mk_binary(SYM_DIV, args[0], args[1])
            elif head == "^" and len(args) == 2:
                res = arena.mk_binary(SYM_POW, args[0], args[1])
            else:
                var sym_opt = _lookup_fn_sym(head)
                var sym = sym_opt.value() if sym_opt else arena.intern_sym(head)
                res = arena.mk_app(sym, args)
            vals.append(res)
            if len(frame_heads) == 0:
                return vals.pop()
            continue

        if tok == "(":
            pos += 1
            if pos >= len(toks):
                raise Error("SMT-LIB2 parser: empty S-expression in term")
            frame_heads.append(toks[pos])
            frame_arg_starts.append(len(vals))
            pos += 1
            continue

        pos += 1
        var atom_tid: TermId
        if tok == "pi":
            atom_tid = arena.mk_const(SYM_PI)
        elif _smt2_is_number(tok):
            atom_tid = arena.mk_rat(_parse_rational(tok))
        elif tok in bindings:
            atom_tid = bindings[tok]
        else:
            var s = arena.intern_sym(tok, is_skolem=True)
            atom_tid = arena.mk_const(s)
        vals.append(atom_tid)
        if len(frame_heads) == 0:
            return vals.pop()


def _smt2_parse_formula(
    mut arena: TermArena,
    toks: List[String],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
    mut nodes: List[_FNode],
) raises -> Int:
    """Strictly iterative SMT-LIB2 formula parser."""
    var dummy = Literal(False, 0)
    var frame_heads = List[String]()
    var frame_starts = List[Int]()
    var vals = List[Int]()

    while True:
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: unexpected EOF in formula")
        var tok = toks[pos]
        if tok == ")":
            if len(frame_heads) == 0:
                raise Error("SMT-LIB2 parser: unexpected ')' in formula")
            pos += 1
            var head = frame_heads.pop()
            var start = frame_starts.pop()
            var n_sub = len(vals) - start
            var items = List[Int](capacity=n_sub)
            for i in range(n_sub):
                items.append(vals[start + i])
            for _ in range(n_sub):
                _ = vals.pop()

            var nid: Int
            if head == "not":
                if len(items) != 1:
                    raise Error("SMT-LIB2 parser: 'not' requires 1 operand")
                nodes.append(_FNode(FM_NOT, items[0], -1, dummy))
                nid = len(nodes) - 1
            elif head == "and" or head == "or":
                var kind = FM_AND if head == "and" else FM_OR
                if len(items) == 0:
                    nodes.append(_FNode(FM_TRUE if head == "and" else FM_FALSE, -1, -1, dummy))
                    nid = len(nodes) - 1
                else:
                    var acc = items[0]
                    for i in range(1, len(items)):
                        nodes.append(_FNode(kind, acc, items[i], dummy))
                        acc = len(nodes) - 1
                    nid = acc
            elif head == "=>" or head == "iff":
                if len(items) != 2:
                    raise Error("SMT-LIB2 parser: '=>'/iff requires 2 operands")
                nodes.append(_FNode(FM_IMP if head == "=>" else FM_IFF, items[0], items[1], dummy))
                nid = len(nodes) - 1
            elif head == "forall" or head == "exists":
                if len(items) != 1:
                    raise Error("SMT-LIB2 parser: quantifier requires 1 body")
                nid = items[0]
            else:
                raise Error(String("SMT-LIB2 parser: unsupported operator '", head, "'"))
            vals.append(nid)
            if len(frame_heads) == 0:
                return vals.pop()
            continue

        if tok != "(":
            pos += 1
            if tok == "true":
                nodes.append(_FNode(FM_TRUE, -1, -1, dummy))
            elif tok == "false":
                nodes.append(_FNode(FM_FALSE, -1, -1, dummy))
            else:
                raise Error(String("SMT-LIB2 parser: unexpected atomic formula '", tok, "'"))
            vals.append(len(nodes) - 1)
            if len(frame_heads) == 0:
                return vals.pop()
            continue

        pos += 1  # consume `(`
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: empty S-expression in formula")
        var head = toks[pos]
        pos += 1
        if head == "not" or head == "and" or head == "or" or head == "=>" or head == "iff":
            frame_heads.append(head)
            frame_starts.append(len(vals))
            continue
        if head == "forall" or head == "exists":
            if pos >= len(toks) or toks[pos] != "(":
                raise Error("SMT-LIB2 parser: expected '(' binder list")
            pos += 1
            while pos < len(toks) and toks[pos] != ")":
                if toks[pos] != "(":
                    raise Error("SMT-LIB2 parser: expected '(' in binder")
                pos += 1
                var vname = toks[pos]
                pos += 1
                _smt2_skip_sexpr(toks, pos)
                if pos >= len(toks) or toks[pos] != ")":
                    raise Error("SMT-LIB2 parser: expected ')' in binder")
                pos += 1
                if head == "exists":
                    bindings[vname] = arena.fresh_skolem(vname)
                else:
                    bindings[vname] = arena.mk_var_named(String("Q_", vname))
            pos += 1  # consume `)` of binder list
            frame_heads.append(head)
            frame_starts.append(len(vals))
            continue

        # Atomic comparison: <=, <, >=, >, =
        var lhs = _smt2_parse_term(arena, toks, pos, bindings)
        var rhs = _smt2_parse_term(arena, toks, pos, bindings)
        if pos >= len(toks) or toks[pos] != ")":
            raise Error(String("SMT-LIB2 parser: expected ')' after comparison '", head, "'"))
        pos += 1
        var lit: Literal
        if head == "<=":
            lit = Literal(False, arena.mk_binary(SYM_LE, lhs, rhs))
        elif head == ">=":
            lit = Literal(False, arena.mk_binary(SYM_LE, rhs, lhs))
        elif head == "<":
            lit = Literal(True, arena.mk_binary(SYM_LE, rhs, lhs))
        elif head == ">":
            lit = Literal(True, arena.mk_binary(SYM_LE, lhs, rhs))
        elif head == "=":
            lit = Literal(False, arena.mk_binary(SYM_EQ, lhs, rhs))
        else:
            raise Error(String("SMT-LIB2 parser: unsupported predicate '", head, "'"))
        nodes.append(_FNode(FM_LIT, -1, -1, lit))
        vals.append(len(nodes) - 1)
        if len(frame_heads) == 0:
            return vals.pop()


def parse_smt2_conjecture(
    mut arena: TermArena,
    src: String,
    name: String = "smt2_problem",
) raises -> ParsedProblem:
    """Parse an SMT-LIB2 (`.smt2`) real-arithmetic problem into negated-goal CNF clauses."""
    var toks = _smt2_tokenize(src)
    var pos = 0
    var bindings = Dict[String, TermId]()
    var goal_clauses = List[List[Literal]]()

    while pos < len(toks):
        if toks[pos] != "(":
            raise Error(String("SMT-LIB2 parser: expected '(' at top level, got '", toks[pos], "'"))
        pos += 1
        if pos >= len(toks):
            break
        var cmd = toks[pos]
        pos += 1
        if cmd == "declare-fun" or cmd == "declare-const":
            var vname = toks[pos]
            pos += 1
            if cmd == "declare-fun":
                _smt2_skip_sexpr(toks, pos)  # arg sorts `()`
            _smt2_skip_sexpr(toks, pos)      # return sort `Real`
            if pos < len(toks) and toks[pos] == ")":
                pos += 1
            var sk_sym = arena.intern_sym(vname, is_skolem=True)
            bindings[vname] = arena.mk_const(sk_sym)
        elif cmd == "assert":
            var nodes = List[_FNode]()
            var root = _smt2_parse_formula(arena, toks, pos, bindings, nodes)
            if pos >= len(toks) or toks[pos] != ")":
                raise Error("SMT-LIB2 parser: expected ')' closing assert")
            pos += 1
            var cnf = _formula_to_cnf(nodes, root, False)
            for i in range(len(cnf)):
                goal_clauses.append(cnf[i].copy())
        else:
            # Skip `set-logic`, `set-info`, `check-sat`, `exit`, etc.
            var depth = 1
            while pos < len(toks) and depth > 0:
                if toks[pos] == "(":
                    depth += 1
                elif toks[pos] == ")":
                    depth -= 1
                pos += 1

    if len(goal_clauses) == 0:
        raise Error("SMT-LIB2 parser: no assertions found")
    return ParsedProblem(name, goal_clauses^, List[AxiomDef](), False)


def parse_smt2_file(mut arena: TermArena, path: String) raises -> ParsedProblem:
    """Read and parse an SMT-LIB2 `.smt2` file into a `ParsedProblem`."""
    var src: String
    with open(path, "r") as f:
        src = f.read()
    return parse_smt2_conjecture(arena, src, path)


def _format_smt2_term(arena: TermArena, root_tid: TermId) -> String:
    """Strictly iterative SMT-LIB2 term formatter."""
    var work: List[Tuple[TermId, Bool]] = [(root_tid, False)]
    var results = List[String]()
    while len(work) > 0:
        var item = work.pop()
        var tid = item[0]
        var done = item[1]
        ref nd = arena.nodes[Int(tid)]
        if nd.kind == KIND_RAT:
            var r = arena.rat_value(tid)
            if r.denominator() == Integer(1):
                if r.sign() < 0:
                    results.append(String("(- ", String(-r.numerator()), ")"))
                else:
                    results.append(String(r.numerator()))
            else:
                if r.sign() < 0:
                    results.append(String("(- (/ ", String(-r.numerator()), " ", String(r.denominator()), "))"))
                else:
                    results.append(String("(/ ", String(r.numerator()), " ", String(r.denominator()), ")"))
        elif nd.kind == KIND_VAR:
            results.append(String("v_", Int(nd.data)))
        else:
            var sname = arena.sym_names[Int(nd.sym)]
            var ar = Int(nd.arity)
            if ar == 0:
                results.append(sname)
            elif not done:
                work.append((tid, True))
                var st = Int(nd.data)
                for i in range(ar - 1, -1, -1):
                    work.append((arena.arg_pool[st + i], False))
            else:
                var base = len(results) - ar
                var out = String("(", sname)
                for i in range(ar):
                    out += String(" ", results[base + i])
                for _ in range(ar):
                    _ = results.pop()
                out += ")"
                results.append(out^)
    return results.pop()


def format_smt2_clauses(arena: TermArena, clauses: List[List[Literal]]) -> String:
    """Serialize CNF clauses (negated conjecture) into an SMT-LIB2 `.smt2` script."""
    var sks = Dict[SymId, Bool]()
    var sk_list = List[SymId]()
    for ci in range(len(clauses)):
        for li in range(len(clauses[ci])):
            var stack: List[TermId] = [clauses[ci][li].atom]
            while len(stack) > 0:
                var cur = stack.pop()
                ref nd = arena.nodes[Int(cur)]
                if nd.kind == KIND_APP:
                    if Int(nd.arity) == 0 and arena.is_skolem_sym(nd.sym) and nd.sym not in sks:
                        sks[nd.sym] = True
                        sk_list.append(nd.sym)
                    var st = Int(nd.data)
                    for i in range(Int(nd.arity)):
                        stack.append(arena.arg_pool[st + i])
    var out = String("(set-logic QF_NRA)\n")
    for i in range(len(sk_list)):
        out += String("(declare-fun ", arena.sym_names[Int(sk_list[i])], " () Real)\n")
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        if len(cl) == 0:
            out += "(assert false)\n"
        elif len(cl) == 1:
            var l = _format_smt2_term(arena, cl[0].atom)
            if cl[0].negated:
                out += String("(assert (not ", l, "))\n")
            else:
                out += String("(assert ", l, ")\n")
        else:
            out += "(assert (or"
            for li in range(len(cl)):
                var l = _format_smt2_term(arena, cl[li].atom)
                if cl[li].negated:
                    out += String(" (not ", l, ")")
                else:
                    out += String(" ", l)
            out += "))\n"
    out += "(check-sat)\n"
    return out^
