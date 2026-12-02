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
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
)
from .clause import Literal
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
    """Complete parsed MetiTarski TPTP problem including included `.ax` & inline `cnf` axioms."""

    var name: String
    var goal_clauses: List[List[Literal]]
    var axioms: List[AxiomDef]
    var has_explicit_axioms: Bool

    def __init__(
        out self,
        name: String,
        var goal_clauses: List[List[Literal]],
        var axioms: List[AxiomDef],
        has_explicit_axioms: Bool,
    ):
        self.name = name
        self.goal_clauses = goal_clauses^
        self.axioms = axioms^
        self.has_explicit_axioms = has_explicit_axioms

    def __init__(out self, *, copy: Self):
        self.name = copy.name
        self.goal_clauses = copy.goal_clauses.copy()
        self.axioms = copy.axioms.copy()
        self.has_explicit_axioms = copy.has_explicit_axioms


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
                    elif free_upper_as_var and name.byte_length() > 0 and _is_upper(name.as_bytes()[0]):
                        vals.append(arena.mk_var_named(String("AX_", name)))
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
                var pred_term = _parse_term(arena, toks, pos, bindings, free_upper_as_var)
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
            var lhs = _parse_term(arena, toks, pos, bindings, free_upper_as_var)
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
                var lo_t = _parse_term(arena, toks, pos, bindings, free_upper_as_var)
                if pos >= len(toks) or toks[pos].kind != TOK_COMMA:
                    raise Error("TPTP parser: expected ',' inside interval")
                pos += 1
                var hi_t = _parse_term(arena, toks, pos, bindings, free_upper_as_var)
                var hi_closed = False
                if pos < len(toks) and toks[pos].kind == TOK_EQ:
                    hi_closed = True
                    pos += 1
                if pos >= len(toks) or toks[pos].kind != TOK_RPAREN:
                    raise Error("TPTP parser: expected ')' closing interval")
                pos += 1
                var lo_lit = Literal(False, arena.mk_binary(SYM_LE, lo_t, lhs)) if lo_closed else Literal(True, arena.mk_binary(SYM_LE, lhs, lo_t))
                var hi_lit = Literal(False, arena.mk_binary(SYM_LE, lhs, hi_t)) if hi_closed else Literal(True, arena.mk_binary(SYM_LE, hi_t, lhs))
                nodes.append(_FNode(FM_LIT, -1, -1, lo_lit))
                var lo_nid = len(nodes) - 1
                nodes.append(_FNode(FM_LIT, -1, -1, hi_lit))
                var hi_nid = len(nodes) - 1
                nodes.append(_FNode(FM_AND, lo_nid, hi_nid, dummy))
                vals.append(len(nodes) - 1)
                expect_operand = False
                continue

            var rhs = _parse_term(arena, toks, pos, bindings, free_upper_as_var)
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


def _parse_tptp_stream(
    mut arena: TermArena,
    src: String,
    tptp_root: String,
    mut loaded_files: Dict[String, Bool],
    mut goal_clauses: List[List[Literal]],
    mut axioms: List[AxiomDef],
    mut prob_name: String,
    mut found_conj: Bool,
    mut has_explicit_axioms: Bool,
    load_includes: Bool,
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
            if load_includes and tptp_root.byte_length() > 0:
                var full = String(tptp_root, "/", rel_path)
                if full not in loaded_files:
                    loaded_files[full] = True
                    has_explicit_axioms = True
                    var ax_src: String
                    with open(full, "r") as f:
                        ax_src = f.read()
                    _parse_tptp_stream(
                        arena, ax_src, tptp_root, loaded_files,
                        goal_clauses, axioms, prob_name, found_conj, has_explicit_axioms, False,
                    )
            continue

        if toks[pos].kind == TOK_IDENT and (toks[pos].text == "fof" or toks[pos].text == "cnf"):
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
                free_upper_as_var=(not is_conj and not is_neg_conj),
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
                    else:
                        _expand_lgen_clause(arena, name, cnf[i], axioms)
            continue

        raise Error(String("TPTP parser: unexpected top-level token '", toks[pos].text, "'"))


def parse_tptp_conjecture(
    mut arena: TermArena,
    src: String,
) raises -> Tuple[String, List[List[Literal]]]:
    """Parse an in-memory MetiTarski TPTP conjecture string (backward-compatible helper)."""
    var loaded = Dict[String, Bool]()
    var goal_clauses = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    _parse_tptp_stream(arena, src, "", loaded, goal_clauses, axioms, prob_name, found_conj, has_ax, False)
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in source")
    return (prob_name, goal_clauses^)


def parse_tptp_file(
    mut arena: TermArena,
    path: String,
    tptp_root: String = "",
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
    var goal_clauses = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    _parse_tptp_stream(arena, src, root, loaded, goal_clauses, axioms, prob_name, found_conj, has_ax, True)
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in file")
    return ParsedProblem(prob_name, goal_clauses^, axioms^, has_ax)
