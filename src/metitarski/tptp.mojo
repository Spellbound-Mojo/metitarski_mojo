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
import fp
from fp.adt import Cases, Choice, Data, Value
from fp.data import Result, Ok, Err
from apn_mojo import Integer
from .term import (
    TermArena, TermId, SymId, VarId,
    KIND_VAR, KIND_RAT, KIND_APP, NO_TERM,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_EXP, SYM_LN, SYM_LOG, SYM_SIN, SYM_COS, SYM_TAN,
    SYM_ARCSIN, SYM_ARCCOS, SYM_ARCTAN,
    SYM_SINH, SYM_COSH, SYM_TANH,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_ABS, SYM_MIN, SYM_MAX, SYM_PI,
    SYM_FIRST_USER,
)
from .clause import (
    Literal, MTProof, ProofId, NO_PROOF,
    INF_AXIOM, INF_ASSUME, INF_ARITH, INF_EQUALITY,
    inf_rule_name,
)
from .axioms import AxiomDef
from .formula import (
    FNode, ParsedProblem,
    FM_LIT, FM_NOT, FM_AND, FM_OR, FM_IMP, FM_IFF, FM_TRUE, FM_FALSE,
    FM_FORALL, FM_EXISTS,
    parse_exact_rational, formula_to_cnf, skolemize_and_cnf, split_goal_formula,
    lookup_builtin_fn_sym, builtin_fn_arity,
)
from .smt2 import parse_smt2_conjecture, parse_smt2_conjecture_with_includes, format_smt2_clauses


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
comptime TOK_XOR: UInt8 = 29      # <~>
comptime TOK_NAND: UInt8 = 30     # ~&
comptime TOK_NOR: UInt8 = 31      # ~|


@fieldwise_init
struct TPTPSourceLocation(Copyable, Movable):
    var offset: Int
    var line: Int
    var column: Int


@fieldwise_init
struct TPTPUnexpectedCharacter(Copyable, Movable):
    var location: TPTPSourceLocation
    var character: String


@fieldwise_init
struct TPTPUnterminatedComment(Copyable, Movable):
    var location: TPTPSourceLocation


@fieldwise_init
struct TPTPUnterminatedString(Copyable, Movable):
    var location: TPTPSourceLocation


@fieldwise_init
struct TPTPParserFailure(Copyable, Movable):
    var reason: String


struct TPTPError(Data):
    comptime Layer[R: Value] = Cases[
        TPTPUnexpectedCharacter, TPTPUnterminatedComment, TPTPUnterminatedString, TPTPParserFailure
    ]


comptime TPTPConjecture = Tuple[String, List[List[Literal]]]
comptime TPTPParseResult = Result[TPTPConjecture, Choice[TPTPError]]


def _unexpected_char_message(error: TPTPUnexpectedCharacter) -> String:
    return String(
        t"TPTP lexer: unexpected character '{error.character}' at line {error.location.line}, "
        t"column {error.location.column}"
    )


def _unterminated_comment_message(error: TPTPUnterminatedComment) -> String:
    return String(
        t"TPTP lexer: unterminated block comment at line {error.location.line}, "
        t"column {error.location.column}"
    )


def _unterminated_string_message(error: TPTPUnterminatedString) -> String:
    return String(
        t"TPTP lexer: unterminated quoted string at line {error.location.line}, "
        t"column {error.location.column}"
    )


def _parser_failure_message(error: TPTPParserFailure) -> String:
    return error.reason


def tptp_error_message(error: Choice[TPTPError]) -> String:
    return fp.match(
        error, _unexpected_char_message, _unterminated_comment_message,
        _unterminated_string_message, _parser_failure_message,
    )


def _unexpected_char_location(error: TPTPUnexpectedCharacter) -> Optional[TPTPSourceLocation]:
    return error.location.copy()


def _unterminated_comment_location(error: TPTPUnterminatedComment) -> Optional[TPTPSourceLocation]:
    return error.location.copy()


def _unterminated_string_location(error: TPTPUnterminatedString) -> Optional[TPTPSourceLocation]:
    return error.location.copy()


def _parser_failure_location(error: TPTPParserFailure) -> Optional[TPTPSourceLocation]:
    return None


def tptp_error_location(error: Choice[TPTPError]) -> Optional[TPTPSourceLocation]:
    return fp.match(
        error, _unexpected_char_location, _unterminated_comment_location,
        _unterminated_string_location, _parser_failure_location,
    )


def _source_location(src: String, offset: Int) -> TPTPSourceLocation:
    var line = 1
    var column = 1
    var bytes = src.as_bytes()
    for i in range(offset):
        if bytes[i] == UInt8(ord("\n")):
            line += 1
            column = 1
        else:
            column += 1
    return TPTPSourceLocation(offset, line, column)


@fieldwise_init
struct _Token(Copyable, Movable):
    var kind: UInt8
    var text: String


comptime _TPTPTokenizeResult = Result[List[_Token], Choice[TPTPError]]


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


def _tokenize_checked(src: String) -> _TPTPTokenizeResult:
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
            var start = i
            i += 2
            var closed = False
            while i + 1 < n:
                if b[i] == UInt8(ord("*")) and b[i + 1] == UInt8(ord("/")):
                    closed = True
                    i += 2
                    break
                i += 1
            if not closed:
                var error: Choice[TPTPError] = TPTPUnterminatedComment(_source_location(src, start))
                return Err(error^)
            continue
        if c == UInt8(ord("'")):
            var start = i
            i += 1
            var qs = String()
            while i < n and b[i] != UInt8(ord("'")):
                if b[i] == UInt8(ord("\\")) and i + 1 < n and (b[i + 1] == UInt8(ord("'")) or b[i + 1] == UInt8(ord("\\"))):
                    qs += chr(Int(b[i + 1]))
                    i += 2
                else:
                    qs += chr(Int(b[i]))
                    i += 1
            toks.append(_Token(TOK_STRING, qs^))
            if i >= n:
                var error: Choice[TPTPError] = TPTPUnterminatedString(_source_location(src, start))
                return Err(error^)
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
        if c == UInt8(ord("<")) and i + 2 < n and b[i + 1] == UInt8(ord("~")) and b[i + 2] == UInt8(ord(">")):
            toks.append(_Token(TOK_XOR, "<~>"))
            i += 3
            continue
        if c == UInt8(ord("~")) and i + 1 < n and b[i + 1] == UInt8(ord("&")):
            toks.append(_Token(TOK_NAND, "~&"))
            i += 2
            continue
        if c == UInt8(ord("~")) and i + 1 < n and b[i + 1] == UInt8(ord("|")):
            toks.append(_Token(TOK_NOR, "~|"))
            i += 2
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
            var error: Choice[TPTPError] = TPTPUnexpectedCharacter(
                _source_location(src, i), String(chr(Int(c)))
            )
            return Err(error^)
        i += 1
    toks.append(_Token(TOK_EOF, ""))
    return Ok(toks^)


def _raise_token_error(var error: Choice[TPTPError]) raises -> List[_Token]:
    raise Error(tptp_error_message(error))


def _tokenize(src: String) raises -> List[_Token]:
    return _tokenize_checked(src).value_or(_raise_token_error)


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
                vals.append(arena.mk_rat(parse_exact_rational(toks[pos].text)))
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
                    if name == "pi":
                        raise Error("TPTP term parser: 'pi' takes 0 arguments")
                    var sym_opt = lookup_builtin_fn_sym(name)
                    var sym: SymId
                    if sym_opt:
                        sym = sym_opt.value()
                    elif name == "neg" or name.startswith("__tptp_"):
                        sym = arena.intern_sym(String("__tptp_u_", name))
                    else:
                        sym = arena.intern_sym(name)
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
                    elif Bool(lookup_builtin_fn_sym(name)):
                        raise Error(String("TPTP term parser: built-in function '", name, "' cannot be used as a 0-ary constant"))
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
                        var sname = String("__tptp_u_", name) if (name == "neg" or name.startswith("__tptp_")) else name
                        var s = arena.intern_sym(sname, is_skolem=True)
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
                    if sym < SYM_FIRST_USER:
                        var exp_ar = builtin_fn_arity(sym)
                        if ar != exp_ar:
                            raise Error(
                                String(
                                    "TPTP term parser: built-in '",
                                    arena.sym_names[Int(sym)],
                                    "' requires ",
                                    exp_ar,
                                    " argument(s), got ",
                                    ar,
                                )
                            )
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
comptime FOP_QUANT: UInt8 = 7
comptime FOP_XOR: UInt8 = 8
comptime FOP_RIMP: UInt8 = 9
comptime FOP_NOR: UInt8 = 10
comptime FOP_NAND: UInt8 = 11


@fieldwise_init
struct _QuantFrame(Copyable, Movable):
    var is_forall: Bool
    var vname: String
    var vid: VarId
    var had_prev: Bool
    var prev_tid: TermId


def _fop_prec(op: UInt8) -> Int:
    # Matches MetiTarski `Syntax/mt.grm:31-36`: quantifiers have lowest precedence so
    # unparenthesized `! [X] : A => B` scopes `X` over `A => B`.
    if op == FOP_QUANT:
        return 5
    if op == FOP_IFF or op == FOP_XOR:
        return 10
    if op == FOP_IMP or op == FOP_RIMP:
        return 20
    if op == FOP_OR or op == FOP_NOR:
        return 30
    if op == FOP_AND or op == FOP_NAND:
        return 40
    if op == FOP_NOT:
        return 50
    return 0


def _apply_fop(
    mut nodes: List[FNode],
    op: UInt8,
    mut vals: List[Int],
    mut q_stack: List[_QuantFrame],
    mut bindings: Dict[String, TermId],
) raises:
    var dummy = Literal(False, 0)
    if op == FOP_NOT:
        var a = vals.pop()
        nodes.append(FNode(FM_NOT, a, -1, dummy))
        vals.append(len(nodes) - 1)
    elif op == FOP_QUANT:
        var qf = q_stack.pop()
        var body = vals.pop()
        nodes.append(
            FNode(FM_FORALL if qf.is_forall else FM_EXISTS, body, -1, dummy, qf.vid, qf.vname)
        )
        vals.append(len(nodes) - 1)
        if qf.had_prev:
            bindings[qf.vname] = qf.prev_tid
        else:
            _ = bindings.pop(qf.vname)
    elif op == FOP_RIMP:
        # Reverse implication `A <= B` is `B => A`.
        var b = vals.pop()
        var a = vals.pop()
        nodes.append(FNode(FM_IMP, b, a, dummy))
        vals.append(len(nodes) - 1)
    elif op == FOP_XOR:
        # Non-equivalence `A <~> B` is `~(A <=> B)`.
        var b = vals.pop()
        var a = vals.pop()
        nodes.append(FNode(FM_IFF, a, b, dummy))
        var iff_id = len(nodes) - 1
        nodes.append(FNode(FM_NOT, iff_id, -1, dummy))
        vals.append(len(nodes) - 1)
    elif op == FOP_NAND:
        # NAND `A ~& B` is `~(A & B)`.
        var b = vals.pop()
        var a = vals.pop()
        nodes.append(FNode(FM_AND, a, b, dummy))
        var and_id = len(nodes) - 1
        nodes.append(FNode(FM_NOT, and_id, -1, dummy))
        vals.append(len(nodes) - 1)
    elif op == FOP_NOR:
        # NOR `A ~| B` is `~(A | B)`.
        var b = vals.pop()
        var a = vals.pop()
        nodes.append(FNode(FM_OR, a, b, dummy))
        var or_id = len(nodes) - 1
        nodes.append(FNode(FM_NOT, or_id, -1, dummy))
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
        nodes.append(FNode(kind, a, b, dummy))
        vals.append(len(nodes) - 1)


def _is_cmp_tok(k: UInt8) -> Bool:
    return k == TOK_LE or k == TOK_LT or k == TOK_GE or k == TOK_GT or k == TOK_EQ or k == TOK_NEQ or k == TOK_COLON


def _looks_like_term_start(toks: List[_Token], pos: Int) -> Bool:
    """Look ahead past leading `(` to see if a comparison or `:` interval operator follows.

    A parenthesized expression containing any comparison (`<=`, `=`, `:`, ...), `$true`/`$false`,
    or formula connective inside `depth > 0` is a formula, NOT a term — so `(0 <= X) <= (1 <= X)`
    is properly parsed as reverse implication `FOP_RIMP` between two formulas.
    """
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
            if (
                k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF
                or k == TOK_XOR or k == TOK_NAND or k == TOK_NOR
                or k == TOK_DOT or k == TOK_EOF
            ):
                return False
        else:
            if (
                _is_cmp_tok(k)
                or k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF
                or k == TOK_XOR or k == TOK_NAND or k == TOK_NOR
                or k == TOK_TILDE or k == TOK_BANG or k == TOK_QUEST
                or (
                    k == TOK_IDENT
                    and (
                        toks[i].text == "$true"
                        or toks[i].text == "$false"
                        or toks[i].text == "lgen"
                        or toks[i].text == "interval"
                    )
                )
            ):
                return False
        i += 1
    return False


def _parse_formula(
    mut arena: TermArena,
    toks: List[_Token],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
    mut nodes: List[FNode],
    is_conjecture: Bool = True,
    free_upper_as_var: Bool = False,
    reject_free_upper: Bool = False,
    expand_interval: Bool = True,
) raises -> Int:
    """Iterative parser for a TPTP FOF/CNF formula (quantifiers, intervals, connectives, comparisons, lgen)."""
    var vals = List[Int]()
    var ops = List[UInt8]()
    var q_stack = List[_QuantFrame]()
    var expect_operand = True
    var depth = 0
    var dummy = Literal(False, 0)

    while pos < len(toks):
        var k = toks[pos].kind
        if expect_operand:
            # Quantifiers: build explicit `FM_FORALL` / `FM_EXISTS` nodes with scoped
            # placeholder variables so polarity-aware NNF + Skolemization handles
            # negation, implication LHS, `<=>`, and alternating quantifiers faithfully.
            if k == TOK_BANG or k == TOK_QUEST:
                var is_univ = (k == TOK_BANG)
                pos += 1
                if toks[pos].kind != TOK_LBRACK:
                    raise Error("TPTP parser: expected '[' after quantifier")
                pos += 1
                while pos < len(toks) and toks[pos].kind != TOK_RBRACK:
                    if toks[pos].kind == TOK_IDENT:
                        var vname = toks[pos].text
                        var had_prev = vname in bindings
                        var prev_tid = bindings[vname] if had_prev else TermId(0)
                        var vid = arena.fresh_var()
                        bindings[vname] = arena.mk_var(vid)
                        ops.append(FOP_QUANT)
                        q_stack.append(_QuantFrame(is_univ, vname, vid, had_prev, prev_tid))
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
                nodes.append(FNode(FM_TRUE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
                pos += 1
                expect_operand = False
                continue
            if k == TOK_IDENT and toks[pos].text == "$false":
                nodes.append(FNode(FM_FALSE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
                pos += 1
                expect_operand = False
                continue
            if k == TOK_LPAREN and not _looks_like_term_start(toks, pos):
                ops.append(FOP_LPAREN)
                depth += 1
                pos += 1
                continue

            # Parse an atomic comparison `lhs CMP rhs`, MetiTarski interval `lhs : (= a, b =)`,
            # or general predicate/proposition atom (`Syntax/mt.grm:93, 108`, e.g. `lgen(...)`,
            # `interval(...)`, `$real(X)`, `$int(2)`, `p(X)`).
            var lhs = _parse_term(arena, toks, pos, bindings, free_upper_as_var, reject_free_upper)
            if pos >= len(toks) or not _is_cmp_tok(toks[pos].kind):
                if arena.is_app(lhs):
                    var lsym = arena.nodes[Int(lhs)].sym
                    if (lsym != SYM_ADD and lsym != SYM_SUB and lsym != SYM_MUL
                            and lsym != SYM_DIV and lsym != SYM_NEG and lsym != SYM_POW):
                        nodes.append(FNode(FM_LIT, -1, -1, Literal(False, lhs)))
                        vals.append(len(nodes) - 1)
                        expect_operand = False
                        continue
                var got = toks[pos].text if pos < len(toks) else "<eof>"
                raise Error(String("TPTP parser: expected comparison operator, got '", got, "'"))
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
                    nodes.append(FNode(FM_LIT, -1, -1, lo_lit))
                    var lo_nid = len(nodes) - 1
                    nodes.append(FNode(FM_LIT, -1, -1, hi_lit))
                    var hi_nid = len(nodes) - 1
                    nodes.append(FNode(FM_AND, lo_nid, hi_nid, dummy))
                    vals.append(len(nodes) - 1)
                else:
                    # Faithful first-class `interval(r1, lo, r2, hi, x)` predicate (`general.ax`).
                    var r1 = arena.mk_int(0 if lo_closed else 1)
                    var r2 = arena.mk_int(0 if hi_closed else 1)
                    var iv_sym = arena.intern_sym("interval")
                    var iv_args: List[TermId] = [r1, lo_t, r2, hi_t, lhs]
                    nodes.append(FNode(FM_LIT, -1, -1, Literal(False, arena.mk_app(iv_sym, iv_args))))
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
            nodes.append(FNode(FM_LIT, -1, -1, lit))
            vals.append(len(nodes) - 1)
            expect_operand = False
        else:
            if (
                k == TOK_AMP or k == TOK_PIPE or k == TOK_IMPLIES or k == TOK_IFF
                or k == TOK_LE or k == TOK_XOR or k == TOK_NAND or k == TOK_NOR
            ):
                var op: UInt8
                if k == TOK_AMP:
                    op = FOP_AND
                elif k == TOK_PIPE:
                    op = FOP_OR
                elif k == TOK_IMPLIES:
                    op = FOP_IMP
                elif k == TOK_LE:
                    op = FOP_RIMP
                elif k == TOK_XOR:
                    op = FOP_XOR
                elif k == TOK_NAND:
                    op = FOP_NAND
                elif k == TOK_NOR:
                    op = FOP_NOR
                else:
                    op = FOP_IFF
                var prec = _fop_prec(op)
                var right_assoc = (op == FOP_IMP)
                while len(ops) > 0 and ops[len(ops) - 1] != FOP_LPAREN:
                    var top = ops[len(ops) - 1]
                    var tp = _fop_prec(top)
                    if tp > prec or (tp == prec and not right_assoc):
                        _apply_fop(nodes, ops.pop(), vals, q_stack, bindings)
                    else:
                        break
                ops.append(op)
                pos += 1
                expect_operand = True
            elif k == TOK_RPAREN and depth > 0:
                while len(ops) > 0 and ops[len(ops) - 1] != FOP_LPAREN:
                    _apply_fop(nodes, ops.pop(), vals, q_stack, bindings)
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
        _apply_fop(nodes, top, vals, q_stack, bindings)
    if len(vals) != 1:
        raise Error("TPTP formula parser: invalid formula")
    return vals[0]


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
    # Preserve any constant-0 / constant-1 `lgen` literals in the same clause rather than overwriting them.
    var c_le = List[Literal](capacity=len(fixed_lits))
    var c_lt = List[Literal](capacity=len(fixed_lits))
    for i in range(len(fixed_lits)):
        var lit = fixed_lits[i]
        if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_LGEN and arena.nodes[Int(lit.atom)].arity == 3:
            var r_arg = arena.arg(lit.atom, 0)
            var a = arena.arg(lit.atom, 1)
            var b = arena.arg(lit.atom, 2)
            if arena.is_rat(r_arg):
                var rv = arena.rat_value(r_arg)
                var fixed_l = Literal(lit.negated, arena.mk_binary(SYM_LE, a, b)) if rv.sign() == 0 else Literal(not lit.negated, arena.mk_binary(SYM_LE, b, a))
                c_le.append(fixed_l)
                c_lt.append(fixed_l)
            else:
                c_le.append(Literal(lit.negated, arena.mk_binary(SYM_LE, a, b)))
                c_lt.append(Literal(not lit.negated, arena.mk_binary(SYM_LE, b, a)))
        else:
            c_le.append(lit)
            c_lt.append(lit)
    out.append(AxiomDef(String(name, "_le"), c_le^))
    out.append(AxiomDef(String(name, "_lt"), c_lt^))


def _expand_const_lgen_clause(mut arena: TermArena, lits: List[Literal]) -> List[Literal]:
    """Expand any constant-0 / constant-1 `lgen(0/1, A, B)` literals in a goal/hypothesis clause."""
    var out = List[Literal](capacity=len(lits))
    for i in range(len(lits)):
        var lit = lits[i]
        if arena.is_app(lit.atom) and arena.nodes[Int(lit.atom)].sym == SYM_LGEN and arena.nodes[Int(lit.atom)].arity == 3:
            var r_arg = arena.arg(lit.atom, 0)
            if arena.is_rat(r_arg):
                var rv = arena.rat_value(r_arg)
                var a = arena.arg(lit.atom, 1)
                var b = arena.arg(lit.atom, 2)
                if rv.sign() == 0:
                    out.append(Literal(lit.negated, arena.mk_binary(SYM_LE, a, b)))
                else:
                    out.append(Literal(not lit.negated, arena.mk_binary(SYM_LE, b, a)))
                continue
        out.append(lit)
    return out^


def _dirname(path: String) -> String:
    var b = path.as_bytes()
    var last = -1
    for i in range(len(b)):
        if b[i] == UInt8(ord("/")):
            last = i
    if last <= 0:
        return "."
    return _slice_str(b, 0, last)


def _include_to_covered_fns(inc: String, mut covered: Dict[String, Bool]):
    """MetiTarski `metis.sml:899-920` `includeToFn`: map an include path to covered functions
    (order-sensitive: e.g. `arccos` before `cos`, `cosh` before `cos`, `minmax` -> `min` + `max`).
    """
    if "pi" in inc:
        covered["pi"] = True
    elif "abs" in inc:
        covered["abs"] = True
    elif "arccos" in inc:
        covered["arccos"] = True
    elif "arcsin" in inc:
        covered["arcsin"] = True
    elif "arctan" in inc:
        covered["arctan"] = True
    elif "cosh" in inc:
        covered["cosh"] = True
    elif "sinh" in inc:
        covered["sinh"] = True
    elif "tanh" in inc:
        covered["tanh"] = True
    elif "cos" in inc:
        covered["cos"] = True
    elif "sin" in inc:
        covered["sin"] = True
    elif "tan" in inc:
        covered["tan"] = True
    elif "cbrt" in inc:
        covered["cbrt"] = True
    elif "exp" in inc:
        covered["exp"] = True
    elif "ln" in inc:
        covered["ln"] = True
    elif "log" in inc:
        covered["log"] = True
    elif "pow" in inc:
        covered["pow"] = True
    elif "sqrt" in inc:
        covered["sqrt"] = True
    elif "minmax" in inc:
        covered["min"] = True
        covered["max"] = True
    elif "Bessel" in inc:
        covered["besselJ"] = True
    elif "nthrt" in inc:
        covered["nthrt"] = True


def _tptp_unescape_sym(name: String) -> String:
    """Inverse of `_parse_term`'s `__tptp_u_` escaping for TSTP output and warnings."""
    if name.startswith("__tptp_u_"):
        return String(name[byte=9:])
    return name


def _collect_clause_fn_names(
    arena: TermArena,
    clauses: List[List[Literal]],
    mut used_fns: Dict[String, Bool],
    mut user_fns: Dict[String, Bool],
):
    """Iteratively collect all function symbol names appearing in argument positions of `clauses`."""
    var stack = List[TermId]()
    var seen = Dict[TermId, Bool]()
    for ci in range(len(clauses)):
        for li in range(len(clauses[ci])):
            var atom = clauses[ci][li].atom
            if arena.is_app(atom):
                ref anode = arena.nodes[Int(atom)]
                var astart = Int(anode.data)
                for k in range(Int(anode.arity)):
                    stack.append(arena.arg_pool[astart + k])
    while len(stack) > 0:
        var cur = stack.pop()
        if cur in seen:
            continue
        seen[cur] = True
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_APP:
            var sym = node.sym
            var ar = Int(node.arity)
            var raw_name = arena.sym_names[Int(sym)]
            var name = _tptp_unescape_sym(raw_name) if sym >= SYM_FIRST_USER else raw_name
            if sym == SYM_PI:
                used_fns["pi"] = True
            elif ar > 0:
                used_fns[name] = True
                if (sym >= SYM_FIRST_USER and not arena.is_skolem_sym(sym)
                        and not name.startswith("sko")
                        and name != "pow" and name != "besselJ"):
                    user_fns[name] = True
            var start = Int(node.data)
            for k in range(ar):
                stack.append(arena.arg_pool[start + k])


def _check_missing_includes(
    arena: TermArena,
    goal_clauses: List[List[Literal]],
    included_paths: List[String],
    axioms: List[AxiomDef] = List[AxiomDef](),
) -> List[String]:
    """MetiTarski 2.4 `metis.sml:939-993` `warnOnMissingIncludes` & `warn_on_functions`:
    warn on missing `Axioms/general.ax`, missing direct & transitive special-function axiom includes,
    and unrecognized non-Skolem function names (e.g. `atan` vs `arctan`).
    """
    var warnings = List[String]()
    var used_fns = Dict[String, Bool]()
    var user_fns = Dict[String, Bool]()
    _collect_clause_fn_names(arena, goal_clauses, used_fns, user_fns)

    if len(included_paths) > 0:
        var covered = Dict[String, Bool]()
        var has_general = False
        for ii in range(len(included_paths)):
            if "general" in included_paths[ii]:
                has_general = True
            _include_to_covered_fns(included_paths[ii], covered)
        if not has_general:
            warnings.append("Warning: Axioms/general.ax not included.")

        var main_fns: List[String] = [
            "abs", "arccos", "arcsin", "arctan",
            "cosh", "sinh", "tanh", "cos", "sin", "tan",
            "cbrt", "exp", "ln", "log", "pow", "sqrt",
            "pi", "min", "max", "besselJ", "nthrt",
        ]
        for mi in range(len(main_fns)):
            var k = main_fns[mi]
            if k in used_fns and k not in covered:
                warnings.append(String("Warning: conjecture uses '", k, "' but no matching Axiom file was included."))

        var dep_pairs: List[Tuple[String, String]] = [
            ("arccos", "arcsin"),
            ("arccos", "pi"),
            ("arccos", "sqrt"),
            ("arcsin", "sqrt"),
            ("log", "ln"),
            ("pow", "ln"),
            ("pow", "exp"),
        ]
        for di in range(len(dep_pairs)):
            var parent_fn = dep_pairs[di][0]
            var dep_fn = dep_pairs[di][1]
            if parent_fn in used_fns and dep_fn not in covered:
                warnings.append(
                    String("Warning: '", dep_fn, "' axiom file needed by '", parent_fn, "' was not included.")
                )

    # `warn_on_functions` (`metis.sml:975-993`): flag unrecognized non-Skolem functions
    # that are not defined in any problem/included axiom.
    if len(user_fns) > 0:
        var ax_fns = Dict[String, Bool]()
        var dummy_used = Dict[String, Bool]()
        var ax_cls = List[List[Literal]](capacity=len(axioms))
        for ai in range(len(axioms)):
            ax_cls.append(axioms[ai].lits.copy())
        _collect_clause_fn_names(arena, ax_cls, dummy_used, ax_fns)
        var unknown = List[String]()
        for uf in user_fns:
            if uf not in ax_fns:
                unknown.append(uf)
        if len(unknown) > 0:
            var ulist = String()
            for ui in range(len(unknown)):
                if ui > 0:
                    ulist += ", "
                ulist += unknown[ui]
            warnings.append(String("Warning: Unrecognized Special Functions: ", ulist))

    return warnings^


def _parse_tptp_stream(
    mut arena: TermArena,
    var toks: List[_Token],
    tptp_root: String,
    mut loaded_files: Dict[String, Bool],
    mut included_paths: List[String],
    mut goal_clauses: List[List[Literal]],
    mut subgoal_clauses: List[List[List[Literal]]],
    mut ground_hyps: List[List[Literal]],
    mut axioms: List[AxiomDef],
    mut prob_name: String,
    mut found_conj: Bool,
    mut has_explicit_axioms: Bool,
    load_includes: Bool,
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
    is_included_file: Bool = False,
) raises:
    var pos = 0

    while pos < len(toks) and toks[pos].kind != TOK_EOF:
        if toks[pos].kind == TOK_IDENT and toks[pos].text == "include":
            pos += 1
            if pos >= len(toks) or toks[pos].kind != TOK_LPAREN:
                raise Error("TPTP parser: expected '(' after 'include'")
            pos += 1
            if pos >= len(toks) or toks[pos].kind == TOK_EOF or toks[pos].kind == TOK_RPAREN or toks[pos].kind == TOK_DOT:
                raise Error("TPTP parser: expected include path after 'include('")
            var rel_path = toks[pos].text
            pos += 1
            while pos < len(toks) and toks[pos].kind != TOK_DOT and toks[pos].kind != TOK_EOF:
                pos += 1
            if pos >= len(toks) or toks[pos].kind != TOK_DOT:
                raise Error("TPTP parser: expected '.' closing include")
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
                    var ax_toks = _tokenize(ax_src)
                    _parse_tptp_stream(
                        arena, ax_toks^, tptp_root, loaded_files, included_paths,
                        goal_clauses, subgoal_clauses, ground_hyps, axioms, prob_name,
                        found_conj, has_explicit_axioms,
                        load_includes, reject_free_fof_vars, expand_lgen, True,
                    )
            continue

        if toks[pos].kind == TOK_IDENT and (toks[pos].text == "fof" or toks[pos].text == "cnf"):
            var is_fof = (toks[pos].text == "fof")
            pos += 1
            if pos >= len(toks) or toks[pos].kind != TOK_LPAREN:
                raise Error("TPTP parser: expected '(' after 'fof'/'cnf'")
            pos += 1
            if pos >= len(toks) or toks[pos].kind == TOK_EOF:
                raise Error("TPTP parser: unexpected EOF expecting formula name")
            var name = toks[pos].text
            pos += 1
            if pos >= len(toks) or toks[pos].kind != TOK_COMMA:
                raise Error("TPTP parser: expected ',' after name")
            pos += 1
            if pos >= len(toks) or toks[pos].kind == TOK_EOF:
                raise Error("TPTP parser: unexpected EOF expecting formula role")
            var role = toks[pos].text
            pos += 1
            if pos >= len(toks) or toks[pos].kind != TOK_COMMA:
                raise Error("TPTP parser: expected ',' after role")
            pos += 1

            var is_conj = (role == "conjecture")
            var is_neg_conj = (role == "negated_conjecture")
            var bindings = Dict[String, TermId]()
            var nodes = List[FNode]()
            var root = _parse_formula(
                arena, toks, pos, bindings, nodes,
                is_conjecture=is_conj,
                # In TPTP CNF, uppercase words are ALWAYS universally quantified variables
                # (`Syntax/mt.grm:151`, `Tptp.sml:1543-1560`), including `negated_conjecture`.
                free_upper_as_var=(not is_fof) or (not is_conj and is_included_file),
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
                if is_conj and is_fof:
                    # Faithful MetiTarski 2.4 `Tptp.sml:1601`: split FOF conjecture into
                    # independent subgoals via `Formula.splitGoal`.
                    var sg_roots = split_goal_formula(nodes, root)
                    if len(sg_roots) > 1:
                        for si in range(len(sg_roots)):
                            var sg_cnf = skolemize_and_cnf(arena, nodes, sg_roots[si], True)
                            if expand_lgen:
                                for ci in range(len(sg_cnf)):
                                    sg_cnf[ci] = _expand_const_lgen_clause(arena, sg_cnf[ci])
                            subgoal_clauses.append(sg_cnf^)
                var cnf = skolemize_and_cnf(arena, nodes, root, is_conj)
                for i in range(len(cnf)):
                    if expand_lgen:
                        goal_clauses.append(_expand_const_lgen_clause(arena, cnf[i]))
                    else:
                        goal_clauses.append(cnf[i].copy())
            else:
                var cnf = skolemize_and_cnf(arena, nodes, root, False)
                for i in range(len(cnf)):
                    var is_ground_hyp = not is_included_file
                    if is_ground_hyp:
                        for li in range(len(cnf[i])):
                            if not arena.is_ground(cnf[i][li].atom):
                                is_ground_hyp = False
                                break
                    if is_ground_hyp:
                        var cl_g = _expand_const_lgen_clause(arena, cnf[i]) if expand_lgen else cnf[i].copy()
                        goal_clauses.append(cl_g.copy())
                        ground_hyps.append(cl_g^)
                    elif expand_lgen:
                        has_explicit_axioms = True
                        _expand_lgen_clause(arena, name, cnf[i], axioms)
                    else:
                        has_explicit_axioms = True
                        axioms.append(AxiomDef(name, cnf[i].copy()))
            continue

        raise Error(String("TPTP parser: unexpected top-level token '", toks[pos].text, "'"))


def _parse_tptp_conjecture_tokens(
    mut arena: TermArena,
    var toks: List[_Token],
    reject_free_fof_vars: Bool,
    expand_lgen: Bool,
) raises -> TPTPConjecture:
    var loaded = Dict[String, Bool]()
    var included_paths = List[String]()
    var goal_clauses = List[List[Literal]]()
    var subgoal_clauses = List[List[List[Literal]]]()
    var ground_hyps = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    _parse_tptp_stream(
        arena, toks^, "", loaded, included_paths, goal_clauses, subgoal_clauses, ground_hyps, axioms,
        prob_name, found_conj, has_ax, False, reject_free_fof_vars, expand_lgen,
    )
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in source")
    return (prob_name, goal_clauses^)


def parse_tptp_conjecture(
    mut arena: TermArena,
    src: String,
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
) raises -> TPTPConjecture:
    """Parse an in-memory TPTP conjecture, raising on invalid input during the compatibility period."""
    var toks = _tokenize(src)
    return _parse_tptp_conjecture_tokens(arena, toks^, reject_free_fof_vars, expand_lgen)


def parse_tptp_conjecture_checked(
    mut arena: TermArena,
    src: String,
    reject_free_fof_vars: Bool = True,
    expand_lgen: Bool = True,
) -> TPTPParseResult:
    """Parse a TPTP conjecture with typed errors and source locations for lexer failures."""
    var token_result = _tokenize_checked(src)

    def parse_tokens(var tokens: List[_Token]) {
        mut arena, imm reject_free_fof_vars, imm expand_lgen
    } -> TPTPParseResult:
        try:
            return Ok(_parse_tptp_conjecture_tokens(arena, tokens^, reject_free_fof_vars, expand_lgen))
        except error:
            var failure: Choice[TPTPError] = TPTPParserFailure(String(error))
            return Err(failure^)

    def return_error(var error: Choice[TPTPError]) -> TPTPParseResult:
        return Err(error^)

    return token_result^.fold_owned(parse_tokens, return_error)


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
    var subgoal_clauses = List[List[List[Literal]]]()
    var ground_hyps = List[List[Literal]]()
    var axioms = List[AxiomDef]()
    var prob_name = String("unnamed")
    var found_conj = False
    var has_ax = False
    var toks = _tokenize(src)
    _parse_tptp_stream(
        arena, toks^, root, loaded, included_paths, goal_clauses, subgoal_clauses, ground_hyps, axioms,
        prob_name, found_conj, has_ax, True, reject_free_fof_vars, expand_lgen,
    )
    if not found_conj:
        raise Error("TPTP parser: no conjecture found in file")
    if len(subgoal_clauses) > 1 and len(ground_hyps) > 0:
        for si in range(len(subgoal_clauses)):
            for gi in range(len(ground_hyps)):
                subgoal_clauses[si].append(ground_hyps[gi].copy())
    var warns = _check_missing_includes(arena, goal_clauses, included_paths, axioms)
    return ParsedProblem(prob_name, goal_clauses^, axioms^, has_ax, warns^, subgoal_clauses^)


def parse_smt2_file(
    mut arena: TermArena,
    path: String,
    tptp_root: String = "",
    expand_lgen: Bool = True,
) raises -> ParsedProblem:
    """Read and parse an SMT-LIB2 `.smt2` file, loading any MetiTarski `(set-option includes (...))`
    axiom files (`SMTLIB.sml:138-142`) and running missing-include/unknown-function warnings.
    """
    var src: String
    with open(path, "r") as f:
        src = f.read()
    var parsed_inc = parse_smt2_conjecture_with_includes(arena, src, path)
    var prob = parsed_inc[0].copy()
    var inc_paths = parsed_inc[1].copy()
    if len(inc_paths) == 0:
        var warns = _check_missing_includes(arena, prob.goal_clauses, inc_paths, prob.axioms)
        return ParsedProblem(prob.name, prob.goal_clauses.copy(), prob.axioms.copy(), False, warns^)

    var root = tptp_root
    if root.byte_length() == 0:
        root = _dirname(_dirname(path))
    var loaded = Dict[String, Bool]()
    loaded[path] = True
    var included_paths = List[String]()
    var axioms = List[AxiomDef]()
    var dummy_goals = List[List[Literal]]()
    var dummy_subgoals = List[List[List[Literal]]]()
    var dummy_ghyps = List[List[Literal]]()
    var dummy_name = prob.name
    var dummy_conj = True
    var has_ax = False
    for ii in range(len(inc_paths)):
        var rel = inc_paths[ii]
        included_paths.append(rel)
        var full = rel if rel.startswith("/") else String(root, "/", rel)
        if full not in loaded:
            loaded[full] = True
            has_ax = True
            var ax_src: String
            with open(full, "r") as af:
                ax_src = af.read()
            var ax_toks = _tokenize(ax_src)
            _parse_tptp_stream(
                arena, ax_toks^, root, loaded, included_paths,
                dummy_goals, dummy_subgoals, dummy_ghyps, axioms,
                dummy_name, dummy_conj, has_ax,
                True, True, expand_lgen, True,
            )
    var warns = _check_missing_includes(arena, prob.goal_clauses, included_paths, axioms)
    return ParsedProblem(prob.name, prob.goal_clauses.copy(), axioms^, has_ax, warns^)


# ---------------------------------------------------------------------------
# Standard TSTP CNFRefutation formatter (`metis.sml` `--tstp`)
# ---------------------------------------------------------------------------


def _tstp_rule_name(rule: UInt8) -> String:
    if rule == INF_ASSUME:
        return "negated_conjecture"
    if rule == INF_ARITH:
        return "arithmetic"
    if rule == INF_EQUALITY:
        return "paramodulate"
    var n = inf_rule_name(rule)
    return "inference" if n == "step" else n


def _format_tstp_term(arena: TermArena, tid: TermId) -> String:
    """Iterative TSTP term formatter that unescapes internal `__tptp_u_` user symbol prefixes."""
    var out = String("")
    var stack: List[Tuple[UInt8, String, TermId]] = [(UInt8(1), String(""), tid)]
    while len(stack) > 0:
        var top = stack.pop()
        if top[0] == 0:
            out += top[1]
            continue
        var cur = top[2]
        ref node = arena.nodes[Int(cur)]
        if node.kind == KIND_VAR:
            var vid = Int(node.data)
            if vid < len(arena.var_names) and arena.var_names[vid].byte_length() > 0:
                out += arena.var_names[vid]
            else:
                out += String("V", vid)
        elif node.kind == KIND_RAT:
            var r = arena.rationals[Int(node.data)]
            if r.denominator() == Integer(1):
                out += String(r.numerator())
            else:
                out += String("(", r.numerator(), "/", r.denominator(), ")")
        else:
            var raw_name = arena.sym_names[Int(node.sym)]
            var name = _tptp_unescape_sym(raw_name) if node.sym >= SYM_FIRST_USER else raw_name
            var arity = Int(node.arity)
            var start = Int(node.data)
            if arity == 0:
                out += name
            elif node.sym == SYM_NEG and arity == 1:
                stack.append((UInt8(0), String(")"), NO_TERM))
                stack.append((UInt8(1), String(""), arena.arg_pool[start]))
                stack.append((UInt8(0), String("(-"), NO_TERM))
            elif (node.sym == SYM_ADD or node.sym == SYM_SUB or node.sym == SYM_MUL
                    or node.sym == SYM_DIV or node.sym == SYM_POW
                    or node.sym == SYM_LE or node.sym == SYM_EQ) and arity == 2:
                stack.append((UInt8(0), String(")"), NO_TERM))
                stack.append((UInt8(1), String(""), arena.arg_pool[start + 1]))
                stack.append((UInt8(0), String(" ", name, " "), NO_TERM))
                stack.append((UInt8(1), String(""), arena.arg_pool[start]))
                stack.append((UInt8(0), String("("), NO_TERM))
            else:
                stack.append((UInt8(0), String(")"), NO_TERM))
                for i in range(arity - 1, -1, -1):
                    stack.append((UInt8(1), String(""), arena.arg_pool[start + i]))
                    if i > 0:
                        stack.append((UInt8(0), String(", "), NO_TERM))
                stack.append((UInt8(0), String(name, "("), NO_TERM))
    return out^


def _format_tstp_literal(arena: TermArena, lit: Literal) -> String:
    var s = _format_tstp_term(arena, lit.atom)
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
