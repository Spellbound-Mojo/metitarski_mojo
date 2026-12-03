"""Strictly iterative SMT-LIB2 (`.smt2`) reader & writer for real-arithmetic inequalities.

Implements `parse_smt2_conjecture`, `parse_smt2_file`, and `format_smt2_clauses`
(mirroring MetiTarski 2.4 `SMTLIB.sml`). Re-exported from `metitarski.tptp`.
"""

from std.collections import Dict
from apn_mojo import Integer
from .term import (
    TermArena, TermId, SymId, VarId,
    KIND_VAR, KIND_RAT,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_PI, SYM_FIRST_USER,
)
from .clause import Literal
from .axioms import AxiomDef
from .formula import (
    FNode, ParsedProblem,
    FM_LIT, FM_NOT, FM_AND, FM_OR, FM_IMP, FM_IFF, FM_TRUE, FM_FALSE,
    FM_FORALL, FM_EXISTS,
    parse_exact_rational, formula_to_cnf, skolemize_and_cnf, lookup_builtin_fn_sym,
)


def _is_space(c: UInt8) -> Bool:
    return c == UInt8(ord(" ")) or c == UInt8(ord("\t")) or c == UInt8(ord("\n")) or c == UInt8(ord("\r"))


def _is_digit(c: UInt8) -> Bool:
    return c >= UInt8(ord("0")) and c <= UInt8(ord("9"))


def _slice_str(bytes: Span[UInt8, _], start: Int, end: Int) -> String:
    var out = String()
    for i in range(start, end):
        out += chr(Int(bytes[i]))
    return out^


comptime _STK_LPAREN: UInt8 = 0
comptime _STK_RPAREN: UInt8 = 1
comptime _STK_ATOM: UInt8 = 2
comptime _STK_QUOTED: UInt8 = 3
comptime _STK_STR: UInt8 = 4


@fieldwise_init
struct _SmtTok(Copyable, Movable):
    var kind: UInt8
    var text: String

    def is_lparen(self) -> Bool:
        return self.kind == _STK_LPAREN

    def is_rparen(self) -> Bool:
        return self.kind == _STK_RPAREN

    def is_atom(self, s: String) -> Bool:
        return self.kind == _STK_ATOM and self.text == s


def _smt2_tokenize(src: String) raises -> List[_SmtTok]:
    """Tokenize SMT-LIB2 S-expressions (`; ...` comments, `(`, `)`, `|quoted|`, `"strings"`, atoms)."""
    var b = src.as_bytes()
    var n = len(b)
    var out = List[_SmtTok]()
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
            out.append(_SmtTok(_STK_LPAREN, "("))
            i += 1
            continue
        if c == UInt8(ord(")")):
            out.append(_SmtTok(_STK_RPAREN, ")"))
            i += 1
            continue
        # SMT-LIB2 quoted symbol `|...|` (`SMTLIB.sml:33`).
        if c == UInt8(ord("|")):
            i += 1
            var st = i
            while i < n and b[i] != UInt8(ord("|")):
                i += 1
            if i >= n:
                raise Error("SMT-LIB2 parser: unterminated quoted symbol '|'")
            out.append(_SmtTok(_STK_QUOTED, _slice_str(b, st, i)))
            i += 1
            continue
        # SMT-LIB2 string literal `"..."` (with `""` escape, `SMTLIB.sml:31`).
        if c == UInt8(ord("\"")):
            i += 1
            var s = String()
            var closed = False
            while i < n:
                if b[i] == UInt8(ord("\"")):
                    if i + 1 < n and b[i + 1] == UInt8(ord("\"")):
                        s += "\""
                        i += 2
                        continue
                    i += 1
                    closed = True
                    break
                s += chr(Int(b[i]))
                i += 1
            if not closed:
                raise Error("SMT-LIB2 parser: unterminated string literal")
            out.append(_SmtTok(_STK_STR, s^))
            continue
        var st = i
        while (i < n and not _is_space(b[i]) and b[i] != UInt8(ord("("))
                and b[i] != UInt8(ord(")")) and b[i] != UInt8(ord(";"))
                and b[i] != UInt8(ord("|")) and b[i] != UInt8(ord("\""))):
            i += 1
        out.append(_SmtTok(_STK_ATOM, _slice_str(b, st, i)))
    return out^


def _smt2_skip_sexpr(toks: List[_SmtTok], mut pos: Int) raises:
    if pos >= len(toks):
        return
    if not toks[pos].is_lparen():
        pos += 1
        return
    var depth = 0
    while pos < len(toks):
        if toks[pos].is_lparen():
            depth += 1
        elif toks[pos].is_rparen():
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


@fieldwise_init
struct _SmtTermLetRestore(Copyable, Movable):
    var vname: String
    var had_prev: Bool
    var prev_tid: TermId


comptime _TFRAME_CALL: UInt8 = 0
comptime _TFRAME_LET_BIND: UInt8 = 1
comptime _TFRAME_LET_PAIR: UInt8 = 2
comptime _TFRAME_LET_BODY: UInt8 = 3


struct _SmtTermFrame(Copyable, Movable):
    var kind: UInt8
    var head: String
    var head_quoted: Bool
    var start: Int
    var let_names: List[String]
    var restores: List[_SmtTermLetRestore]

    def __init__(out self, kind: UInt8, head: String, start: Int, head_quoted: Bool = False):
        self.kind = kind
        self.head = head
        self.head_quoted = head_quoted
        self.start = start
        self.let_names = List[String]()
        self.restores = List[_SmtTermLetRestore]()

    def __init__(out self, *, copy: Self):
        self.kind = copy.kind
        self.head = copy.head
        self.head_quoted = copy.head_quoted
        self.start = copy.start
        self.let_names = copy.let_names.copy()
        self.restores = copy.restores.copy()


def _smt2_is_builtin_name(name: String) -> Bool:
    return (
        name == "pi" or name == "+" or name == "-" or name == "*" or name == "/"
        or name == "^" or name == "<=" or name == "=" or name == "lgen"
        or name == "interval" or name == "neg" or Bool(lookup_builtin_fn_sym(name))
    )


def _smt2_intern_user_sym(mut arena: TermArena, tok: _SmtTok, is_skolem: Bool) -> SymId:
    """Intern a user symbol without ever colliding with or tainting built-in `SymId`s."""
    if tok.kind == _STK_QUOTED and _smt2_is_builtin_name(tok.text):
        return arena.intern_sym(String("__smt_q_", tok.text), is_skolem=is_skolem)
    return arena.intern_sym(tok.text, is_skolem=is_skolem)


def _smt2_quote_sym(name: String) -> String:
    """Format a user identifier as a valid SMT-LIB2 simple or `|quoted|` symbol."""
    var b = name.as_bytes()
    if len(b) == 0:
        return "||"
    if (name == "true" or name == "false" or name == "let" or name == "forall"
            or name == "exists" or name == "as" or name == "_" or name == "!"
            or name == "match" or name == "par" or name == "not" or name == "and"
            or name == "or" or name == "=>" or name == "iff" or name == "<=>"
            or name == "xor" or name == "ite" or name == "distinct" or name == "<"
            or name == ">" or name == ">=" or _smt2_is_builtin_name(name)):
        return String("|", name, "|")
    if _is_digit(b[0]) or b[0] == UInt8(ord(".")):
        return String("|", name, "|")
    var simple = True
    for i in range(len(b)):
        var c = b[i]
        var ok = (
            (c >= UInt8(ord("a")) and c <= UInt8(ord("z")))
            or (c >= UInt8(ord("A")) and c <= UInt8(ord("Z")))
            or _is_digit(c)
            or c == UInt8(ord("~")) or c == UInt8(ord("!")) or c == UInt8(ord("@"))
            or c == UInt8(ord("$")) or c == UInt8(ord("%")) or c == UInt8(ord("^"))
            or c == UInt8(ord("&")) or c == UInt8(ord("*")) or c == UInt8(ord("_"))
            or c == UInt8(ord("-")) or c == UInt8(ord("+")) or c == UInt8(ord("="))
            or c == UInt8(ord("<")) or c == UInt8(ord(">")) or c == UInt8(ord("."))
            or c == UInt8(ord("?")) or c == UInt8(ord("/"))
        )
        if not ok:
            simple = False
            break
    if simple:
        return name
    return String("|", name, "|")


def _smt2_parse_term(
    mut arena: TermArena,
    toks: List[_SmtTok],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
) raises -> TermId:
    """Strictly iterative SMT-LIB2 term parser supporting parallel scoped `(let ...)` bindings."""
    var frames = List[_SmtTermFrame]()
    var vals = List[TermId]()

    while True:
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: unexpected EOF in term")
        var tok = toks[pos].copy()

        # Inside `(let ((v1 e1) (v2 e2) ...) body)` binding list:
        if len(frames) > 0 and frames[len(frames) - 1].kind == _TFRAME_LET_BIND:
            if tok.is_rparen():
                pos += 1
                var lfr = frames.pop()
                var n_b = len(lfr.let_names)
                var base = len(vals) - n_b
                var bvals = List[TermId](capacity=n_b)
                for i in range(n_b):
                    bvals.append(vals[base + i])
                for _ in range(n_b):
                    _ = vals.pop()
                var body_fr = _SmtTermFrame(_TFRAME_LET_BODY, "let", len(vals))
                for i in range(n_b):
                    var vn = lfr.let_names[i]
                    var had_prev = vn in bindings
                    var prev_tid = bindings[vn] if had_prev else TermId(0)
                    body_fr.restores.append(_SmtTermLetRestore(vn, had_prev, prev_tid))
                for i in range(n_b):
                    bindings[lfr.let_names[i]] = bvals[i]
                frames.append(body_fr^)
                continue
            elif tok.is_lparen():
                pos += 1
                if pos >= len(toks) or (toks[pos].kind != _STK_ATOM and toks[pos].kind != _STK_QUOTED):
                    raise Error("SMT-LIB2 parser: expected variable name in term let-binding")
                var vname = toks[pos].text
                pos += 1
                ref cur_names = frames[len(frames) - 1].let_names
                for pi in range(len(cur_names)):
                    if cur_names[pi] == vname:
                        raise Error(String("SMT-LIB2 parser: duplicate binding '", vname, "' in let"))
                frames[len(frames) - 1].let_names.append(vname)
                frames.append(_SmtTermFrame(_TFRAME_LET_PAIR, vname, len(vals)))
                continue
            else:
                raise Error(String("SMT-LIB2 parser: expected '(' or ')' in term let-bindings, got '", tok.text, "'"))

        if tok.is_rparen():
            if len(frames) == 0:
                raise Error("SMT-LIB2 parser: unexpected ')' in term")
            pos += 1
            var fr = frames.pop()
            if fr.kind == _TFRAME_LET_PAIR:
                if len(vals) != fr.start + 1:
                    raise Error("SMT-LIB2 parser: let-binding requires exactly 1 term value")
                continue
            if fr.kind == _TFRAME_LET_BODY:
                if len(vals) != fr.start + 1:
                    raise Error("SMT-LIB2 parser: term let-body requires exactly 1 value")
                var ri = len(fr.restores) - 1
                while ri >= 0:
                    var rr = fr.restores[ri].copy()
                    if rr.had_prev:
                        bindings[rr.vname] = rr.prev_tid
                    elif rr.vname in bindings:
                        _ = bindings.pop(rr.vname)
                    ri -= 1
                if len(frames) == 0:
                    return vals.pop()
                continue

            var head = fr.head
            var start = fr.start
            var n_args = len(vals) - start
            var args = List[TermId](capacity=n_args)
            for i in range(n_args):
                args.append(vals[start + i])
            for _ in range(n_args):
                _ = vals.pop()
            var res: TermId
            if fr.head_quoted:
                var qsym = _smt2_intern_user_sym(arena, _SmtTok(_STK_QUOTED, head), is_skolem=False)
                res = arena.mk_app(qsym, args)
            elif head == "+":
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
            elif head == "/":
                if len(args) < 2:
                    raise Error("SMT-LIB2 parser: '/' requires >= 2 arguments")
                var acc = args[0]
                for i in range(1, len(args)):
                    acc = arena.mk_binary(SYM_DIV, acc, args[i])
                res = acc
            elif head == "^":
                if len(args) != 2:
                    raise Error("SMT-LIB2 parser: '^' requires exactly 2 arguments")
                res = arena.mk_binary(SYM_POW, args[0], args[1])
            else:
                var sym_opt = lookup_builtin_fn_sym(head)
                var sym = sym_opt.value() if sym_opt else arena.intern_sym(head)
                res = arena.mk_app(sym, args)
            vals.append(res)
            if len(frames) == 0:
                return vals.pop()
            continue

        if tok.is_lparen():
            pos += 1
            if pos >= len(toks):
                raise Error("SMT-LIB2 parser: empty S-expression in term")
            var htok = toks[pos].copy()
            if htok.kind != _STK_ATOM and htok.kind != _STK_QUOTED:
                raise Error(String("SMT-LIB2 parser: expected function symbol after '(', got '", htok.text, "'"))
            pos += 1
            if htok.is_atom("let"):
                if pos >= len(toks) or not toks[pos].is_lparen():
                    raise Error("SMT-LIB2 parser: expected '(' binding list after term 'let'")
                pos += 1
                frames.append(_SmtTermFrame(_TFRAME_LET_BIND, "let", len(vals)))
            elif htok.is_atom("ite"):
                raise Error("SMT-LIB2 parser: term-valued 'ite' is not supported")
            else:
                frames.append(_SmtTermFrame(_TFRAME_CALL, htok.text, len(vals), head_quoted=(htok.kind == _STK_QUOTED)))
            continue

        if tok.kind == _STK_STR:
            raise Error(String("SMT-LIB2 parser: string literal not allowed in term: '", tok.text, "'"))
        pos += 1
        var atom_tid: TermId
        if tok.kind == _STK_ATOM and _smt2_is_number(tok.text):
            atom_tid = arena.mk_rat(parse_exact_rational(tok.text))
        elif tok.text in bindings:
            atom_tid = bindings[tok.text]
        elif tok.kind == _STK_QUOTED and _smt2_is_builtin_name(tok.text):
            var qk = String("__smt_q_", tok.text)
            if qk in bindings:
                atom_tid = bindings[qk]
            else:
                var s = _smt2_intern_user_sym(arena, tok, is_skolem=True)
                atom_tid = arena.mk_const(s)
        elif tok.is_atom("pi"):
            atom_tid = arena.mk_const(SYM_PI)
        else:
            var s = _smt2_intern_user_sym(arena, tok, is_skolem=True)
            atom_tid = arena.mk_const(s)
        vals.append(atom_tid)
        if len(frames) == 0:
            return vals.pop()


@fieldwise_init
struct _SmtQuantVar(Copyable, Movable):
    var vname: String
    var vid: VarId
    var had_prev: Bool
    var prev_tid: TermId
    var had_form: Bool
    var prev_form: Int


@fieldwise_init
struct _SmtFormLetRestore(Copyable, Movable):
    var vname: String
    var had_term: Bool
    var prev_term: TermId
    var had_form: Bool
    var prev_form: Int


comptime _FFRAME_OP: UInt8 = 0
comptime _FFRAME_LET_BIND: UInt8 = 1
comptime _FFRAME_LET_PAIR_FORM: UInt8 = 2
comptime _FFRAME_LET_BODY: UInt8 = 3


struct _SmtFormFrame(Copyable, Movable):
    var kind: UInt8
    var head: String
    var start: Int
    var qvars: List[_SmtQuantVar]
    var let_term_names: List[String]
    var let_term_vals: List[TermId]
    var let_form_names: List[String]
    var let_restores: List[_SmtFormLetRestore]

    def __init__(out self, kind: UInt8, head: String, start: Int):
        self.kind = kind
        self.head = head
        self.start = start
        self.qvars = List[_SmtQuantVar]()
        self.let_term_names = List[String]()
        self.let_term_vals = List[TermId]()
        self.let_form_names = List[String]()
        self.let_restores = List[_SmtFormLetRestore]()

    def __init__(out self, *, copy: Self):
        self.kind = copy.kind
        self.head = copy.head
        self.start = copy.start
        self.qvars = copy.qvars.copy()
        self.let_term_names = copy.let_term_names.copy()
        self.let_term_vals = copy.let_term_vals.copy()
        self.let_form_names = copy.let_form_names.copy()
        self.let_restores = copy.let_restores.copy()


def _smt2_is_formula_head(tok: _SmtTok) -> Bool:
    if tok.kind != _STK_ATOM:
        return False
    var h = tok.text
    return (
        h == "not" or h == "and" or h == "or" or h == "=>" or h == "iff" or h == "<=>"
        or h == "xor" or h == "forall" or h == "exists"
        or h == "<=" or h == "<" or h == ">=" or h == ">" or h == "=" or h == "distinct"
    )


struct _LookTask(Copyable, Movable):
    var is_combine_let: Bool
    var expr_pos: Int
    var env: Dict[String, Bool]
    var bnames: List[String]

    def __init__(
        out self,
        is_combine_let: Bool,
        expr_pos: Int,
        var env: Dict[String, Bool],
        var bnames: List[String],
    ):
        self.is_combine_let = is_combine_let
        self.expr_pos = expr_pos
        self.env = env^
        self.bnames = bnames^

    def __init__(out self, *, copy: Self):
        self.is_combine_let = copy.is_combine_let
        self.expr_pos = copy.expr_pos
        self.env = copy.env.copy()
        self.bnames = copy.bnames.copy()


def _smt2_looks_like_formula(
    toks: List[_SmtTok],
    pos: Int,
    form_bindings: Dict[String, Int],
) raises -> Bool:
    """Strictly iterative lookahead to distinguish SMT-LIB2 Boolean formulas from Real terms,
    supporting arbitrarily nested parallel `(let ...)` bindings and real- vs Boolean-valued `ite`.
    """
    var base_env = Dict[String, Bool]()
    for entry in form_bindings.items():
        base_env[entry.key] = True

    var work = List[_LookTask]()
    work.append(_LookTask(False, pos, base_env^, List[String]()))
    var results = List[Bool]()
    var steps = 0

    while len(work) > 0 and steps < 512:
        steps += 1
        var task = work.pop()
        if task.is_combine_let:
            var nb = len(task.bnames)
            var base = len(results) - nb
            var new_env = task.env.copy()
            for i in range(nb):
                new_env[task.bnames[i]] = results[base + i]
            for _ in range(nb):
                _ = results.pop()
            work.append(_LookTask(False, task.expr_pos, new_env^, List[String]()))
            continue

        var p = task.expr_pos
        if p >= len(toks):
            results.append(False)
            continue
        ref t = toks[p]
        if t.is_atom("true") or t.is_atom("false"):
            results.append(True)
            continue
        if t.kind == _STK_ATOM and _smt2_is_number(t.text):
            results.append(False)
            continue
        if t.text in task.env:
            results.append(task.env[t.text])
            continue
        if t.is_lparen() and p + 1 < len(toks):
            ref h = toks[p + 1]
            if _smt2_is_formula_head(h):
                results.append(True)
                continue
            if h.is_atom("ite"):
                p += 2
                _smt2_skip_sexpr(toks, p)
                work.append(_LookTask(False, p, task.env.copy(), List[String]()))
                continue
            if h.is_atom("let"):
                p += 2
                if p >= len(toks) or not toks[p].is_lparen():
                    results.append(False)
                    continue
                p += 1
                var bnames = List[String]()
                var rhs_positions = List[Int]()
                var ok_let = True
                while p < len(toks) and not toks[p].is_rparen():
                    if not toks[p].is_lparen():
                        ok_let = False
                        break
                    p += 1
                    if p >= len(toks):
                        ok_let = False
                        break
                    bnames.append(toks[p].text)
                    p += 1
                    rhs_positions.append(p)
                    _smt2_skip_sexpr(toks, p)
                    if p < len(toks) and toks[p].is_rparen():
                        p += 1
                if not ok_let or p >= len(toks) or not toks[p].is_rparen():
                    results.append(False)
                    continue
                p += 1  # now at let body
                work.append(_LookTask(True, p, task.env.copy(), bnames^))
                for ri in range(len(rhs_positions) - 1, -1, -1):
                    work.append(_LookTask(False, rhs_positions[ri], task.env.copy(), List[String]()))
                continue
        results.append(False)

    return results[len(results) - 1] if len(results) > 0 else False


def _smt2_parse_formula(
    mut arena: TermArena,
    toks: List[_SmtTok],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
    mut nodes: List[FNode],
) raises -> Int:
    """Strictly iterative SMT-LIB2 formula parser with quantifiers, `let`, `distinct`,
    `ite`, `xor`, and Boolean `=`.
    """
    var dummy = Literal(False, 0)
    var frames = List[_SmtFormFrame]()
    var vals = List[Int]()
    var form_bindings = Dict[String, Int]()

    while True:
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: unexpected EOF in formula")
        var tok = toks[pos].copy()

        # Inside `(let ((v1 e1) ...) body)` binding list:
        if len(frames) > 0 and frames[len(frames) - 1].kind == _FFRAME_LET_BIND:
            if tok.is_rparen():
                pos += 1
                var lfr = frames.pop()
                var n_f = len(lfr.let_form_names)
                var base = len(vals) - n_f
                var fvals = List[Int](capacity=n_f)
                for i in range(n_f):
                    fvals.append(vals[base + i])
                for _ in range(n_f):
                    _ = vals.pop()

                var body_fr = _SmtFormFrame(_FFRAME_LET_BODY, "let", len(vals))
                # Record restores before applying parallel bindings.
                for i in range(len(lfr.let_term_names)):
                    var vn = lfr.let_term_names[i]
                    var ht = vn in bindings
                    var pt = bindings[vn] if ht else TermId(0)
                    var hf = vn in form_bindings
                    var pf = form_bindings[vn] if hf else -1
                    body_fr.let_restores.append(_SmtFormLetRestore(vn, ht, pt, hf, pf))
                for i in range(n_f):
                    var vn = lfr.let_form_names[i]
                    var ht = vn in bindings
                    var pt = bindings[vn] if ht else TermId(0)
                    var hf = vn in form_bindings
                    var pf = form_bindings[vn] if hf else -1
                    body_fr.let_restores.append(_SmtFormLetRestore(vn, ht, pt, hf, pf))
                # Apply all term & formula bindings simultaneously.
                for i in range(len(lfr.let_term_names)):
                    var vn = lfr.let_term_names[i]
                    bindings[vn] = lfr.let_term_vals[i]
                    if vn in form_bindings:
                        _ = form_bindings.pop(vn)
                for i in range(n_f):
                    var vn = lfr.let_form_names[i]
                    form_bindings[vn] = fvals[i]
                    if vn in bindings:
                        _ = bindings.pop(vn)
                frames.append(body_fr^)
                continue
            elif tok.is_lparen():
                pos += 1
                if pos >= len(toks) or (toks[pos].kind != _STK_ATOM and toks[pos].kind != _STK_QUOTED):
                    raise Error("SMT-LIB2 parser: expected variable name in formula let-binding")
                var vname = toks[pos].text
                pos += 1
                ref lbind_fr = frames[len(frames) - 1]
                for pi in range(len(lbind_fr.let_term_names)):
                    if lbind_fr.let_term_names[pi] == vname:
                        raise Error(String("SMT-LIB2 parser: duplicate binding '", vname, "' in let"))
                for pi in range(len(lbind_fr.let_form_names)):
                    if lbind_fr.let_form_names[pi] == vname:
                        raise Error(String("SMT-LIB2 parser: duplicate binding '", vname, "' in let"))
                if _smt2_looks_like_formula(toks, pos, form_bindings):
                    frames[len(frames) - 1].let_form_names.append(vname)
                    frames.append(_SmtFormFrame(_FFRAME_LET_PAIR_FORM, vname, len(vals)))
                else:
                    var tid = _smt2_parse_term(arena, toks, pos, bindings)
                    if pos >= len(toks) or not toks[pos].is_rparen():
                        raise Error("SMT-LIB2 parser: expected ')' after term let-binding")
                    pos += 1
                    frames[len(frames) - 1].let_term_names.append(vname)
                    frames[len(frames) - 1].let_term_vals.append(tid)
                continue
            else:
                raise Error(String("SMT-LIB2 parser: expected '(' or ')' in formula let-bindings, got '", tok.text, "'"))

        if tok.is_rparen():
            if len(frames) == 0:
                raise Error("SMT-LIB2 parser: unexpected ')' in formula")
            pos += 1
            var fr = frames.pop()
            if fr.kind == _FFRAME_LET_PAIR_FORM:
                if len(vals) != fr.start + 1:
                    raise Error("SMT-LIB2 parser: formula let-binding requires 1 body")
                continue
            if fr.kind == _FFRAME_LET_BODY:
                if len(vals) != fr.start + 1:
                    raise Error("SMT-LIB2 parser: formula let-body requires 1 formula")
                var ri = len(fr.let_restores) - 1
                while ri >= 0:
                    var rr = fr.let_restores[ri].copy()
                    if rr.had_term:
                        bindings[rr.vname] = rr.prev_term
                    elif rr.vname in bindings:
                        _ = bindings.pop(rr.vname)
                    if rr.had_form:
                        form_bindings[rr.vname] = rr.prev_form
                    elif rr.vname in form_bindings:
                        _ = form_bindings.pop(rr.vname)
                    ri -= 1
                if len(frames) == 0:
                    return vals.pop()
                continue

            var head = fr.head
            var start = fr.start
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
                nodes.append(FNode(FM_NOT, items[0], -1, dummy))
                nid = len(nodes) - 1
            elif head == "and" or head == "or":
                var kind = FM_AND if head == "and" else FM_OR
                if len(items) == 0:
                    nodes.append(FNode(FM_TRUE if head == "and" else FM_FALSE, -1, -1, dummy))
                    nid = len(nodes) - 1
                else:
                    var acc = items[0]
                    for i in range(1, len(items)):
                        nodes.append(FNode(kind, acc, items[i], dummy))
                        acc = len(nodes) - 1
                    nid = acc
            elif head == "=>" or head == "iff" or head == "<=>":
                if len(items) < 2:
                    raise Error("SMT-LIB2 parser: '=>'/iff/'<=>' requires >= 2 operands")
                if head == "=>":
                    # Right-associative chain `(=> a b c)` == `a => (b => c)`.
                    var acc = items[len(items) - 1]
                    var ii = len(items) - 2
                    while ii >= 0:
                        nodes.append(FNode(FM_IMP, items[ii], acc, dummy))
                        acc = len(nodes) - 1
                        ii -= 1
                    nid = acc
                else:
                    # SMT-LIB2 `:chainable` Boolean equality/iff: `(a <=> b) & (b <=> c) & ...`.
                    nodes.append(FNode(FM_IFF, items[0], items[1], dummy))
                    var acc = len(nodes) - 1
                    for i in range(1, len(items) - 1):
                        nodes.append(FNode(FM_IFF, items[i], items[i + 1], dummy))
                        var pair_id = len(nodes) - 1
                        nodes.append(FNode(FM_AND, acc, pair_id, dummy))
                        acc = len(nodes) - 1
                    nid = acc
            elif head == "xor":
                if len(items) < 2:
                    raise Error("SMT-LIB2 parser: 'xor' requires >= 2 operands")
                var acc = items[0]
                for i in range(1, len(items)):
                    nodes.append(FNode(FM_IFF, acc, items[i], dummy))
                    var iff_id = len(nodes) - 1
                    nodes.append(FNode(FM_NOT, iff_id, -1, dummy))
                    acc = len(nodes) - 1
                nid = acc
            elif head == "distinct_bool":
                if len(items) < 2:
                    raise Error("SMT-LIB2 parser: 'distinct' requires >= 2 operands")
                if len(items) == 2:
                    nodes.append(FNode(FM_IFF, items[0], items[1], dummy))
                    var iff_id = len(nodes) - 1
                    nodes.append(FNode(FM_NOT, iff_id, -1, dummy))
                    nid = len(nodes) - 1
                else:
                    # By pigeonhole principle, >= 3 Booleans cannot be pairwise distinct.
                    nodes.append(FNode(FM_FALSE, -1, -1, dummy))
                    nid = len(nodes) - 1
            elif head == "ite":
                if len(items) != 3:
                    raise Error("SMT-LIB2 parser: formula 'ite' requires 3 operands")
                # `(ite C A B)` == `(C => A) & (~C => B)`
                nodes.append(FNode(FM_IMP, items[0], items[1], dummy))
                var imp1 = len(nodes) - 1
                nodes.append(FNode(FM_NOT, items[0], -1, dummy))
                var nc = len(nodes) - 1
                nodes.append(FNode(FM_IMP, nc, items[2], dummy))
                var imp2 = len(nodes) - 1
                nodes.append(FNode(FM_AND, imp1, imp2, dummy))
                nid = len(nodes) - 1
            elif head == "forall" or head == "exists":
                if len(items) != 1:
                    raise Error("SMT-LIB2 parser: quantifier requires 1 body")
                var qkind = FM_FORALL if head == "forall" else FM_EXISTS
                var acc = items[0]
                var qi = len(fr.qvars) - 1
                while qi >= 0:
                    var qv = fr.qvars[qi].copy()
                    nodes.append(FNode(qkind, acc, -1, dummy, qv.vid, qv.vname))
                    acc = len(nodes) - 1
                    if qv.had_prev:
                        bindings[qv.vname] = qv.prev_tid
                    elif qv.vname in bindings:
                        _ = bindings.pop(qv.vname)
                    if qv.had_form:
                        form_bindings[qv.vname] = qv.prev_form
                    elif qv.vname in form_bindings:
                        _ = form_bindings.pop(qv.vname)
                    qi -= 1
                nid = acc
            else:
                raise Error(String("SMT-LIB2 parser: unsupported operator '", head, "'"))
            vals.append(nid)
            if len(frames) == 0:
                return vals.pop()
            continue

        if not tok.is_lparen():
            pos += 1
            if tok.is_atom("true"):
                nodes.append(FNode(FM_TRUE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
            elif tok.is_atom("false"):
                nodes.append(FNode(FM_FALSE, -1, -1, dummy))
                vals.append(len(nodes) - 1)
            elif tok.text in form_bindings:
                vals.append(form_bindings[tok.text])
            else:
                raise Error(String("SMT-LIB2 parser: unexpected atomic formula '", tok.text, "'"))
            if len(frames) == 0:
                return vals.pop()
            continue

        pos += 1  # consume `(`
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: empty S-expression in formula")
        var htok = toks[pos].copy()
        var head = htok.text
        pos += 1
        if htok.is_atom("let"):
            if pos >= len(toks) or not toks[pos].is_lparen():
                raise Error("SMT-LIB2 parser: expected '(' binding list after 'let'")
            pos += 1
            frames.append(_SmtFormFrame(_FFRAME_LET_BIND, "let", len(vals)))
            continue
        if htok.kind == _STK_ATOM and (
            head == "not" or head == "and" or head == "or"
            or head == "=>" or head == "iff" or head == "<=>" or head == "xor" or head == "ite"
        ):
            frames.append(_SmtFormFrame(_FFRAME_OP, head, len(vals)))
            continue
        if htok.is_atom("=") and _smt2_looks_like_formula(toks, pos, form_bindings):
            frames.append(_SmtFormFrame(_FFRAME_OP, "iff", len(vals)))
            continue
        if htok.is_atom("distinct"):
            if _smt2_looks_like_formula(toks, pos, form_bindings):
                frames.append(_SmtFormFrame(_FFRAME_OP, "distinct_bool", len(vals)))
                continue
            var d_terms = List[TermId]()
            while pos < len(toks) and not toks[pos].is_rparen():
                d_terms.append(_smt2_parse_term(arena, toks, pos, bindings))
            if pos >= len(toks) or not toks[pos].is_rparen():
                raise Error("SMT-LIB2 parser: expected ')' closing 'distinct'")
            pos += 1
            if len(d_terms) < 2:
                raise Error("SMT-LIB2 parser: 'distinct' requires >= 2 operands")
            var dnid: Int = -1
            for i in range(len(d_terms)):
                for j in range(i + 1, len(d_terms)):
                    var neq_lit = Literal(True, arena.mk_binary(SYM_EQ, d_terms[i], d_terms[j]))
                    nodes.append(FNode(FM_LIT, -1, -1, neq_lit))
                    var lnid = len(nodes) - 1
                    if dnid < 0:
                        dnid = lnid
                    else:
                        nodes.append(FNode(FM_AND, dnid, lnid, dummy))
                        dnid = len(nodes) - 1
            if dnid < 0:
                nodes.append(FNode(FM_TRUE, -1, -1, dummy))
                dnid = len(nodes) - 1
            vals.append(dnid)
            if len(frames) == 0:
                return vals.pop()
            continue
        if htok.is_atom("forall") or htok.is_atom("exists"):
            if pos >= len(toks) or not toks[pos].is_lparen():
                raise Error("SMT-LIB2 parser: expected '(' binder list")
            pos += 1
            var qfr = _SmtFormFrame(_FFRAME_OP, head, len(vals))
            while pos < len(toks) and not toks[pos].is_rparen():
                if not toks[pos].is_lparen():
                    raise Error("SMT-LIB2 parser: expected '(' in binder")
                pos += 1
                if pos >= len(toks) or (toks[pos].kind != _STK_ATOM and toks[pos].kind != _STK_QUOTED):
                    raise Error("SMT-LIB2 parser: expected variable name in binder")
                var vname = toks[pos].text
                pos += 1
                if pos >= len(toks) or not toks[pos].is_atom("Real"):
                    var bad_sort = toks[pos].text if pos < len(toks) else String("<EOF>")
                    raise Error(String("SMT-LIB2 parser: only 'Real' quantifier sort is supported, got '", bad_sort, "'"))
                pos += 1
                if pos >= len(toks) or not toks[pos].is_rparen():
                    raise Error("SMT-LIB2 parser: expected ')' in binder")
                pos += 1
                var had_prev = vname in bindings
                var prev_tid = bindings[vname] if had_prev else TermId(0)
                var had_form = vname in form_bindings
                var prev_form = form_bindings[vname] if had_form else -1
                if had_form:
                    _ = form_bindings.pop(vname)
                var vid = arena.fresh_var()
                bindings[vname] = arena.mk_var(vid)
                qfr.qvars.append(_SmtQuantVar(vname, vid, had_prev, prev_tid, had_form, prev_form))
            if pos >= len(toks) or not toks[pos].is_rparen():
                raise Error("SMT-LIB2 parser: expected ')' closing binder list")
            pos += 1  # consume `)` of binder list
            frames.append(qfr^)
            continue

        # Atomic comparison (`<=`, `<`, `>=`, `>`, `=`), supporting SMT-LIB2 `:chainable` (>= 2 args).
        if htok.kind != _STK_ATOM or (head != "<=" and head != ">=" and head != "<" and head != ">" and head != "="):
            raise Error(String("SMT-LIB2 parser: unsupported predicate '", head, "'"))
        var cmp_terms = List[TermId]()
        while pos < len(toks) and not toks[pos].is_rparen():
            cmp_terms.append(_smt2_parse_term(arena, toks, pos, bindings))
        if pos >= len(toks) or not toks[pos].is_rparen():
            raise Error(String("SMT-LIB2 parser: expected ')' after comparison '", head, "'"))
        pos += 1
        if len(cmp_terms) < 2:
            raise Error(String("SMT-LIB2 parser: comparison '", head, "' requires >= 2 operands"))
        var cnid: Int = -1
        for ci in range(len(cmp_terms) - 1):
            var lhs = cmp_terms[ci]
            var rhs = cmp_terms[ci + 1]
            var lit: Literal
            if head == "<=":
                lit = Literal(False, arena.mk_binary(SYM_LE, lhs, rhs))
            elif head == ">=":
                lit = Literal(False, arena.mk_binary(SYM_LE, rhs, lhs))
            elif head == "<":
                lit = Literal(True, arena.mk_binary(SYM_LE, rhs, lhs))
            elif head == ">":
                lit = Literal(True, arena.mk_binary(SYM_LE, lhs, rhs))
            else:
                lit = Literal(False, arena.mk_binary(SYM_EQ, lhs, rhs))
            nodes.append(FNode(FM_LIT, -1, -1, lit))
            var lnid = len(nodes) - 1
            if cnid < 0:
                cnid = lnid
            else:
                nodes.append(FNode(FM_AND, cnid, lnid, dummy))
                cnid = len(nodes) - 1
        vals.append(cnid)
        if len(frames) == 0:
            return vals.pop()


def parse_smt2_conjecture_with_includes(
    mut arena: TermArena,
    src: String,
    name: String = "smt2_problem",
) raises -> Tuple[ParsedProblem, List[String]]:
    """Parse an SMT-LIB2 (`.smt2`) real-arithmetic problem into negated-goal CNF clauses,
    also collecting any MetiTarski `(set-option includes (f1 f2 ...))` axiom-include paths
    (`SMTLIB.sml:138-142`).
    """
    var toks = _smt2_tokenize(src)
    var pos = 0
    var bindings = Dict[String, TermId]()
    var goal_clauses = List[List[Literal]]()
    var include_paths = List[String]()

    while pos < len(toks):
        if not toks[pos].is_lparen():
            raise Error(String("SMT-LIB2 parser: expected '(' at top level, got '", toks[pos].text, "'"))
        pos += 1
        if pos >= len(toks):
            raise Error("SMT-LIB2 parser: unexpected EOF after '('")
        var cmd_tok = toks[pos].copy()
        var cmd = cmd_tok.text
        pos += 1
        if cmd_tok.is_atom("declare-fun") or cmd_tok.is_atom("declare-const"):
            if pos >= len(toks) or (toks[pos].kind != _STK_ATOM and toks[pos].kind != _STK_QUOTED):
                raise Error(String("SMT-LIB2 parser: expected symbol name after '", cmd, "'"))
            var vtok = toks[pos].copy()
            var vname = vtok.text
            pos += 1
            var is_nullary = True
            if cmd == "declare-fun":
                if pos >= len(toks) or not toks[pos].is_lparen():
                    raise Error("SMT-LIB2 parser: expected '(' argument sort list in declare-fun")
                pos += 1
                while pos < len(toks) and not toks[pos].is_rparen():
                    is_nullary = False
                    if not toks[pos].is_atom("Real"):
                        raise Error(String("SMT-LIB2 parser: only 'Real' sort is supported, got '", toks[pos].text, "'"))
                    pos += 1
                if pos >= len(toks) or not toks[pos].is_rparen():
                    raise Error("SMT-LIB2 parser: expected ')' closing argument sort list")
                pos += 1
            if pos >= len(toks) or not toks[pos].is_atom("Real"):
                var bad_ret = toks[pos].text if pos < len(toks) else String("<EOF>")
                raise Error(String("SMT-LIB2 parser: only 'Real' return sort is supported, got '", bad_ret, "'"))
            pos += 1
            if pos >= len(toks) or not toks[pos].is_rparen():
                raise Error(String("SMT-LIB2 parser: expected ')' closing '", cmd, "'"))
            pos += 1
            # Only bind 0-ary non-builtin constants as Skolem constants; never taint
            # builtin symbols like `pi`, `sin`, `exp` emitted by `SMTLIB.write`!
            var is_builtin = (vtok.kind == _STK_ATOM) and _smt2_is_builtin_name(vname)
            if is_nullary and not is_builtin:
                var sk_sym = _smt2_intern_user_sym(arena, vtok, is_skolem=True)
                var bkey = String("__smt_q_", vname) if (vtok.kind == _STK_QUOTED and _smt2_is_builtin_name(vname)) else vname
                bindings[bkey] = arena.mk_const(sk_sym)
            elif not is_builtin:
                _ = _smt2_intern_user_sym(arena, vtok, is_skolem=False)
        elif cmd_tok.is_atom("set-option"):
            # Support MetiTarski `(set-option includes (fname1 fname2 ...))` and `:includes`.
            if pos < len(toks) and (toks[pos].is_atom("includes") or toks[pos].is_atom(":includes")):
                pos += 1
                if pos < len(toks) and toks[pos].is_lparen():
                    pos += 1
                    while pos < len(toks) and not toks[pos].is_rparen():
                        include_paths.append(toks[pos].text)
                        pos += 1
                    if pos >= len(toks) or not toks[pos].is_rparen():
                        raise Error("SMT-LIB2 parser: expected ')' closing includes list")
                    pos += 1
                elif pos < len(toks) and not toks[pos].is_rparen():
                    include_paths.append(toks[pos].text)
                    pos += 1
                if pos >= len(toks) or not toks[pos].is_rparen():
                    raise Error("SMT-LIB2 parser: expected ')' closing set-option")
                pos += 1
            else:
                var depth = 1
                while pos < len(toks) and depth > 0:
                    if toks[pos].is_lparen():
                        depth += 1
                    elif toks[pos].is_rparen():
                        depth -= 1
                    pos += 1
                if depth != 0:
                    raise Error("SMT-LIB2 parser: unbalanced '(' in set-option")
        elif cmd_tok.is_atom("assert"):
            var nodes = List[FNode]()
            var root = _smt2_parse_formula(arena, toks, pos, bindings, nodes)
            if pos >= len(toks) or not toks[pos].is_rparen():
                raise Error("SMT-LIB2 parser: expected ')' closing assert")
            pos += 1
            var cnf = skolemize_and_cnf(arena, nodes, root, False)
            for i in range(len(cnf)):
                goal_clauses.append(cnf[i].copy())
        elif cmd_tok.is_atom("exit"):
            var depth = 1
            while pos < len(toks) and depth > 0:
                if toks[pos].is_lparen():
                    depth += 1
                elif toks[pos].is_rparen():
                    depth -= 1
                pos += 1
            if depth != 0:
                raise Error("SMT-LIB2 parser: unbalanced '(' in exit")
            break
        elif cmd_tok.kind == _STK_ATOM and (
            cmd == "set-logic" or cmd == "set-info" or cmd == "check-sat"
            or cmd == "get-info" or cmd == "get-option" or cmd == "echo"
        ):
            var depth = 1
            while pos < len(toks) and depth > 0:
                if toks[pos].is_lparen():
                    depth += 1
                elif toks[pos].is_rparen():
                    depth -= 1
                pos += 1
            if depth != 0:
                raise Error(String("SMT-LIB2 parser: unbalanced '(' in ", cmd))
        else:
            raise Error(String("SMT-LIB2 parser: unsupported command '", cmd, "'"))

    if len(goal_clauses) == 0:
        raise Error("SMT-LIB2 parser: no assertions found")
    return (ParsedProblem(name, goal_clauses^, List[AxiomDef](), False), include_paths^)


def parse_smt2_conjecture(
    mut arena: TermArena,
    src: String,
    name: String = "smt2_problem",
) raises -> ParsedProblem:
    """Parse an SMT-LIB2 (`.smt2`) real-arithmetic problem into negated-goal CNF clauses."""
    var res = parse_smt2_conjecture_with_includes(arena, src, name)
    return res[0].copy()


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
            var sname: String
            if nd.sym == SYM_NEG and Int(nd.arity) == 1:
                sname = "-"
            elif nd.sym < SYM_FIRST_USER:
                sname = arena.sym_names[Int(nd.sym)]
            else:
                sname = _smt2_quote_sym(arena.sym_names[Int(nd.sym)])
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
    for ci in range(len(clauses)):
        for li in range(len(clauses[ci])):
            arena.collect_ground_syms(clauses[ci][li].atom, sks)
    var sk_list = List[SymId]()
    for entry in sks.items():
        if arena.is_skolem_sym(entry.key):
            sk_list.append(entry.key)
    var out = String("(set-logic QF_NRA)\n")
    for i in range(len(sk_list)):
        out += String("(declare-fun ", _smt2_quote_sym(arena.sym_names[Int(sk_list[i])]), " () Real)\n")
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
