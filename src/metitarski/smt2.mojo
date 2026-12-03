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
    SYM_LE, SYM_EQ, SYM_PI,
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
                var sym_opt = lookup_builtin_fn_sym(head)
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
            atom_tid = arena.mk_rat(parse_exact_rational(tok))
        elif tok in bindings:
            atom_tid = bindings[tok]
        else:
            var s = arena.intern_sym(tok, is_skolem=True)
            atom_tid = arena.mk_const(s)
        vals.append(atom_tid)
        if len(frame_heads) == 0:
            return vals.pop()


@fieldwise_init
struct _SmtQuantVar(Copyable, Movable):
    var vname: String
    var vid: VarId
    var had_prev: Bool
    var prev_tid: TermId


def _smt2_parse_formula(
    mut arena: TermArena,
    toks: List[String],
    mut pos: Int,
    mut bindings: Dict[String, TermId],
    mut nodes: List[FNode],
) raises -> Int:
    """Strictly iterative SMT-LIB2 formula parser with polarity-aware quantifiers."""
    var dummy = Literal(False, 0)
    var frame_heads = List[String]()
    var frame_starts = List[Int]()
    var frame_qvars = List[List[_SmtQuantVar]]()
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
            var qvars = frame_qvars.pop()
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
            elif head == "=>" or head == "iff":
                if len(items) != 2:
                    raise Error("SMT-LIB2 parser: '=>'/iff requires 2 operands")
                nodes.append(FNode(FM_IMP if head == "=>" else FM_IFF, items[0], items[1], dummy))
                nid = len(nodes) - 1
            elif head == "forall" or head == "exists":
                if len(items) != 1:
                    raise Error("SMT-LIB2 parser: quantifier requires 1 body")
                var qkind = FM_FORALL if head == "forall" else FM_EXISTS
                var acc = items[0]
                var qi = len(qvars) - 1
                while qi >= 0:
                    var qv = qvars[qi].copy()
                    nodes.append(FNode(qkind, acc, -1, dummy, qv.vid, qv.vname))
                    acc = len(nodes) - 1
                    if qv.had_prev:
                        bindings[qv.vname] = qv.prev_tid
                    else:
                        _ = bindings.pop(qv.vname)
                    qi -= 1
                nid = acc
            else:
                raise Error(String("SMT-LIB2 parser: unsupported operator '", head, "'"))
            vals.append(nid)
            if len(frame_heads) == 0:
                return vals.pop()
            continue

        if tok != "(":
            pos += 1
            if tok == "true":
                nodes.append(FNode(FM_TRUE, -1, -1, dummy))
            elif tok == "false":
                nodes.append(FNode(FM_FALSE, -1, -1, dummy))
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
            frame_qvars.append(List[_SmtQuantVar]())
            continue
        if head == "forall" or head == "exists":
            if pos >= len(toks) or toks[pos] != "(":
                raise Error("SMT-LIB2 parser: expected '(' binder list")
            pos += 1
            var qvars = List[_SmtQuantVar]()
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
                var had_prev = vname in bindings
                var prev_tid = bindings[vname] if had_prev else TermId(0)
                var vid = arena.fresh_var()
                bindings[vname] = arena.mk_var(vid)
                qvars.append(_SmtQuantVar(vname, vid, had_prev, prev_tid))
            pos += 1  # consume `)` of binder list
            frame_heads.append(head)
            frame_starts.append(len(vals))
            frame_qvars.append(qvars^)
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
        nodes.append(FNode(FM_LIT, -1, -1, lit))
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
            var nodes = List[FNode]()
            var root = _smt2_parse_formula(arena, toks, pos, bindings, nodes)
            if pos >= len(toks) or toks[pos] != ")":
                raise Error("SMT-LIB2 parser: expected ')' closing assert")
            pos += 1
            var cnf = skolemize_and_cnf(arena, nodes, root, False)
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
    for ci in range(len(clauses)):
        for li in range(len(clauses[ci])):
            arena.collect_ground_syms(clauses[ci][li].atom, sks)
    var sk_list = List[SymId]()
    for entry in sks.items():
        if arena.is_skolem_sym(entry.key):
            sk_list.append(entry.key)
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
