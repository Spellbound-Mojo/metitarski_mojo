"""MetiTarski in Mojo: hash-consed term arena, exact rationals, substitution, and unification.

All traversals (formatting, substitution, occurs check, unification, matching) are strictly
iterative using explicit stacks. Constants use exact `apn_mojo.Rational` arithmetic.
"""

from std.collections import Dict
from apn_mojo import Integer, Rational


comptime TermId = UInt32
comptime SymId = UInt16
comptime VarId = UInt32
comptime NO_TERM: TermId = UInt32(0xFFFFFFFF)

# Built-in symbol IDs (fixed at arena initialization).
comptime SYM_ADD: SymId = 0
comptime SYM_SUB: SymId = 1
comptime SYM_MUL: SymId = 2
comptime SYM_DIV: SymId = 3
comptime SYM_NEG: SymId = 4
comptime SYM_POW: SymId = 5

comptime SYM_LE: SymId = 6
comptime SYM_EQ: SymId = 7
comptime SYM_LGEN: SymId = 8

comptime SYM_EXP: SymId = 9
comptime SYM_LN: SymId = 10
comptime SYM_LOG: SymId = 11
comptime SYM_SIN: SymId = 12
comptime SYM_COS: SymId = 13
comptime SYM_TAN: SymId = 14
comptime SYM_ARCSIN: SymId = 15
comptime SYM_ARCCOS: SymId = 16
comptime SYM_ARCTAN: SymId = 17
comptime SYM_SINH: SymId = 18
comptime SYM_COSH: SymId = 19
comptime SYM_TANH: SymId = 20
comptime SYM_SQRT: SymId = 21
comptime SYM_CBRT: SymId = 22
comptime SYM_NTHRT: SymId = 23
comptime SYM_ABS: SymId = 24
comptime SYM_MIN: SymId = 25
comptime SYM_MAX: SymId = 26
comptime SYM_PI: SymId = 27
comptime SYM_FIRST_USER: SymId = 28

# TermNode kind tags.
comptime KIND_VAR: UInt8 = 0
comptime KIND_RAT: UInt8 = 1
comptime KIND_APP: UInt8 = 2

# Cached node bitflags.
comptime FLAG_GROUND: UInt8 = 1 << 0
comptime FLAG_HAS_SPECIAL: UInt8 = 1 << 1
comptime FLAG_HAS_DIV: UInt8 = 1 << 2
comptime FLAG_HAS_ABS: UInt8 = 1 << 3


def is_special_sym(sym: SymId, arity: Int = 1) -> Bool:
    """Return True if `sym` with `arity` is a non-algebraic special function (`Poly.sml` line 185)."""
    return arity > 0 and sym >= SYM_EXP and sym != SYM_PI


def is_algebraic_op(sym: SymId) -> Bool:
    """Return True if `sym` is +, -, *, / or unary - or ^."""
    return sym <= SYM_POW


@fieldwise_init
struct TermNode(Copyable, Movable):
    """Flat arena node representing a variable, exact rational, or function/predicate application."""

    var kind: UInt8
    var flags: UInt8
    var sym: SymId
    """For APP: function/predicate symbol ID; unused for VAR/RAT."""
    var data: UInt32
    """For VAR: VarId; for RAT: index into `rationals`; for APP: start offset in `arg_pool`."""
    var arity: UInt16
    """For APP: number of arguments in `arg_pool`; 0 for VAR/RAT."""
    var size: UInt32
    """Total node count in this term's tree (capped to prevent overflow)."""


struct Subst(Copyable, Movable):
    """Finite substitution mapping `VarId -> TermId`."""

    var map: Dict[VarId, TermId]

    def __init__(out self):
        self.map = Dict[VarId, TermId]()

    def __init__(out self, *, copy: Self):
        self.map = copy.map.copy()

    def is_empty(self) -> Bool:
        return len(self.map) == 0

    def get(self, v: VarId) -> Optional[TermId]:
        return self.map.get(v)

    def bind(mut self, v: VarId, t: TermId):
        self.map[v] = t

    def clear(mut self):
        self.map.clear()


struct TermArena(Movable):
    """Hash-consed storage for all terms, symbols, and exact rational constants."""

    var nodes: List[TermNode]
    var arg_pool: List[TermId]
    var rationals: List[Rational]
    var sym_names: List[String]
    var sym_to_id: Dict[String, SymId]
    var var_names: List[String]
    var var_to_id: Dict[String, VarId]
    var skolem_syms: Dict[SymId, Bool]
    var intern: Dict[String, TermId]
    var rat_intern: Dict[String, UInt32]
    var next_fresh_var: VarId
    var next_skolem: UInt32

    def __init__(out self) raises:
        self.nodes = List[TermNode]()
        self.arg_pool = List[TermId]()
        self.rationals = List[Rational]()
        self.sym_names = List[String]()
        self.sym_to_id = Dict[String, SymId]()
        self.var_names = List[String]()
        self.var_to_id = Dict[String, VarId]()
        self.skolem_syms = Dict[SymId, Bool]()
        self.intern = Dict[String, TermId]()
        self.rat_intern = Dict[String, UInt32]()
        self.next_fresh_var = 0
        self.next_skolem = 0

        var builtins: List[String] = [
            "+", "-", "*", "/", "neg", "^",
            "<=", "=", "lgen",
            "exp", "ln", "log", "sin", "cos", "tan",
            "arcsin", "arccos", "arctan",
            "sinh", "cosh", "tanh",
            "sqrt", "cbrt", "nthrt", "abs", "min", "max", "pi",
        ]
        for i in range(len(builtins)):
            var name = builtins[i]
            self.sym_to_id[name] = SymId(i)
            self.sym_names.append(name)

    def intern_sym(mut self, name: String, is_skolem: Bool = False) -> SymId:
        """Look up or register a symbol by name."""
        var existing = self.sym_to_id.get(name)
        if case .Some(sid) = existing:
            if is_skolem:
                self.skolem_syms[sid] = True
            return sid
        var sid = SymId(len(self.sym_names))
        self.sym_names.append(name)
        self.sym_to_id[name] = sid
        if is_skolem or name.startswith("sko"):
            self.skolem_syms[sid] = True
        return sid

    def is_skolem_sym(self, sym: SymId) -> Bool:
        return sym in self.skolem_syms

    def fresh_skolem_fn(mut self, hint: String = "x") -> SymId:
        """Register a fresh Skolem symbol (constant or function) `sko_<hint>_<id>`."""
        var name = String("sko_", hint, "_", self.next_skolem)
        self.next_skolem += 1
        while name in self.sym_to_id:
            name = String("sko_", hint, "_", self.next_skolem)
            self.next_skolem += 1
        return self.intern_sym(name, is_skolem=True)

    def fresh_skolem(mut self, hint: String = "x") -> TermId:
        """Create a fresh ground 0-ary Skolem constant."""
        return self.mk_const(self.fresh_skolem_fn(hint))

    def intern_var(mut self, name: String) -> VarId:
        """Look up or register a named variable."""
        var existing = self.var_to_id.get(name)
        if case .Some(vid) = existing:
            return vid
        var vid = self.next_fresh_var
        self.next_fresh_var += 1
        while len(self.var_names) <= Int(vid):
            self.var_names.append("")
        self.var_names[Int(vid)] = name
        self.var_to_id[name] = vid
        return vid

    def fresh_var(mut self) -> VarId:
        """Allocate a fresh unnamed variable ID."""
        var vid = self.next_fresh_var
        self.next_fresh_var += 1
        self.var_names.append(String("V", vid))
        return vid

    def mk_var(mut self, vid: VarId) -> TermId:
        """Intern a variable term."""
        var key = String("V:", vid)
        var existing = self.intern.get(key)
        if case .Some(tid) = existing:
            return tid
        var tid = TermId(len(self.nodes))
        self.nodes.append(TermNode(KIND_VAR, 0, 0, vid, 0, 1))
        self.intern[key] = tid
        return tid

    def mk_var_named(mut self, name: String) -> TermId:
        return self.mk_var(self.intern_var(name))

    def mk_rat(mut self, val: Rational) -> TermId:
        """Intern an exact rational constant."""
        var rkey = String(val.numerator(), "/", val.denominator())
        var existing_idx = self.rat_intern.get(rkey)
        var ridx: UInt32
        if case .Some(idx) = existing_idx:
            ridx = idx
        else:
            ridx = UInt32(len(self.rationals))
            self.rationals.append(val)
            self.rat_intern[rkey] = ridx
        var key = String("R:", ridx)
        var existing = self.intern.get(key)
        if case .Some(tid) = existing:
            return tid
        var tid = TermId(len(self.nodes))
        self.nodes.append(TermNode(KIND_RAT, FLAG_GROUND, 0, ridx, 0, 1))
        self.intern[key] = tid
        return tid

    def mk_int(mut self, n: Int) raises -> TermId:
        return self.mk_rat(Rational(n))

    def mk_frac(mut self, num: Int, den: Int) raises -> TermId:
        return self.mk_rat(Rational(Integer(num), Integer(den)))

    def mk_const(mut self, sym: SymId) -> TermId:
        var empty = List[TermId]()
        return self.mk_app(sym, empty)

    def mk_app(mut self, sym: SymId, args: List[TermId]) -> TermId:
        """Intern a function or predicate application `sym(args...)`."""
        var key = String("A:", sym)
        for i in range(len(args)):
            key += String(",", args[i])
        var existing = self.intern.get(key)
        if case .Some(tid) = existing:
            return tid
        var start = UInt32(len(self.arg_pool))
        var ground: Bool = True
        var has_spec: Bool = is_special_sym(sym, len(args))
        var has_div: Bool = (sym == SYM_DIV)
        var has_abs: Bool = (sym == SYM_ABS)
        # MetiTarski `Poly.sml:139-145, 185` + Scalar `0^0` guard: `s ^ t` is a pure polynomial
        # ONLY when `t` is an integer rational in `[1, 4096]`. Zero (`x^0`, `0^0`) and negative
        # integers `-4096..-1` set `has_div` so they cannot bypass Scalar guards into RCF;
        # `|t| > 4096`, fractional, or symbolic exponents set `has_spec`!
        if sym == SYM_POW and len(args) == 2:
            var exp_t = args[1]
            var has_int_exp = False
            var int_exp = Integer(0)
            if self.is_rat(exp_t):
                var er = self.rat_value(exp_t)
                if er.denominator() == Integer(1):
                    has_int_exp = True
                    int_exp = er.numerator()
            elif (self.is_app(exp_t) and self.nodes[Int(exp_t)].sym == SYM_NEG
                    and Int(self.nodes[Int(exp_t)].arity) == 1):
                var inner = self.arg(exp_t, 0)
                if self.is_rat(inner):
                    var er = self.rat_value(inner)
                    if er.denominator() == Integer(1):
                        has_int_exp = True
                        int_exp = -er.numerator()
            if has_int_exp:
                if int_exp >= Integer(1) and int_exp <= Integer(4096):
                    pass  # pure polynomial natural power `1 <= er <= 4096`
                elif int_exp >= Integer(-4096) and int_exp <= Integer(0):
                    has_div = True
                elif int_exp < Integer(-4096):
                    has_div = True
                    has_spec = True
                else:
                    has_spec = True
            else:
                has_div = True
                has_spec = True
        var total_size: UInt32 = 1
        for i in range(len(args)):
            var cid = args[i]
            self.arg_pool.append(cid)
            ref child = self.nodes[Int(cid)]
            if (child.flags & FLAG_GROUND) == 0:
                ground = False
            if (child.flags & FLAG_HAS_SPECIAL) != 0:
                has_spec = True
            if (child.flags & FLAG_HAS_DIV) != 0:
                has_div = True
            if (child.flags & FLAG_HAS_ABS) != 0:
                has_abs = True
            var size_cap: UInt32 = 1_000_000_000
            if child.size >= size_cap - total_size:
                total_size = size_cap
            else:
                total_size += child.size
        var flags: UInt8 = 0
        if ground:
            flags |= FLAG_GROUND
        if has_spec:
            flags |= FLAG_HAS_SPECIAL
        if has_div:
            flags |= FLAG_HAS_DIV
        if has_abs:
            flags |= FLAG_HAS_ABS
        var tid = TermId(len(self.nodes))
        self.nodes.append(TermNode(KIND_APP, flags, sym, start, UInt16(len(args)), total_size))
        self.intern[key] = tid
        return tid

    def mk_unary(mut self, sym: SymId, a: TermId) -> TermId:
        var args: List[TermId] = [a]
        return self.mk_app(sym, args)

    def mk_binary(mut self, sym: SymId, a: TermId, b: TermId) -> TermId:
        var args: List[TermId] = [a, b]
        return self.mk_app(sym, args)

    def mk_ternary(mut self, sym: SymId, a: TermId, b: TermId, c: TermId) -> TermId:
        var args: List[TermId] = [a, b, c]
        return self.mk_app(sym, args)

    def is_var(self, tid: TermId) -> Bool:
        return self.nodes[Int(tid)].kind == KIND_VAR

    def is_rat(self, tid: TermId) -> Bool:
        return self.nodes[Int(tid)].kind == KIND_RAT

    def is_app(self, tid: TermId) -> Bool:
        return self.nodes[Int(tid)].kind == KIND_APP

    def is_ground(self, tid: TermId) -> Bool:
        return (self.nodes[Int(tid)].flags & FLAG_GROUND) != 0

    def has_special(self, tid: TermId) -> Bool:
        return (self.nodes[Int(tid)].flags & FLAG_HAS_SPECIAL) != 0

    def has_div(self, tid: TermId) -> Bool:
        return (self.nodes[Int(tid)].flags & FLAG_HAS_DIV) != 0

    def is_pure_poly_term(self, tid: TermId) -> Bool:
        """True if term uses only rationals, variables/Skolems, +, -, *, neg, ^ (no div, no special fn)."""
        return not self.has_special(tid) and not self.has_div(tid)

    def rat_value(self, tid: TermId) -> Rational:
        return self.rationals[Int(self.nodes[Int(tid)].data)]

    def arg(self, tid: TermId, idx: Int) -> TermId:
        var start = Int(self.nodes[Int(tid)].data)
        return self.arg_pool[start + idx]

    def args_of(self, tid: TermId) -> List[TermId]:
        ref node = self.nodes[Int(tid)]
        var out = List[TermId](capacity=Int(node.arity))
        var start = Int(node.data)
        for i in range(Int(node.arity)):
            out.append(self.arg_pool[start + i])
        return out^

    def collect_vars(self, tid: TermId, mut out: Dict[VarId, Bool]):
        """Iterative collection of all free variable IDs in `tid`."""
        if self.is_ground(tid):
            return
        var stack: List[TermId] = [tid]
        var seen = Dict[TermId, Bool]()
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen or self.is_ground(cur):
                continue
            seen[cur] = True
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_VAR:
                out[node.data] = True
            elif node.kind == KIND_APP:
                var start = Int(node.data)
                for i in range(Int(node.arity)):
                    stack.append(self.arg_pool[start + i])

    def collect_special_syms(self, tid: TermId, mut out: Dict[SymId, Bool]):
        """Iterative collection of all special-function symbols occurring in `tid`."""
        var stack: List[TermId] = [tid]
        var seen = Dict[TermId, Bool]()
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_APP:
                if is_special_sym(node.sym, Int(node.arity)) or node.sym == SYM_PI:
                    out[node.sym] = True
                var start = Int(node.data)
                for i in range(Int(node.arity)):
                    stack.append(self.arg_pool[start + i])

    def occurs(self, v: VarId, tid: TermId, subst: Subst) -> Bool:
        """Iterative occurs check: does `v` occur in `tid` under `subst`?"""
        var stack: List[TermId] = [tid]
        var seen = Dict[TermId, Bool]()
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_VAR:
                if node.data == v:
                    return True
                var bound = subst.get(node.data)
                if case .Some(rhs) = bound:
                    stack.append(rhs)
            elif node.kind == KIND_APP:
                var start = Int(node.data)
                for i in range(Int(node.arity)):
                    stack.append(self.arg_pool[start + i])
        return False

    def deref(self, tid: TermId, subst: Subst) -> TermId:
        """Follow variable chains in `subst` iteratively."""
        var cur = tid
        while self.nodes[Int(cur)].kind == KIND_VAR:
            var bound = subst.get(self.nodes[Int(cur)].data)
            if case .Some(nxt) = bound:
                if nxt == cur:
                    break
                cur = nxt
            else:
                break
        return cur

    def apply_subst(mut self, tid: TermId, subst: Subst) -> TermId:
        """Iterative memoized substitution application with cycle guard."""
        if subst.is_empty() or self.is_ground(tid):
            return tid
        var memo = Dict[TermId, TermId]()
        var active = Dict[TermId, Bool]()
        var work: List[Tuple[TermId, Bool]] = [(tid, False)]
        while len(work) > 0:
            var item = work.pop()
            var cur = item[0]
            var visited = item[1]
            if cur in memo:
                continue
            if self.is_ground(cur):
                memo[cur] = cur
                continue
            var kind = self.nodes[Int(cur)].kind
            if kind == KIND_VAR:
                var vid = self.nodes[Int(cur)].data
                var bound = subst.get(vid)
                if case .Some(rhs) = bound:
                    if rhs == cur or (not visited and cur in active):
                        memo[cur] = cur
                    elif rhs in memo:
                        _ = active.pop(cur, False)
                        memo[cur] = memo.get(rhs).or_else(rhs)
                    elif not visited:
                        active[cur] = True
                        work.append((cur, True))
                        work.append((rhs, False))
                    else:
                        _ = active.pop(cur, False)
                        memo[cur] = rhs
                else:
                    memo[cur] = cur
            elif kind == KIND_APP:
                var arity = Int(self.nodes[Int(cur)].arity)
                var start = Int(self.nodes[Int(cur)].data)
                var sym = self.nodes[Int(cur)].sym
                if not visited:
                    work.append((cur, True))
                    for i in range(arity - 1, -1, -1):
                        work.append((self.arg_pool[start + i], False))
                else:
                    var new_args = List[TermId](capacity=arity)
                    var changed = False
                    for i in range(arity):
                        var old_c = self.arg_pool[start + i]
                        var new_c = memo.get(old_c).or_else(old_c)
                        if new_c != old_c:
                            changed = True
                        new_args.append(new_c)
                    if changed:
                        memo[cur] = self.mk_app(sym, new_args)
                    else:
                        memo[cur] = cur
            else:
                memo[cur] = cur
        return memo.get(tid).or_else(tid)

    def apply_match_subst(mut self, tid: TermId, subst: Subst) -> TermId:
        """Iterative single-pass simultaneous substitution for `match_term` results.

        Unlike `apply_subst` (which chases triangular unifier chains), this replaces each
        `KIND_VAR` in `tid` directly by `subst[v]` without re-substituting into the RHS,
        preventing variable capture and swap cycles when rule and target share variable IDs.
        """
        if subst.is_empty() or self.is_ground(tid):
            return tid
        var memo = Dict[TermId, TermId]()
        var work: List[Tuple[TermId, Bool]] = [(tid, False)]
        while len(work) > 0:
            var item = work.pop()
            var cur = item[0]
            var visited = item[1]
            if cur in memo:
                continue
            if self.is_ground(cur):
                memo[cur] = cur
                continue
            var kind = self.nodes[Int(cur)].kind
            if kind == KIND_VAR:
                var vid = self.nodes[Int(cur)].data
                var bound = subst.get(vid)
                if case .Some(rhs) = bound:
                    memo[cur] = rhs
                else:
                    memo[cur] = cur
            elif kind == KIND_APP:
                var arity = Int(self.nodes[Int(cur)].arity)
                var start = Int(self.nodes[Int(cur)].data)
                var sym = self.nodes[Int(cur)].sym
                if not visited:
                    work.append((cur, True))
                    for i in range(arity - 1, -1, -1):
                        work.append((self.arg_pool[start + i], False))
                else:
                    var new_args = List[TermId](capacity=arity)
                    var changed = False
                    for i in range(arity):
                        var old_c = self.arg_pool[start + i]
                        var new_c = memo.get(old_c).or_else(old_c)
                        if new_c != old_c:
                            changed = True
                        new_args.append(new_c)
                    memo[cur] = self.mk_app(sym, new_args) if changed else cur
            else:
                memo[cur] = cur
        return memo.get(tid).or_else(tid)

    def unify(self, a: TermId, b: TermId, mut subst: Subst) -> Bool:
        """Iterative first-order Robinson unification extending `subst` in-place (on failure, caller discards)."""
        var seen = Dict[UInt64, Bool]()
        var work: List[Tuple[TermId, TermId]] = [(a, b)]
        while len(work) > 0:
            var pair = work.pop()
            var t1 = self.deref(pair[0], subst)
            var t2 = self.deref(pair[1], subst)
            if t1 == t2:
                continue
            var k1 = self.nodes[Int(t1)].kind
            var k2 = self.nodes[Int(t2)].kind
            if k1 == KIND_VAR:
                var v1 = self.nodes[Int(t1)].data
                if self.occurs(v1, t2, subst):
                    return False
                subst.bind(v1, t2)
            elif k2 == KIND_VAR:
                var v2 = self.nodes[Int(t2)].data
                if self.occurs(v2, t1, subst):
                    return False
                subst.bind(v2, t1)
            elif k1 == KIND_APP and k2 == KIND_APP:
                var pkey = (UInt64(t1) << 32) | UInt64(t2)
                if pkey in seen:
                    continue
                seen[pkey] = True
                ref n1 = self.nodes[Int(t1)]
                ref n2 = self.nodes[Int(t2)]
                if n1.sym != n2.sym or n1.arity != n2.arity:
                    return False
                var s1 = Int(n1.data)
                var s2 = Int(n2.data)
                for i in range(Int(n1.arity) - 1, -1, -1):
                    work.append((self.arg_pool[s1 + i], self.arg_pool[s2 + i]))
            else:
                return False
        return True

    def match_term(self, pat: TermId, target: TermId, mut subst: Subst) -> Bool:
        """Iterative one-way matching: find `subst` such that `apply_subst(pat, subst) == target`."""
        var seen = Dict[UInt64, Bool]()
        var work: List[Tuple[TermId, TermId]] = [(pat, target)]
        while len(work) > 0:
            var pair = work.pop()
            var p = pair[0]
            var t = pair[1]
            var kp = self.nodes[Int(p)].kind
            if kp == KIND_VAR:
                var vp = self.nodes[Int(p)].data
                var bound = subst.get(vp)
                if case .Some(existing) = bound:
                    if existing != t:
                        return False
                else:
                    subst.bind(vp, t)
            elif p == t and self.is_ground(p):
                continue
            elif kp == KIND_APP and self.nodes[Int(t)].kind == KIND_APP:
                var pkey = (UInt64(p) << 32) | UInt64(t)
                if pkey in seen:
                    continue
                seen[pkey] = True
                ref np = self.nodes[Int(p)]
                ref nt = self.nodes[Int(t)]
                if np.sym != nt.sym or np.arity != nt.arity:
                    return False
                var sp = Int(np.data)
                var st = Int(nt.data)
                for i in range(Int(np.arity) - 1, -1, -1):
                    work.append((self.arg_pool[sp + i], self.arg_pool[st + i]))
            else:
                return False
        return True

    def format_term(self, tid: TermId) -> String:
        """Iterative pretty-printer for debugging and TSTP proof output."""
        var out = String("")
        # Stack entries: (kind: 0=emit_str, 1=visit_term, text, tid)
        var stack: List[Tuple[UInt8, String, TermId]] = [(UInt8(1), String(""), tid)]
        while len(stack) > 0:
            var top = stack.pop()
            if top[0] == 0:
                out += top[1]
                continue
            var cur = top[2]
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_VAR:
                var vid = Int(node.data)
                if vid < len(self.var_names) and self.var_names[vid].byte_length() > 0:
                    out += self.var_names[vid]
                else:
                    out += String("V", vid)
            elif node.kind == KIND_RAT:
                var r = self.rationals[Int(node.data)]
                if r.denominator() == Integer(1):
                    out += String(r.numerator())
                else:
                    out += String("(", r.numerator(), "/", r.denominator(), ")")
            else:
                var name = self.sym_names[Int(node.sym)]
                var arity = Int(node.arity)
                var start = Int(node.data)
                if arity == 0:
                    out += name
                elif node.sym == SYM_NEG and arity == 1:
                    stack.append((UInt8(0), String(")"), NO_TERM))
                    stack.append((UInt8(1), String(""), self.arg_pool[start]))
                    stack.append((UInt8(0), String("(-"), NO_TERM))
                elif (node.sym == SYM_ADD or node.sym == SYM_SUB or node.sym == SYM_MUL
                      or node.sym == SYM_DIV or node.sym == SYM_POW
                      or node.sym == SYM_LE or node.sym == SYM_EQ) and arity == 2:
                    stack.append((UInt8(0), String(")"), NO_TERM))
                    stack.append((UInt8(1), String(""), self.arg_pool[start + 1]))
                    stack.append((UInt8(0), String(" ", name, " "), NO_TERM))
                    stack.append((UInt8(1), String(""), self.arg_pool[start]))
                    stack.append((UInt8(0), String("("), NO_TERM))
                else:
                    stack.append((UInt8(0), String(")"), NO_TERM))
                    for i in range(arity - 1, -1, -1):
                        stack.append((UInt8(1), String(""), self.arg_pool[start + i]))
                        if i > 0:
                            stack.append((UInt8(0), String(", "), NO_TERM))
                    stack.append((UInt8(0), String(name, "("), NO_TERM))
        return out^

    def has_skolem_const(self, tid: TermId) -> Bool:
        """Iterative memoized check: True iff `tid` contains at least one 0-ary Skolem constant."""
        var seen = Dict[TermId, Bool]()
        var stack: List[TermId] = [tid]
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_APP:
                if Int(node.arity) == 0 and self.is_skolem_sym(node.sym):
                    return True
                var start = Int(node.data)
                for i in range(Int(node.arity)):
                    stack.append(self.arg_pool[start + i])
        return False

    def collect_ground_syms(self, tid: TermId, mut out: Dict[SymId, Bool]):
        """Iterative memoized collection of all 0-ary constant/Skolem `SymId`s occurring in `tid`."""
        var seen = Dict[TermId, Bool]()
        var stack: List[TermId] = [tid]
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            ref node = self.nodes[Int(cur)]
            if node.kind == KIND_APP:
                var ar = Int(node.arity)
                if ar == 0:
                    out[node.sym] = True
                else:
                    var start = Int(node.data)
                    for i in range(ar):
                        stack.append(self.arg_pool[start + i])

    def collect_nonvar_subterms(self, root: TermId) -> List[TermId]:
        """Iterative collection of all distinct non-variable application subterms of `root`."""
        var out = List[TermId]()
        var seen = Dict[TermId, Bool]()
        var stack: List[TermId] = [root]
        while len(stack) > 0:
            var cur = stack.pop()
            if cur in seen:
                continue
            seen[cur] = True
            if self.nodes[Int(cur)].kind == KIND_APP:
                out.append(cur)
                var start = Int(self.nodes[Int(cur)].data)
                for i in range(Int(self.nodes[Int(cur)].arity)):
                    stack.append(self.arg_pool[start + i])
        return out^

    def collect_nonvar_paths(self, atom: TermId, max_paths: Int = 4096) -> List[Tuple[List[Int], TermId]]:
        """Iterative preorder collection of non-variable term occurrences `(path, subterm)`
        strictly inside `atom`'s arguments (matching `Literal.nonVarTypedSubterms`), capped at
        `max_paths` so heavily shared DAGs cannot blow up exponentially.
        """
        var out = List[Tuple[List[Int], TermId]]()
        if not self.is_app(atom) or max_paths <= 0:
            return out^
        var stack = List[Tuple[List[Int], TermId]]()
        var astart = Int(self.nodes[Int(atom)].data)
        var aarity = Int(self.nodes[Int(atom)].arity)
        for i in range(aarity - 1, -1, -1):
            var p: List[Int] = [i]
            stack.append((p^, self.arg_pool[astart + i]))
        while len(stack) > 0 and len(out) < max_paths:
            var item = stack.pop()
            var path = item[0].copy()
            var cur = item[1]
            if self.nodes[Int(cur)].kind == KIND_APP:
                out.append((path.copy(), cur))
                if len(out) >= max_paths:
                    break
                var start = Int(self.nodes[Int(cur)].data)
                var ar = Int(self.nodes[Int(cur)].arity)
                for i in range(ar - 1, -1, -1):
                    var cp = path.copy()
                    cp.append(i)
                    stack.append((cp^, self.arg_pool[start + i]))
        return out^

    def replace_subterm(mut self, root: TermId, target: TermId, repl: TermId) -> TermId:
        """Iterative subterm replacement (`target -> repl`) inside `root`."""
        if root == target:
            return repl
        var memo = Dict[TermId, TermId]()
        var work: List[Tuple[TermId, Bool]] = [(root, False)]
        while len(work) > 0:
            var item = work.pop()
            var cur = item[0]
            var visited = item[1]
            if cur in memo:
                continue
            if cur == target:
                memo[cur] = repl
                continue
            if self.nodes[Int(cur)].kind != KIND_APP:
                memo[cur] = cur
                continue
            var arity = Int(self.nodes[Int(cur)].arity)
            var start = Int(self.nodes[Int(cur)].data)
            var sym = self.nodes[Int(cur)].sym
            if not visited:
                work.append((cur, True))
                for i in range(arity - 1, -1, -1):
                    work.append((self.arg_pool[start + i], False))
            else:
                var new_args = List[TermId](capacity=arity)
                var changed = False
                for i in range(arity):
                    var oc = self.arg_pool[start + i]
                    var nc = memo.get(oc).or_else(oc)
                    if nc != oc:
                        changed = True
                    new_args.append(nc)
                memo[cur] = self.mk_app(sym, new_args) if changed else cur
        return memo.get(root).or_else(root)

    def replace_at_path(mut self, root: TermId, path: List[Int], repl: TermId) -> TermId:
        """Iterative single-occurrence subterm replacement at exact tree `path` inside `root`."""
        if len(path) == 0:
            return repl
        var trail = List[Tuple[TermId, Int]](capacity=len(path))
        var cur = root
        for d in range(len(path)):
            var idx = path[d]
            if not self.is_app(cur) or idx < 0 or idx >= Int(self.nodes[Int(cur)].arity):
                return root
            trail.append((cur, idx))
            cur = self.arg(cur, idx)
        var acc = repl
        for d in range(len(trail) - 1, -1, -1):
            var parent = trail[d][0]
            var idx = trail[d][1]
            var sym = self.nodes[Int(parent)].sym
            var ar = Int(self.nodes[Int(parent)].arity)
            var start = Int(self.nodes[Int(parent)].data)
            var new_args = List[TermId](capacity=ar)
            for i in range(ar):
                new_args.append(acc if i == idx else self.arg_pool[start + i])
            acc = self.mk_app(sym, new_args)
        return acc
