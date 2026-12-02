"""Gate MT-G5: Extended-complex `Scalar` domain & division-by-zero safety classifier.

In `judgment`'s extended-complex `Scalar` carrier (`C U {oo, oo_undef}`), order relations (`<=`, `<`)
and real-valued special-function bounds (`exp(x) > 0`, `sin(x) <= 1`, `cos(x) >= 1 - x^2/2`) are ONLY
sound when every free Skolem variable occurring in them is explicitly known to be real and finite
(`real(x)`). Without explicit `real(x)` guards, `DomainClassifier` refuses the goal before the
prover runs.
"""

from std.collections import Dict
from metitarski.term import (
    TermArena, TermId, SymId,
    KIND_APP, SYM_LE, SYM_EQ, SYM_PI, is_special_sym,
)
from metitarski.clause import Literal
from metitarski.api import Expr


comptime DOMAIN_OK: UInt8 = 0
comptime DOMAIN_MISSING_REAL_GUARD: UInt8 = 1
comptime DOMAIN_EMPTY_GOAL: UInt8 = 2


struct DomainContext(Copyable, Movable):
    """Tracks which Skolem constants are certified real and finite (`real(x)`) in the `Scalar` session."""

    var real_skolems: Dict[SymId, Bool]

    def __init__(out self):
        self.real_skolems = Dict[SymId, Bool]()

    def __init__(out self, *, copy: Self):
        self.real_skolems = copy.real_skolems.copy()

    def declare_real(mut self, arena: TermArena, skolem_term: TermId):
        """Certify that 0-ary Skolem constant `skolem_term` satisfies `real(x)` (finite real)."""
        if arena.is_app(skolem_term) and arena.nodes[Int(skolem_term)].arity == 0:
            self.real_skolems[arena.nodes[Int(skolem_term)].sym] = True

    def declare_real(mut self, expr: Expr) raises:
        """Certify that a high-level `Real(...)` constant `expr` satisfies `real(x)` (finite real)."""
        var sym_opt = expr.const_sym_id()
        if case .Some(sid) = sym_opt:
            self.real_skolems[sid] = True
            return
        raise Error("DomainContext.declare_real(Expr): expected a 0-ary Real variable/constant")

    def declare_real_sym(mut self, sym: SymId):
        self.real_skolems[sym] = True

    def is_real(self, sym: SymId) -> Bool:
        if sym == SYM_PI:
            return True
        return sym in self.real_skolems


struct DomainCheckResult(Copyable, Movable):
    var status: UInt8
    var missing_real_syms: List[String]
    var reason: String

    def __init__(
        out self,
        status: UInt8,
        var missing_real_syms: List[String],
        reason: String,
    ):
        self.status = status
        self.missing_real_syms = missing_real_syms^
        self.reason = reason

    def __init__(out self, *, copy: Self):
        self.status = copy.status
        self.missing_real_syms = copy.missing_real_syms.copy()
        self.reason = copy.reason

    def is_ok(self) -> Bool:
        return self.status == DOMAIN_OK


def _collect_skolems_in_ordered_or_special(
    arena: TermArena,
    clauses: List[List[Literal]],
) -> List[SymId]:
    """Collect all 0-ary Skolem constants occurring in ordered (`<=`) or special-function literals."""
    var seen = Dict[SymId, Bool]()
    var out = List[SymId]()

    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        for li in range(len(cl)):
            var atom = cl[li].atom
            if not arena.is_app(atom):
                continue
            var psym = arena.nodes[Int(atom)].sym
            var needs_real = (psym == SYM_LE) or arena.has_special(atom)
            if not needs_real:
                continue
            var stack: List[TermId] = [atom]
            var vis = Dict[TermId, Bool]()
            while len(stack) > 0:
                var cur = stack.pop()
                if cur in vis:
                    continue
                vis[cur] = True
                ref nd = arena.nodes[Int(cur)]
                if nd.kind == KIND_APP:
                    if nd.arity == 0:
                        if nd.sym != SYM_PI and nd.sym not in seen:
                            seen[nd.sym] = True
                            out.append(nd.sym)
                    else:
                        var start = Int(nd.data)
                        for k in range(Int(nd.arity)):
                            stack.append(arena.arg_pool[start + k])
    return out^


def classify_scalar_domain(
    arena: TermArena,
    negated_goal_clauses: List[List[Literal]],
    ctx: DomainContext,
) -> DomainCheckResult:
    """Refuse any ordered or special-function goal whose variables are not certified finite real in `ctx`."""
    if len(negated_goal_clauses) == 0:
        return DomainCheckResult(DOMAIN_EMPTY_GOAL, List[String](), "Empty negated goal")

    var required = _collect_skolems_in_ordered_or_special(arena, negated_goal_clauses)
    var missing = List[String]()
    for i in range(len(required)):
        var sid = required[i]
        if not ctx.is_real(sid):
            missing.append(arena.sym_names[Int(sid)])

    if len(missing) > 0:
        var msg = String("Domain refusal: missing finite-real guards for: ")
        for i in range(len(missing)):
            if i > 0:
                msg += ", "
            msg += missing[i]
        return DomainCheckResult(DOMAIN_MISSING_REAL_GUARD, missing^, msg)

    return DomainCheckResult(DOMAIN_OK, List[String](), "All ordered/special-function symbols certified real(x)")
