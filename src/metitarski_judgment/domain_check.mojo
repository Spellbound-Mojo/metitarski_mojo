"""Gate MT-G5: Extended-complex `Scalar` domain & division-by-zero safety classifier.

In `judgment`'s extended-complex `Scalar` carrier (`C U {oo, oo_undef}`), order relations (`<=`, `<`)
and real-valued special-function bounds (`exp(x) > 0`, `sin(x) <= 1`, `cos(x) >= 1 - x^2/2`) are ONLY
sound when every free Skolem variable occurring in them is explicitly known to be real and finite
(`real(x)`). Without explicit `real(x)` guards, `DomainClassifier` refuses the goal before the
prover runs.
"""

from std.collections import Dict
import fp
from fp.adt import Cases, Choice, Data, Value
from fp.data import Result, Ok, Err
from apn_mojo import Integer, Rational
from metitarski.term import (
    TermArena, TermId, SymId,
    KIND_RAT, KIND_APP,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW,
    SYM_LE, SYM_EQ, SYM_LGEN,
    SYM_LN, SYM_LOG, SYM_TAN, SYM_SQRT, SYM_NTHRT, SYM_ARCSIN, SYM_ARCCOS, SYM_PI,
    SYM_FIRST_USER,
)
from metitarski.clause import Literal
from metitarski.api import Expr


comptime DOMAIN_OK: UInt8 = 0
comptime DOMAIN_MISSING_REAL_GUARD: UInt8 = 1
comptime DOMAIN_EMPTY_GOAL: UInt8 = 2
comptime DOMAIN_OUT_OF_DOMAIN: UInt8 = 3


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


@fieldwise_init
struct ValidatedDomain(Copyable, Movable):
    pass


@fieldwise_init
struct DomainMissingRealGuard(Copyable, Movable):
    var missing_real_syms: List[String]


@fieldwise_init
struct DomainEmptyGoal(Copyable, Movable):
    pass


@fieldwise_init
struct DomainOutOfDomain(Copyable, Movable):
    var reason: String


struct DomainError(Data):
    comptime Layer[R: Value] = Cases[DomainMissingRealGuard, DomainEmptyGoal, DomainOutOfDomain]


comptime DomainCheckResult = Result[ValidatedDomain, Choice[DomainError]]


def _valid_domain_status(value: ValidatedDomain) -> UInt8:
    return DOMAIN_OK


def _missing_guard_status(error: DomainMissingRealGuard) -> UInt8:
    return DOMAIN_MISSING_REAL_GUARD


def _empty_goal_status(error: DomainEmptyGoal) -> UInt8:
    return DOMAIN_EMPTY_GOAL


def _out_of_domain_status(error: DomainOutOfDomain) -> UInt8:
    return DOMAIN_OUT_OF_DOMAIN


def _domain_error_status(error: Choice[DomainError]) -> UInt8:
    return fp.match(error, _missing_guard_status, _empty_goal_status, _out_of_domain_status)


def domain_check_status(result: DomainCheckResult) -> UInt8:
    return result.fold(_valid_domain_status, _domain_error_status)


def _valid_domain_reason(value: ValidatedDomain) -> String:
    return "All real/special-function symbols certified finite real"


def _missing_guard_reason(error: DomainMissingRealGuard) -> String:
    var message = String("Domain refusal: missing finite-real guards for: ")
    for i in range(len(error.missing_real_syms)):
        if i > 0:
            message += ", "
        message += error.missing_real_syms[i]
    return message^


def _empty_goal_reason(error: DomainEmptyGoal) -> String:
    return "Empty negated goal"


def _out_of_domain_reason(error: DomainOutOfDomain) -> String:
    return error.reason


def _domain_error_reason(error: Choice[DomainError]) -> String:
    return fp.match(error, _missing_guard_reason, _empty_goal_reason, _out_of_domain_reason)


def domain_check_reason(result: DomainCheckResult) -> String:
    return result.fold(_valid_domain_reason, _domain_error_reason)


def _valid_domain_missing(value: ValidatedDomain) -> List[String]:
    return List[String]()


def _missing_guard_symbols(error: DomainMissingRealGuard) -> List[String]:
    return error.missing_real_syms.copy()


def _empty_goal_missing(error: DomainEmptyGoal) -> List[String]:
    return List[String]()


def _out_of_domain_missing(error: DomainOutOfDomain) -> List[String]:
    return List[String]()


def _domain_error_missing(error: Choice[DomainError]) -> List[String]:
    return fp.match(error, _missing_guard_symbols, _empty_goal_missing, _out_of_domain_missing)


def domain_missing_real_symbols(result: DomainCheckResult) -> List[String]:
    return result.fold(_valid_domain_missing, _domain_error_missing)


def _collect_required_real_syms(
    arena: TermArena,
    clauses: List[List[Literal]],
) -> List[SymId]:
    """Collect all 0-ary Skolems and non-0-ary user function symbols occurring inside
    real comparisons (`<=`, `=`, `lgen`) or special-function literals.

    In `Scalar` (`C U {oo, oo_undef}`), both ordered inequalities (`<=`) and real
    equalities (`x^2 + 1 != 0`, `0 * x = 0`) fail for complex or infinite values, and
    uncertified user functions `f(x)` may evaluate outside finite reals.
    """
    var seen = Dict[SymId, Bool]()
    var out = List[SymId]()

    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        for li in range(len(cl)):
            var atom = cl[li].atom
            if not arena.is_app(atom):
                continue
            var psym = arena.nodes[Int(atom)].sym
            var needs_real = (
                psym == SYM_LE
                or psym == SYM_EQ
                or psym == SYM_LGEN
                or arena.has_special(atom)
            )
            if not needs_real:
                continue
            var stack = List[TermId]()
            var pstart = Int(arena.nodes[Int(atom)].data)
            for k in range(Int(arena.nodes[Int(atom)].arity)):
                stack.append(arena.arg_pool[pstart + k])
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
                        if nd.sym >= SYM_FIRST_USER and nd.sym not in seen:
                            seen[nd.sym] = True
                            out.append(nd.sym)
                        var start = Int(nd.data)
                        for k in range(Int(nd.arity)):
                            stack.append(arena.arg_pool[start + k])
    return out^


comptime _CVAL_UNKNOWN: UInt8 = 0
comptime _CVAL_RAT: UInt8 = 1
comptime _CVAL_PI_MUL: UInt8 = 2


@fieldwise_init
struct _ConstVal(Copyable, Movable):
    var kind: UInt8
    var rat: Rational


def _find_constant_domain_violation(
    arena: TermArena,
    clauses: List[List[Literal]],
) -> String:
    """Iteratively fold constant arithmetic/pi subterms and detect partial-function domain violations:
    div-by-0, `0^e (e <= 0)`, negative base with non-integer power, `sqrt(<0)`, `ln/log(<=0)`,
    `arcsin/arccos(|c| > 1)`, `nthrt(0, _)`, `nthrt(<0, 0)`, even `nthrt(2k, <0)`, and `tan((2k+1)*pi/2)`.
    """
    var memo = Dict[TermId, _ConstVal]()
    var work = List[Tuple[TermId, Bool]]()
    for ci in range(len(clauses)):
        ref cl = clauses[ci]
        for li in range(len(cl)):
            work.append((cl[li].atom, False))

    var zero_r = Rational(0)
    var one_r = Rational(1)
    var neg_one_r = Rational(-1)
    var pi_lo_r = Rational(31415926)
    var pi_scale_r = Rational(10000000)
    var neg_pi_scale_r = Rational(-10000000)
    var pow_min_r = Rational(-64)
    var pow_max_r = Rational(64)
    var one_i = Integer(1)
    var two_i = Integer(2)

    while len(work) > 0:
        var item = work.pop()
        var cur = item[0]
        var vis = item[1]
        if cur in memo:
            continue
        ref nd = arena.nodes[Int(cur)]
        if nd.kind == KIND_RAT:
            memo[cur] = _ConstVal(_CVAL_RAT, arena.rat_value(cur))
            continue
        if nd.kind != KIND_APP:
            memo[cur] = _ConstVal(_CVAL_UNKNOWN, zero_r)
            continue
        var ar = Int(nd.arity)
        var sym = nd.sym
        if ar == 0:
            if sym == SYM_PI:
                memo[cur] = _ConstVal(_CVAL_PI_MUL, one_r)
            else:
                memo[cur] = _ConstVal(_CVAL_UNKNOWN, zero_r)
            continue
        if not vis:
            work.append((cur, True))
            var start = Int(nd.data)
            for k in range(ar - 1, -1, -1):
                var ch = arena.arg_pool[start + k]
                if ch not in memo:
                    work.append((ch, False))
            continue

        var unk = _ConstVal(_CVAL_UNKNOWN, zero_r)
        var out = unk.copy()
        var v0 = memo.get(arena.arg(cur, 0)).or_else(unk.copy()) if ar >= 1 else unk.copy()
        var v1 = memo.get(arena.arg(cur, 1)).or_else(unk.copy()) if ar >= 2 else unk.copy()
        try:
            if sym == SYM_NEG and ar == 1:
                if v0.kind == _CVAL_RAT:
                    out = _ConstVal(_CVAL_RAT, -v0.rat)
                elif v0.kind == _CVAL_PI_MUL:
                    out = _ConstVal(_CVAL_PI_MUL, -v0.rat)
            elif (sym == SYM_ADD or sym == SYM_SUB) and ar == 2:
                if v0.kind == _CVAL_RAT and v1.kind == _CVAL_RAT:
                    out = _ConstVal(_CVAL_RAT, v0.rat + v1.rat if sym == SYM_ADD else v0.rat - v1.rat)
                elif v0.kind == _CVAL_PI_MUL and v1.kind == _CVAL_PI_MUL:
                    var r = v0.rat + v1.rat if sym == SYM_ADD else v0.rat - v1.rat
                    if r.sign() == 0:
                        out = _ConstVal(_CVAL_RAT, zero_r)
                    else:
                        out = _ConstVal(_CVAL_PI_MUL, r)
            elif sym == SYM_MUL and ar == 2:
                if v0.kind == _CVAL_RAT and v1.kind == _CVAL_RAT:
                    out = _ConstVal(_CVAL_RAT, v0.rat * v1.rat)
                elif v0.kind == _CVAL_RAT and v1.kind == _CVAL_PI_MUL:
                    var r = v0.rat * v1.rat
                    out = _ConstVal(_CVAL_RAT, zero_r) if r.sign() == 0 else _ConstVal(_CVAL_PI_MUL, r)
                elif v0.kind == _CVAL_PI_MUL and v1.kind == _CVAL_RAT:
                    var r = v0.rat * v1.rat
                    out = _ConstVal(_CVAL_RAT, zero_r) if r.sign() == 0 else _ConstVal(_CVAL_PI_MUL, r)
            elif sym == SYM_DIV and ar == 2:
                if v1.kind == _CVAL_RAT and v1.rat.sign() == 0:
                    return "Domain refusal: constant division by zero"
                if v0.kind == _CVAL_RAT and v1.kind == _CVAL_RAT:
                    out = _ConstVal(_CVAL_RAT, v0.rat / v1.rat)
                elif v0.kind == _CVAL_RAT and v0.rat.sign() == 0 and v1.kind == _CVAL_PI_MUL and v1.rat.sign() != 0:
                    out = _ConstVal(_CVAL_RAT, zero_r)
                elif v0.kind == _CVAL_PI_MUL and v1.kind == _CVAL_RAT:
                    out = _ConstVal(_CVAL_PI_MUL, v0.rat / v1.rat)
                elif v0.kind == _CVAL_PI_MUL and v1.kind == _CVAL_PI_MUL and v1.rat.sign() != 0:
                    out = _ConstVal(_CVAL_RAT, v0.rat / v1.rat)
            elif sym == SYM_POW and ar == 2:
                if v0.kind == _CVAL_RAT and v1.kind == _CVAL_RAT:
                    if v0.rat.sign() == 0 and v1.rat.sign() <= 0:
                        return "Domain refusal: zero raised to non-positive constant power"
                    if v0.rat.sign() < 0 and v1.rat.denominator() != one_i:
                        return "Domain refusal: negative constant raised to non-integer power"
                    if v0.rat.sign() == 0 and v1.rat.sign() > 0:
                        out = _ConstVal(_CVAL_RAT, zero_r)
                    elif v1.rat.denominator() == one_i and v1.rat >= pow_min_r and v1.rat <= pow_max_r:
                        var ei = Int(v1.rat.numerator())
                        var acc = one_r
                        var ae = ei if ei >= 0 else -ei
                        var b = v0.rat
                        while ae > 0:
                            if (ae & 1) != 0:
                                acc = acc * b
                            ae >>= 1
                            if ae > 0:
                                b = b * b
                        if ei < 0:
                            acc = one_r / acc
                        out = _ConstVal(_CVAL_RAT, acc)
                elif v0.kind == _CVAL_PI_MUL and v0.rat.sign() < 0 and v1.kind == _CVAL_RAT and v1.rat.denominator() != one_i:
                    return "Domain refusal: negative constant raised to non-integer power"
                elif v0.kind == _CVAL_RAT and v0.rat.sign() == 0 and v1.kind == _CVAL_PI_MUL:
                    if v1.rat.sign() <= 0:
                        return "Domain refusal: zero raised to non-positive constant power"
                    out = _ConstVal(_CVAL_RAT, zero_r)
                elif (v0.kind == _CVAL_RAT or v0.kind == _CVAL_PI_MUL) and v0.rat.sign() < 0 and v1.kind == _CVAL_PI_MUL and v1.rat.sign() != 0:
                    return "Domain refusal: negative constant raised to non-integer power"
            elif sym == SYM_SQRT and ar == 1:
                if (v0.kind == _CVAL_RAT or v0.kind == _CVAL_PI_MUL) and v0.rat.sign() < 0:
                    return "Domain refusal: sqrt applied to negative constant"
                if v0.kind == _CVAL_RAT and v0.rat.sign() == 0:
                    out = _ConstVal(_CVAL_RAT, zero_r)
            elif (sym == SYM_LN or sym == SYM_LOG) and ar == 1:
                if (v0.kind == _CVAL_RAT or v0.kind == _CVAL_PI_MUL) and v0.rat.sign() <= 0:
                    return "Domain refusal: logarithm applied to non-positive constant"
                if v0.kind == _CVAL_RAT and v0.rat == one_r:
                    out = _ConstVal(_CVAL_RAT, zero_r)
            elif (sym == SYM_ARCSIN or sym == SYM_ARCCOS) and ar == 1:
                if v0.kind == _CVAL_RAT and (v0.rat < neg_one_r or v0.rat > one_r):
                    return "Domain refusal: arcsin/arccos applied to constant outside [-1, 1]"
                if v0.kind == _CVAL_PI_MUL:
                    var scaled = v0.rat * pi_lo_r
                    if scaled >= pi_scale_r or scaled <= neg_pi_scale_r:
                        return "Domain refusal: arcsin/arccos applied to constant outside [-1, 1]"
            elif sym == SYM_NTHRT and ar == 2:
                if v0.kind == _CVAL_RAT:
                    if v0.rat.sign() == 0:
                        return "Domain refusal: 0-th root is undefined"
                    if v1.kind == _CVAL_RAT:
                        if v0.rat.sign() < 0 and v1.rat.sign() == 0:
                            return "Domain refusal: negative root of zero"
                        if v0.rat.denominator() == one_i and (v0.rat.numerator() % two_i == Integer(0)) and v1.rat.sign() < 0:
                            return "Domain refusal: even root of negative constant"
                        if v0.rat.sign() > 0 and v1.rat.sign() == 0:
                            out = _ConstVal(_CVAL_RAT, zero_r)
                    elif v1.kind == _CVAL_PI_MUL:
                        if v0.rat.denominator() == one_i and (v0.rat.numerator() % two_i == Integer(0)) and v1.rat.sign() < 0:
                            return "Domain refusal: even root of negative constant"
            elif sym == SYM_TAN and ar == 1:
                if v0.kind == _CVAL_PI_MUL and v0.rat.denominator() == two_i:
                    return "Domain refusal: tan applied to odd multiple of pi/2"
        except:
            pass
        memo[cur] = out^
    return ""


def classify_scalar_domain(
    arena: TermArena,
    negated_goal_clauses: List[List[Literal]],
    ctx: DomainContext,
) -> DomainCheckResult:
    """Refuse any goal with uncertified finite-real symbols or constant partial-function domain violations."""
    if len(negated_goal_clauses) == 0:
        var error: Choice[DomainError] = DomainEmptyGoal()
        return Err(error^)

    var ood = _find_constant_domain_violation(arena, negated_goal_clauses)
    if ood.byte_length() > 0:
        var error: Choice[DomainError] = DomainOutOfDomain(ood)
        return Err(error^)

    var required = _collect_required_real_syms(arena, negated_goal_clauses)
    var missing = List[String]()
    for i in range(len(required)):
        var sid = required[i]
        if not ctx.is_real(sid):
            missing.append(arena.sym_names[Int(sid)])

    if len(missing) > 0:
        var error: Choice[DomainError] = DomainMissingRealGuard(missing^)
        return Err(error^)

    return Ok(ValidatedDomain())
