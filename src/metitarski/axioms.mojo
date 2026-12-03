"""Full guarded MetiTarski 2.4 special-function bound library (MIT-attributed) with tiered auto-include.

Every bound is emitted directly in both `<=` and `<` forms via `_add_lower_bound` / `_add_upper_bound`
(fixing e.g. the swapped `sinh_taylor_upper_bound_neg1` literal order in MetiTarski 2.4 and replacing
approximate `log(x) = 0.4342945*ln(x)` with sound two-sided rational enclosures).

Tier 0 (`tier=0`): Compact, fast bounds (CF1–CF5, low-order Taylor/Newton) for rapid first-pass solving.
Tier 1 (`tier=1`): Extended higher-order bounds (CF7–CF9, deg 10–12 Taylor, reciprocal bounds, monotonicity).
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


@fieldwise_init
struct AxiomDef(Copyable, Movable):
    var name: String
    var lits: List[Literal]


@fieldwise_init
struct BoundRecord(Copyable, Movable):
    """Structured metadata for automated soundness auditing of every special-function bound."""

    var name: String
    var fn_sym: SymId
    var is_lower: Bool
    var bound_term: TermId
    var has_lo: Bool
    var dom_lo: Float64
    var lo_strict: Bool
    var has_hi: Bool
    var dom_hi: Float64
    var hi_strict: Bool


def _le(mut a: TermArena, x: TermId, y: TermId) -> Literal:
    return Literal(False, a.mk_binary(SYM_LE, x, y))


def _not_le(mut a: TermArena, x: TermId, y: TermId) -> Literal:
    return Literal(True, a.mk_binary(SYM_LE, x, y))


def _lt(mut a: TermArena, x: TermId, y: TermId) -> Literal:
    """`x < y` encoded canonically as `~(y <= x)`."""
    return Literal(True, a.mk_binary(SYM_LE, y, x))


def _not_lt(mut a: TermArena, x: TermId, y: TermId) -> Literal:
    """`~(x < y)` encoded canonically as `y <= x`."""
    return Literal(False, a.mk_binary(SYM_LE, y, x))


def _eq(mut a: TermArena, x: TermId, y: TermId) -> Literal:
    return Literal(False, a.mk_binary(SYM_EQ, x, y))


def _add(mut a: TermArena, x: TermId, y: TermId) -> TermId:
    return a.mk_binary(SYM_ADD, x, y)


def _sub(mut a: TermArena, x: TermId, y: TermId) -> TermId:
    return a.mk_binary(SYM_SUB, x, y)


def _mul(mut a: TermArena, x: TermId, y: TermId) -> TermId:
    return a.mk_binary(SYM_MUL, x, y)


def _div(mut a: TermArena, x: TermId, y: TermId) -> TermId:
    return a.mk_binary(SYM_DIV, x, y)


def _neg(mut a: TermArena, x: TermId) -> TermId:
    return a.mk_unary(SYM_NEG, x)


def _pow(mut a: TermArena, x: TermId, k: Int) raises -> TermId:
    return a.mk_binary(SYM_POW, x, a.mk_int(k))


def _q(mut a: TermArena, num: Int, den: Int = 1) raises -> TermId:
    return a.mk_frac(num, den)


def _qbig(mut a: TermArena, num: String, den: String = "1") raises -> TermId:
    return a.mk_rat(Rational(Integer(num), Integer(den)))


def _add_lower_bound(
    mut a: TermArena,
    mut out: List[AxiomDef],
    name: String,
    conds: List[Literal],
    bound: TermId,
    fn_term: TermId,
    y: TermId,
):
    """Emit both `conds => (y <= bound => y <= fn)` and `conds => (y < bound => y < fn)`."""
    var c1 = conds.copy()
    c1.append(_not_le(a, y, bound))
    c1.append(_le(a, y, fn_term))
    out.append(AxiomDef(String(name, "_le"), c1^))

    var c2 = conds.copy()
    c2.append(_not_lt(a, y, bound))
    c2.append(_lt(a, y, fn_term))
    out.append(AxiomDef(String(name, "_lt"), c2^))


def _add_upper_bound(
    mut a: TermArena,
    mut out: List[AxiomDef],
    name: String,
    conds: List[Literal],
    bound: TermId,
    fn_term: TermId,
    y: TermId,
):
    """Emit both `conds => (bound <= y => fn <= y)` and `conds => (bound < y => fn < y)`."""
    var c1 = conds.copy()
    c1.append(_not_le(a, bound, y))
    c1.append(_le(a, fn_term, y))
    out.append(AxiomDef(String(name, "_le"), c1^))

    var c2 = conds.copy()
    c2.append(_not_lt(a, bound, y))
    c2.append(_lt(a, fn_term, y))
    out.append(AxiomDef(String(name, "_lt"), c2^))


def add_general_axioms(mut a: TermArena, mut out: List[AxiomDef]) raises:
    """`general.ax`: 8 division-elimination axioms."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var z = a.mk_var_named("AX_Z")
    var zero = a.mk_int(0)

    out.append(AxiomDef("leq_left_mul_divide_pos", [_not_le(a, x, _div(a, y, z)), _le(a, _mul(a, x, z), y), _le(a, z, zero)]))
    out.append(AxiomDef("leq_right_mul_divide_pos", [_not_le(a, _div(a, x, z), y), _le(a, x, _mul(a, y, z)), _le(a, z, zero)]))
    out.append(AxiomDef("leq_left_divide_mul_pos", [_not_le(a, x, _mul(a, y, z)), _le(a, _div(a, x, z), y), _le(a, z, zero)]))
    out.append(AxiomDef("leq_right_divide_mul_pos", [_not_le(a, _mul(a, x, z), y), _le(a, x, _div(a, y, z)), _le(a, z, zero)]))

    out.append(AxiomDef("leq_left_mul_divide_neg", [_not_le(a, x, _div(a, y, z)), _le(a, y, _mul(a, x, z)), _le(a, zero, z)]))
    out.append(AxiomDef("leq_right_mul_divide_neg", [_not_le(a, _div(a, x, z), y), _le(a, _mul(a, y, z), x), _le(a, zero, z)]))
    out.append(AxiomDef("leq_left_divide_mul_neg", [_not_le(a, x, _mul(a, y, z)), _le(a, y, _div(a, x, z)), _le(a, zero, z)]))
    out.append(AxiomDef("leq_right_divide_mul_neg", [_not_le(a, _mul(a, x, z), y), _le(a, _div(a, y, z), x), _le(a, zero, z)]))


def add_abs_axioms(mut a: TermArena, mut out: List[AxiomDef]) raises:
    """`abs.ax`: `0 <= X => abs(X) = X` and `~(0 <= X) => abs(X) = -X`."""
    var x = a.mk_var_named("AX_X")
    var zero = a.mk_int(0)
    var abs_x = a.mk_unary(SYM_ABS, x)
    out.append(AxiomDef("abs_nonneg", [_not_le(a, zero, x), _eq(a, abs_x, x)]))
    out.append(AxiomDef("abs_neg", [_le(a, zero, x), _eq(a, abs_x, _neg(a, x))]))


def add_minmax_axioms(mut a: TermArena, mut out: List[AxiomDef]) raises:
    """`minmax.ax`: exact conditional equalities for `min(X, Y)` and `max(X, Y)`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var max_xy = a.mk_binary(SYM_MAX, x, y)
    var min_xy = a.mk_binary(SYM_MIN, x, y)
    out.append(AxiomDef("max_1", [_not_le(a, y, x), _eq(a, max_xy, x)]))
    out.append(AxiomDef("max_2", [_le(a, y, x), _eq(a, max_xy, y)]))
    out.append(AxiomDef("min_1", [_not_le(a, y, x), _eq(a, min_xy, y)]))
    out.append(AxiomDef("min_2", [_le(a, y, x), _eq(a, min_xy, x)]))


def add_exp_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`exp-lower.ax`, `exp-upper.ax`, `exp-general.ax`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var exp_x = a.mk_unary(SYM_EXP, x)
    var no_cond = List[Literal]()
    var x2 = _pow(a, x, 2)
    var x3 = _pow(a, x, 3)

    # Lower bounds.
    out.append(AxiomDef("exp_positive_le", [_not_le(a, y, zero), _le(a, y, exp_x)]))
    out.append(AxiomDef("exp_positive_lt", [_not_le(a, y, zero), _lt(a, y, exp_x)]))

    var t1 = _add(a, one, x)
    _add_lower_bound(a, out, "exp_lower_taylor_1", no_cond, t1, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_lower_taylor_1", SYM_EXP, True, t1, False, 0.0, False, False, 0.0, False))

    var t3 = _add(a, t1, _add(a, _mul(a, _q(a, 1, 2), x2), _mul(a, _q(a, 1, 6), x3)))
    _add_lower_bound(a, out, "exp_lower_taylor_3", no_cond, t3, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_lower_taylor_3", SYM_EXP, True, t3, False, 0.0, False, False, 0.0, False))

    # CF2 lower for x >= 0: (x^2 + 6x + 12) / (x^2 - 6x + 12)
    var cf2_num = _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12))
    var cf2_den = _add(a, _sub(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12))
    var cf2 = _div(a, cf2_num, cf2_den)
    _add_lower_bound(a, out, "exp_lower_cf2", [_not_le(a, zero, x)], cf2, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_lower_cf2", SYM_EXP, True, cf2, True, 0.0, False, False, 0.0, False))

    # CF3 lower for x <= 0
    var cf3_num = _neg(a, _add(a, _add(a, x3, _mul(a, _q(a, 12), x2)), _add(a, _mul(a, _q(a, 60), x), _q(a, 120))))
    var cf3_den = _sub(a, _add(a, _sub(a, x3, _mul(a, _q(a, 12), x2)), _mul(a, _q(a, 60), x)), _q(a, 120))
    var cf3 = _div(a, cf3_num, cf3_den)
    _add_lower_bound(a, out, "exp_lower_cf3", [_not_le(a, x, zero)], cf3, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_lower_cf3", SYM_EXP, True, cf3, False, 0.0, False, True, 0.0, False))

    # Upper bounds.
    var u2 = _add(a, t1, _mul(a, _q(a, 1, 2), x2))
    _add_upper_bound(a, out, "exp_upper_taylor_2_neg", [_not_le(a, x, zero)], u2, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_upper_taylor_2_neg", SYM_EXP, False, u2, False, 0.0, False, True, 0.0, False))

    var u_inv = _div(a, one, _sub(a, one, x))
    _add_upper_bound(a, out, "exp_upper_1_div_1mx", [_not_lt(a, x, one)], u_inv, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_upper_1_div_1mx", SYM_EXP, False, u_inv, False, 0.0, False, True, 1.0, True))

    var u_cf1 = _div(a, _add(a, _q(a, 2), x), _sub(a, _q(a, 2), x))
    _add_upper_bound(a, out, "exp_upper_cf1", [_not_le(a, zero, x), _not_lt(a, x, _q(a, 2))], u_cf1, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_upper_cf1", SYM_EXP, False, u_cf1, True, 0.0, False, True, 2.0, True))

    _add_upper_bound(a, out, "exp_upper_cf2_neg", [_not_le(a, x, zero)], cf2, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_upper_cf2_neg", SYM_EXP, False, cf2, False, 0.0, False, True, 0.0, False))

    _add_upper_bound(a, out, "exp_upper_cf3_pos", [_not_le(a, zero, x), _not_le(a, x, _q(a, 4))], cf3, exp_x, y)
    if record_audit:
        audit.append(BoundRecord("exp_upper_cf3_pos", SYM_EXP, False, cf3, True, 0.0, False, True, 4.0, False))

    if tier >= 1:
        # exp_lower_taylor_5_cubed: (1 + x/3 + x^2/18 + x^3/162 + x^4/1944 + x^5/29160)^3 <= exp(x)
        var x4 = _pow(a, x, 4)
        var x5 = _pow(a, x, 5)
        var s5 = _add(
            a,
            _add(a, _add(a, one, _mul(a, _q(a, 1, 3), x)), _mul(a, _q(a, 1, 18), x2)),
            _add(a, _add(a, _mul(a, _q(a, 1, 162), x3), _mul(a, _q(a, 1, 1944), x4)), _mul(a, _q(a, 1, 29160), x5)),
        )
        var t5c = _pow(a, s5, 3)
        _add_lower_bound(a, out, "exp_lower_taylor_5_cubed", no_cond, t5c, exp_x, y)
        if record_audit:
            audit.append(BoundRecord("exp_lower_taylor_5_cubed", SYM_EXP, True, t5c, False, 0.0, False, False, 0.0, False))

        # exp_upper_case_3 (x <= 0): 2304 / (-x^3 + 6x^2 - 24x + 48)^2
        var uc3_base = _add(a, _sub(a, _add(a, _neg(a, x3), _mul(a, _q(a, 6), x2)), _mul(a, _q(a, 24), x)), _q(a, 48))
        var uc3 = _div(a, _q(a, 2304), _pow(a, uc3_base, 2))
        _add_upper_bound(a, out, "exp_upper_case_3", [_not_le(a, x, zero)], uc3, exp_x, y)
        if record_audit:
            audit.append(BoundRecord("exp_upper_case_3", SYM_EXP, False, uc3, False, 0.0, False, True, 0.0, False))

        # exp_upper_case_5 (x <= 3): 21743271936 / (-x^3 + 12x^2 - 96x + 384)^4
        var uc5_base = _add(a, _sub(a, _add(a, _neg(a, x3), _mul(a, _q(a, 12), x2)), _mul(a, _q(a, 96), x)), _q(a, 384))
        var uc5 = _div(a, _qbig(a, "21743271936"), _pow(a, uc5_base, 4))
        _add_upper_bound(a, out, "exp_upper_case_5", [_not_le(a, x, _q(a, 3))], uc5, exp_x, y)
        if record_audit:
            audit.append(BoundRecord("exp_upper_case_5", SYM_EXP, False, uc5, False, 0.0, False, True, 3.0, False))


def add_ln_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`ln-lower.ax`, `ln-upper.ax`, `ln-general.ax` (Cuyt CF1..CF9)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var ln_x = a.mk_unary(SYM_LN, x)
    var xm1 = _sub(a, x, one)
    var x2 = _pow(a, x, 2)
    var pos_x: List[Literal] = [_not_lt(a, zero, x)]

    var l1 = _div(a, xm1, x)
    _add_lower_bound(a, out, "ln_lower_cf1", pos_x, l1, ln_x, y)
    var l3 = _div(a, _mul(a, _add(a, one, _mul(a, _q(a, 5), x)), xm1), _mul(a, _mul(a, _q(a, 2), x), _add(a, _q(a, 2), x)))
    _add_lower_bound(a, out, "ln_lower_cf3", pos_x, l3, ln_x, y)
    var l5 = _div(
        a,
        _mul(a, _add(a, _add(a, _mul(a, _q(a, 10), x2), _mul(a, _q(a, 19), x)), one), xm1),
        _mul(a, _mul(a, _q(a, 3), x), _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), _q(a, 3))),
    )
    _add_lower_bound(a, out, "ln_lower_cf5", pos_x, l5, ln_x, y)

    _add_upper_bound(a, out, "ln_upper_cf1", pos_x, xm1, ln_x, y)
    var u3 = _div(a, _mul(a, _add(a, x, _q(a, 5)), xm1), _mul(a, _q(a, 2), _add(a, _mul(a, _q(a, 2), x), one)))
    _add_upper_bound(a, out, "ln_upper_cf3", pos_x, u3, ln_x, y)
    var u5 = _div(
        a,
        _mul(a, _add(a, _add(a, x2, _mul(a, _q(a, 19), x)), _q(a, 10)), xm1),
        _mul(a, _q(a, 3), _add(a, _add(a, _mul(a, _q(a, 3), x2), _mul(a, _q(a, 6), x)), one)),
    )
    _add_upper_bound(a, out, "ln_upper_cf5", pos_x, u5, ln_x, y)

    if record_audit:
        audit.append(BoundRecord("ln_lower_cf1", SYM_LN, True, l1, True, 0.0, True, False, 0.0, False))
        audit.append(BoundRecord("ln_lower_cf3", SYM_LN, True, l3, True, 0.0, True, False, 0.0, False))
        audit.append(BoundRecord("ln_lower_cf5", SYM_LN, True, l5, True, 0.0, True, False, 0.0, False))
        audit.append(BoundRecord("ln_upper_cf1", SYM_LN, False, xm1, True, 0.0, True, False, 0.0, False))
        audit.append(BoundRecord("ln_upper_cf3", SYM_LN, False, u3, True, 0.0, True, False, 0.0, False))
        audit.append(BoundRecord("ln_upper_cf5", SYM_LN, False, u5, True, 0.0, True, False, 0.0, False))

    if tier >= 1:
        var x3 = _pow(a, x, 3)
        var x4 = _pow(a, x, 4)
        var l7_n = _mul(
            a,
            _add(a, _add(a, _mul(a, _q(a, 47), x3), _mul(a, _q(a, 239), x2)), _add(a, _mul(a, _q(a, 131), x), _q(a, 3))),
            xm1,
        )
        var l7_d = _mul(
            a,
            _mul(a, _q(a, 12), x),
            _add(a, _add(a, x3, _mul(a, _q(a, 12), x2)), _add(a, _mul(a, _q(a, 18), x), _q(a, 4))),
        )
        var l7 = _div(a, l7_n, l7_d)
        _add_lower_bound(a, out, "ln_lower_cf7", pos_x, l7, ln_x, y)

        var u7_n = _mul(
            a,
            _add(a, _add(a, _mul(a, _q(a, 3), x3), _mul(a, _q(a, 131), x2)), _add(a, _mul(a, _q(a, 239), x), _q(a, 47))),
            xm1,
        )
        var u7_d = _mul(
            a,
            _q(a, 12),
            _add(a, _add(a, _mul(a, _q(a, 4), x3), _mul(a, _q(a, 18), x2)), _add(a, _mul(a, _q(a, 12), x), one)),
        )
        var u7 = _div(a, u7_n, u7_d)
        _add_upper_bound(a, out, "ln_upper_cf7", pos_x, u7, ln_x, y)

        var l9_n = _mul(
            a,
            _add(
                a,
                _add(a, _q(a, 6), _mul(a, _q(a, 481), x)),
                _add(a, _mul(a, _q(a, 1881), x2), _add(a, _mul(a, _q(a, 1281), x3), _mul(a, _q(a, 131), x4))),
            ),
            xm1,
        )
        var l9_d = _mul(
            a,
            _mul(a, _q(a, 30), x),
            _add(a, _add(a, _q(a, 5), _mul(a, _q(a, 40), x)), _add(a, _mul(a, _q(a, 60), x2), _add(a, _mul(a, _q(a, 20), x3), x4))),
        )
        var l9 = _div(a, l9_n, l9_d)
        _add_lower_bound(a, out, "ln_lower_cf9", pos_x, l9, ln_x, y)

        var u9_n = _mul(
            a,
            _add(
                a,
                _add(a, _mul(a, _q(a, 6), x4), _mul(a, _q(a, 481), x3)),
                _add(a, _mul(a, _q(a, 1881), x2), _add(a, _mul(a, _q(a, 1281), x), _q(a, 131))),
            ),
            xm1,
        )
        var u9_d = _mul(
            a,
            _q(a, 30),
            _add(a, _add(a, _mul(a, _q(a, 5), x4), _mul(a, _q(a, 40), x3)), _add(a, _mul(a, _q(a, 60), x2), _add(a, _mul(a, _q(a, 20), x), one))),
        )
        var u9 = _div(a, u9_n, u9_d)
        _add_upper_bound(a, out, "ln_upper_cf9", pos_x, u9, ln_x, y)

        # ln_monotone1: 0 < X & X <= Y => ln(X) <= ln(Y)
        var ln_y = a.mk_unary(SYM_LN, y)
        out.append(AxiomDef("ln_monotone1", [_not_le(a, x, y), _le(a, x, zero), _le(a, ln_x, ln_y)]))

        if record_audit:
            audit.append(BoundRecord("ln_lower_cf7", SYM_LN, True, l7, True, 0.0, True, False, 0.0, False))
            audit.append(BoundRecord("ln_upper_cf7", SYM_LN, False, u7, True, 0.0, True, False, 0.0, False))
            audit.append(BoundRecord("ln_lower_cf9", SYM_LN, True, l9, True, 0.0, True, False, 0.0, False))
            audit.append(BoundRecord("ln_upper_cf9", SYM_LN, False, u9, True, 0.0, True, False, 0.0, False))


def add_log_axioms(mut a: TermArena, mut out: List[AxiomDef]) raises:
    """Sound two-sided rational enclosure for `log(X) = ln(X)/ln(10)` (`0.43429448 < 1/ln(10) < 0.43429449`)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var log_x = a.mk_unary(SYM_LOG, x)
    var ln_x = a.mk_unary(SYM_LN, x)
    var c_lo = _qbig(a, "43429448", "100000000")
    var c_hi = _qbig(a, "43429449", "100000000")
    _add_lower_bound(a, out, "log_lower_ge1", [_not_le(a, one, x)], _mul(a, c_lo, ln_x), log_x, y)
    _add_upper_bound(a, out, "log_upper_ge1", [_not_le(a, one, x)], _mul(a, c_hi, ln_x), log_x, y)
    _add_lower_bound(a, out, "log_lower_le1", [_not_lt(a, zero, x), _not_le(a, x, one)], _mul(a, c_hi, ln_x), log_x, y)
    _add_upper_bound(a, out, "log_upper_le1", [_not_lt(a, zero, x), _not_le(a, x, one)], _mul(a, c_lo, ln_x), log_x, y)


def add_trig_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`sin.ax`, `cos.ax`, `tan-lower.ax`, `tan-upper.ax`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var sin_x = a.mk_unary(SYM_SIN, x)
    var cos_x = a.mk_unary(SYM_COS, x)
    var x2 = _pow(a, x, 2)
    var x3 = _pow(a, x, 3)
    var x4 = _pow(a, x, 4)
    var x5 = _pow(a, x, 5)
    var x6 = _pow(a, x, 6)
    var x7 = _pow(a, x, 7)
    var no_cond = List[Literal]()
    var nonneg_x: List[Literal] = [_not_le(a, zero, x)]
    var nonpos_x: List[Literal] = [_not_le(a, x, zero)]

    _add_lower_bound(a, out, "sin_lower_const", no_cond, _q(a, -1), sin_x, y)
    _add_upper_bound(a, out, "sin_upper_const", no_cond, one, sin_x, y)
    _add_lower_bound(a, out, "cos_lower_const", no_cond, _q(a, -1), cos_x, y)
    _add_upper_bound(a, out, "cos_upper_const", no_cond, one, cos_x, y)

    var s1 = x
    var s3 = _sub(a, x, _mul(a, _q(a, 1, 6), x3))
    var s5 = _add(a, s3, _mul(a, _q(a, 1, 120), x5))
    var s7 = _sub(a, s5, _mul(a, _q(a, 1, 5040), x7))

    _add_upper_bound(a, out, "sin_upper_0_pos", nonneg_x, s1, sin_x, y)
    _add_lower_bound(a, out, "sin_lower_0_pos", nonneg_x, s3, sin_x, y)
    _add_upper_bound(a, out, "sin_upper_1_pos", nonneg_x, s5, sin_x, y)
    _add_lower_bound(a, out, "sin_lower_1_pos", nonneg_x, s7, sin_x, y)

    _add_lower_bound(a, out, "sin_lower_0_neg", nonpos_x, s1, sin_x, y)
    _add_upper_bound(a, out, "sin_upper_0_neg", nonpos_x, s3, sin_x, y)
    _add_lower_bound(a, out, "sin_lower_1_neg", nonpos_x, s5, sin_x, y)
    _add_upper_bound(a, out, "sin_upper_1_neg", nonpos_x, s7, sin_x, y)

    var c2 = _sub(a, one, _mul(a, _q(a, 1, 2), x2))
    var c4 = _add(a, c2, _mul(a, _q(a, 1, 24), x4))
    var c6 = _sub(a, c4, _mul(a, _q(a, 1, 720), x6))
    _add_lower_bound(a, out, "cos_lower_0", no_cond, c2, cos_x, y)
    _add_upper_bound(a, out, "cos_upper_0", no_cond, c4, cos_x, y)
    _add_lower_bound(a, out, "cos_lower_1", no_cond, c6, cos_x, y)

    if record_audit:
        audit.append(BoundRecord("sin_upper_0_pos", SYM_SIN, False, s1, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sin_lower_0_pos", SYM_SIN, True, s3, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sin_upper_1_pos", SYM_SIN, False, s5, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sin_lower_1_pos", SYM_SIN, True, s7, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sin_lower_0_neg", SYM_SIN, True, s1, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("sin_upper_0_neg", SYM_SIN, False, s3, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("sin_lower_1_neg", SYM_SIN, True, s5, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("sin_upper_1_neg", SYM_SIN, False, s7, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("cos_lower_0", SYM_COS, True, c2, False, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cos_upper_0", SYM_COS, False, c4, False, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cos_lower_1", SYM_COS, True, c6, False, 0.0, False, False, 0.0, False))

    if tier >= 1:
        var x8 = _pow(a, x, 8)
        var x9 = _pow(a, x, 9)
        var x10 = _pow(a, x, 10)
        var x11 = _pow(a, x, 11)
        var x12 = _pow(a, x, 12)
        var s9 = _add(a, s7, _mul(a, _q(a, 1, 362880), x9))
        var s11 = _sub(a, s9, _mul(a, _q(a, 1, 39916800), x11))
        _add_upper_bound(a, out, "sin_upper_2_pos", nonneg_x, s9, sin_x, y)
        _add_lower_bound(a, out, "sin_lower_2_pos", nonneg_x, s11, sin_x, y)
        _add_lower_bound(a, out, "sin_lower_2_neg", nonpos_x, s9, sin_x, y)
        _add_upper_bound(a, out, "sin_upper_2_neg", nonpos_x, s11, sin_x, y)

        var c8 = _add(a, c6, _mul(a, _q(a, 1, 40320), x8))
        var c10 = _sub(a, c8, _mul(a, _q(a, 1, 3628800), x10))
        var c12 = _add(a, c10, _mul(a, _q(a, 1, 479001600), x12))
        _add_upper_bound(a, out, "cos_upper_1", no_cond, c8, cos_x, y)
        _add_lower_bound(a, out, "cos_lower_2", no_cond, c10, cos_x, y)
        _add_upper_bound(a, out, "cos_upper_2", no_cond, c12, cos_x, y)

        if record_audit:
            audit.append(BoundRecord("sin_upper_2_pos", SYM_SIN, False, s9, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("sin_lower_2_pos", SYM_SIN, True, s11, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("sin_lower_2_neg", SYM_SIN, True, s9, False, 0.0, False, True, 0.0, False))
            audit.append(BoundRecord("sin_upper_2_neg", SYM_SIN, False, s11, False, 0.0, False, True, 0.0, False))
            audit.append(BoundRecord("cos_upper_1", SYM_COS, False, c8, False, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("cos_lower_2", SYM_COS, True, c10, False, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("cos_upper_2", SYM_COS, False, c12, False, 0.0, False, False, 0.0, False))


def add_tan_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`tan-lower.ax` and `tan-upper.ax` (Cuyt CF & Taylor ratio bounds on `[-1.57, 1.57]`)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var tan_x = a.mk_unary(SYM_TAN, x)
    var x2 = _pow(a, x, 2)
    var x4 = _pow(a, x, 4)
    var x6 = _pow(a, x, 6)
    var p157 = _q(a, 1570795, 1000000)
    var n157 = _q(a, -1570795, 1000000)

    var t_cf3 = _div(a, _mul(a, _sub(a, x2, _q(a, 15)), x), _mul(a, _q(a, 3), _sub(a, _mul(a, _q(a, 2), x2), _q(a, 5))))
    var t_thiele = _div(a, _mul(a, _q(a, 987, 100), x), _add(a, _mul(a, _q(a, -4), x2), _q(a, 986, 100)))

    _add_lower_bound(a, out, "tan_lower_pos0", [_not_le(a, zero, x), _not_le(a, x, p157)], x, tan_x, y)
    _add_lower_bound(a, out, "tan_lower_pos1", [_not_le(a, zero, x), _not_le(a, x, p157)], t_cf3, tan_x, y)
    _add_upper_bound(a, out, "tan_upper_pos1", [_not_le(a, zero, x), _not_le(a, x, _q(a, 1))], t_thiele, tan_x, y)

    _add_upper_bound(a, out, "tan_upper_neg0", [_not_le(a, x, zero), _not_le(a, n157, x)], x, tan_x, y)
    _add_upper_bound(a, out, "tan_upper_neg1", [_not_le(a, x, zero), _not_le(a, n157, x)], t_cf3, tan_x, y)
    _add_lower_bound(a, out, "tan_lower_neg1", [_not_le(a, x, zero), _not_le(a, _q(a, -1), x)], t_thiele, tan_x, y)

    if record_audit:
        audit.append(BoundRecord("tan_lower_pos0", SYM_TAN, True, x, True, 0.0, False, True, 1.570795, False))
        audit.append(BoundRecord("tan_lower_pos1", SYM_TAN, True, t_cf3, True, 0.0, False, True, 1.570795, False))
        audit.append(BoundRecord("tan_upper_pos1", SYM_TAN, False, t_thiele, True, 0.0, False, True, 1.0, False))
        audit.append(BoundRecord("tan_upper_neg0", SYM_TAN, False, x, True, -1.570795, False, True, 0.0, False))
        audit.append(BoundRecord("tan_upper_neg1", SYM_TAN, False, t_cf3, True, -1.570795, False, True, 0.0, False))
        audit.append(BoundRecord("tan_lower_neg1", SYM_TAN, True, t_thiele, True, -1.0, False, True, 0.0, False))

    if tier >= 1:
        var p156 = _q(a, 156, 100)
        var n156 = _q(a, -156, 100)
        var t_cf6 = _div(
            a,
            _mul(a, _mul(a, _q(a, -21), _add(a, _sub(a, x4, _mul(a, _q(a, 60), x2)), _q(a, 495))), x),
            _sub(a, _add(a, _sub(a, x6, _mul(a, _q(a, 210), x4)), _mul(a, _q(a, 4725), x2)), _q(a, 10395)),
        )
        var t_tay2 = _div(
            a,
            _mul(a, _mul(a, _q(a, -6), x), _add(a, _sub(a, _q(a, 120), _mul(a, _q(a, 20), x2)), x4)),
            _add(a, _sub(a, _add(a, _q(a, -720), _mul(a, _q(a, 360), x2)), _mul(a, _q(a, 30), x4)), x6),
        )
        _add_lower_bound(a, out, "tan_lower_pos2", [_not_le(a, zero, x), _not_le(a, x, p156)], t_cf6, tan_x, y)
        _add_upper_bound(a, out, "tan_upper_pos2", [_not_le(a, zero, x), _not_le(a, x, p156)], t_tay2, tan_x, y)
        _add_upper_bound(a, out, "tan_upper_neg2", [_not_le(a, x, zero), _not_le(a, n156, x)], t_cf6, tan_x, y)
        _add_lower_bound(a, out, "tan_lower_neg2", [_not_le(a, x, zero), _not_le(a, n156, x)], t_tay2, tan_x, y)
        if record_audit:
            audit.append(BoundRecord("tan_lower_pos2", SYM_TAN, True, t_cf6, True, 0.0, False, True, 1.56, False))
            audit.append(BoundRecord("tan_upper_pos2", SYM_TAN, False, t_tay2, True, 0.0, False, True, 1.56, False))
            audit.append(BoundRecord("tan_upper_neg2", SYM_TAN, False, t_cf6, True, -1.56, False, True, 0.0, False))
            audit.append(BoundRecord("tan_lower_neg2", SYM_TAN, True, t_tay2, True, -1.56, False, True, 0.0, False))


def add_sqrt_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`sqrt-lower.ax` and `sqrt-upper.ax`: Newton rational bounds for `x >= 0`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var sqrt_x = a.mk_unary(SYM_SQRT, x)
    var x2 = _pow(a, x, 2)
    var x3 = _pow(a, x, 3)
    var x4 = _pow(a, x, 4)
    var nonneg_x: List[Literal] = [_not_le(a, zero, x)]

    _add_lower_bound(a, out, "sqrt_nonneg", nonneg_x, zero, sqrt_x, y)
    out.append(AxiomDef("sqrt_squared", [_not_le(a, zero, x), _eq(a, _mul(a, sqrt_x, sqrt_x), x)]))

    var sl0 = _div(a, _mul(a, _q(a, 2), x), _add(a, x, one))
    var su0 = _div(a, _add(a, x, one), _q(a, 2))
    _add_lower_bound(a, out, "sqrt_lower_0", nonneg_x, sl0, sqrt_x, y)
    _add_upper_bound(a, out, "sqrt_upper_0", nonneg_x, su0, sqrt_x, y)

    var sl2_n = _mul(a, _mul(a, _mul(a, _q(a, 8), x), _add(a, x, one)), _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), one))
    var sl2_d = _add(a, _add(a, x4, _mul(a, _q(a, 28), x3)), _add(a, _mul(a, _q(a, 70), x2), _add(a, _mul(a, _q(a, 28), x), one)))
    var sl2 = _div(a, sl2_n, sl2_d)
    var su2_d = _mul(a, _mul(a, _q(a, 8), _add(a, x, one)), _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), one))
    var su2 = _div(a, sl2_d, su2_d)
    _add_lower_bound(a, out, "sqrt_lower_2", nonneg_x, sl2, sqrt_x, y)
    _add_upper_bound(a, out, "sqrt_upper_2", nonneg_x, su2, sqrt_x, y)

    if record_audit:
        audit.append(BoundRecord("sqrt_lower_0", SYM_SQRT, True, sl0, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sqrt_upper_0", SYM_SQRT, False, su0, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sqrt_lower_2", SYM_SQRT, True, sl2, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sqrt_upper_2", SYM_SQRT, False, su2, True, 0.0, False, False, 0.0, False))

    if tier >= 1:
        var q1 = _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), one)
        var sl1 = _div(a, _mul(a, _mul(a, _q(a, 4), x), _add(a, x, one)), q1)
        var su1 = _div(a, q1, _mul(a, _q(a, 4), _add(a, x, one)))
        _add_lower_bound(a, out, "sqrt_lower_1", nonneg_x, sl1, sqrt_x, y)
        _add_upper_bound(a, out, "sqrt_upper_1", nonneg_x, su1, sqrt_x, y)
        if record_audit:
            audit.append(BoundRecord("sqrt_lower_1", SYM_SQRT, True, sl1, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("sqrt_upper_1", SYM_SQRT, False, su1, True, 0.0, False, False, 0.0, False))


def add_cbrt_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`cbrt-lower.ax` and `cbrt-upper.ax` (Cuyt CF bounds for `x >= 0` and odd-reflected for `x <= 0`)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var cbrt_x = a.mk_unary(SYM_CBRT, x)
    var nx = _neg(a, x)
    var x2 = _pow(a, x, 2)
    var nonneg_x: List[Literal] = [_not_le(a, zero, x)]
    var nonpos_x: List[Literal] = [_not_le(a, x, zero)]

    var cl1 = _div(a, _mul(a, _q(a, 3), x), _add(a, one, _mul(a, _q(a, 2), x)))
    var cu1 = _add(a, _mul(a, _q(a, 1, 3), x), _q(a, 2, 3))
    var cl2 = _div(a, _mul(a, _mul(a, _q(a, 3), x), _add(a, _q(a, 5), _mul(a, _q(a, 4), x))), _add(a, _add(a, _q(a, 2), _mul(a, _q(a, 20), x)), _mul(a, _q(a, 5), x2)))
    var cu2 = _div(a, _add(a, _add(a, _mul(a, _q(a, 2), x2), _mul(a, _q(a, 20), x)), _q(a, 5)), _mul(a, _q(a, 3), _add(a, _mul(a, _q(a, 5), x), _q(a, 4))))

    # Odd symmetry for `x <= 0`: `-cu_k(-x) <= cbrt(x) <= -cl_k(-x)`.
    var cl1_neg = _sub(a, _mul(a, _q(a, 1, 3), x), _q(a, 2, 3))
    var cu1_neg = _div(a, _mul(a, _q(a, 3), x), _add(a, one, _mul(a, _q(a, 2), nx)))
    var cl2_neg = _neg(a, _div(a, _add(a, _add(a, _mul(a, _q(a, 2), x2), _mul(a, _q(a, 20), nx)), _q(a, 5)), _mul(a, _q(a, 3), _add(a, _mul(a, _q(a, 5), nx), _q(a, 4)))))
    var cu2_neg = _neg(a, _div(a, _mul(a, _mul(a, _q(a, 3), nx), _add(a, _q(a, 5), _mul(a, _q(a, 4), nx))), _add(a, _add(a, _q(a, 2), _mul(a, _q(a, 20), nx)), _mul(a, _q(a, 5), x2))))

    _add_lower_bound(a, out, "cbrt_lower_1", nonneg_x, cl1, cbrt_x, y)
    _add_upper_bound(a, out, "cbrt_upper_1", nonneg_x, cu1, cbrt_x, y)
    _add_lower_bound(a, out, "cbrt_lower_2", nonneg_x, cl2, cbrt_x, y)
    _add_upper_bound(a, out, "cbrt_upper_2", nonneg_x, cu2, cbrt_x, y)

    _add_lower_bound(a, out, "cbrt_lower_neg_1", nonpos_x, cl1_neg, cbrt_x, y)
    _add_upper_bound(a, out, "cbrt_upper_neg_1", nonpos_x, cu1_neg, cbrt_x, y)
    _add_lower_bound(a, out, "cbrt_lower_neg_2", nonpos_x, cl2_neg, cbrt_x, y)
    _add_upper_bound(a, out, "cbrt_upper_neg_2", nonpos_x, cu2_neg, cbrt_x, y)

    if record_audit:
        audit.append(BoundRecord("cbrt_lower_1", SYM_CBRT, True, cl1, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cbrt_upper_1", SYM_CBRT, False, cu1, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cbrt_lower_2", SYM_CBRT, True, cl2, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cbrt_upper_2", SYM_CBRT, False, cu2, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cbrt_lower_neg_1", SYM_CBRT, True, cl1_neg, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("cbrt_upper_neg_1", SYM_CBRT, False, cu1_neg, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("cbrt_lower_neg_2", SYM_CBRT, True, cl2_neg, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("cbrt_upper_neg_2", SYM_CBRT, False, cu2_neg, False, 0.0, False, True, 0.0, False))

    if tier >= 1:
        var x3 = _pow(a, x, 3)
        var nx3 = _neg(a, x3)
        var cl3 = _div(
            a,
            _mul(a, _mul(a, _q(a, 9), x), _add(a, _add(a, _q(a, 10), _mul(a, _q(a, 28), x)), _mul(a, _q(a, 7), x2))),
            _add(a, _add(a, _mul(a, _q(a, 20), x3), _mul(a, _q(a, 210), x2)), _add(a, _mul(a, _q(a, 168), x), _q(a, 7))),
        )
        var cu3 = _div(
            a,
            _add(a, _add(a, _mul(a, _q(a, 7), x3), _mul(a, _q(a, 168), x2)), _add(a, _mul(a, _q(a, 210), x), _q(a, 20))),
            _mul(a, _q(a, 9), _add(a, _add(a, _mul(a, _q(a, 10), x2), _mul(a, _q(a, 28), x)), _q(a, 7))),
        )
        var cl3_neg = _neg(a, _div(
            a,
            _add(a, _add(a, _mul(a, _q(a, 7), nx3), _mul(a, _q(a, 168), x2)), _add(a, _mul(a, _q(a, 210), nx), _q(a, 20))),
            _mul(a, _q(a, 9), _add(a, _add(a, _mul(a, _q(a, 10), x2), _mul(a, _q(a, 28), nx)), _q(a, 7))),
        ))
        var cu3_neg = _neg(a, _div(
            a,
            _mul(a, _mul(a, _q(a, 9), nx), _add(a, _add(a, _q(a, 10), _mul(a, _q(a, 28), nx)), _mul(a, _q(a, 7), x2))),
            _add(a, _add(a, _mul(a, _q(a, 20), nx3), _mul(a, _q(a, 210), x2)), _add(a, _mul(a, _q(a, 168), nx), _q(a, 7))),
        ))
        _add_lower_bound(a, out, "cbrt_lower_3", nonneg_x, cl3, cbrt_x, y)
        _add_upper_bound(a, out, "cbrt_upper_3", nonneg_x, cu3, cbrt_x, y)
        _add_lower_bound(a, out, "cbrt_lower_neg_3", nonpos_x, cl3_neg, cbrt_x, y)
        _add_upper_bound(a, out, "cbrt_upper_neg_3", nonpos_x, cu3_neg, cbrt_x, y)
        if record_audit:
            audit.append(BoundRecord("cbrt_lower_3", SYM_CBRT, True, cl3, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("cbrt_upper_3", SYM_CBRT, False, cu3, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("cbrt_lower_neg_3", SYM_CBRT, True, cl3_neg, False, 0.0, False, True, 0.0, False))
            audit.append(BoundRecord("cbrt_upper_neg_3", SYM_CBRT, False, cu3_neg, False, 0.0, False, True, 0.0, False))


def add_nthrt_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
) raises:
    """Guarded reduction axioms for small integer degrees of `nthrt(n, x)`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var nonneg_x: List[Literal] = [_not_le(a, zero, x)]
    var n1 = a.mk_binary(SYM_NTHRT, a.mk_int(1), x)
    var n2 = a.mk_binary(SYM_NTHRT, a.mk_int(2), x)
    var n3 = a.mk_binary(SYM_NTHRT, a.mk_int(3), x)
    var n4 = a.mk_binary(SYM_NTHRT, a.mk_int(4), x)
    var sq_x = a.mk_unary(SYM_SQRT, x)
    var cb_x = a.mk_unary(SYM_CBRT, x)
    # Direct rational bounds for `nthrt(4, x)` on `x >= 0` so `nthrt(4, x)` stays strictly KBO-maximal:
    # `4*x / (3*x + 1) <= x^(1/4) <= (x + 3) / 4` (tight at `x = 1`, zero poles for `x >= 0`).
    var n4_lo = _div(a, _mul(a, _q(a, 4), x), _add(a, _mul(a, _q(a, 3), x), a.mk_int(1)))
    var n4_hi = _div(a, _add(a, x, _q(a, 3)), _q(a, 4))
    _add_lower_bound(a, out, "nthrt_1_lower", List[Literal](), x, n1, y)
    _add_upper_bound(a, out, "nthrt_1_upper", List[Literal](), x, n1, y)
    _add_lower_bound(a, out, "nthrt_2_lower", nonneg_x, sq_x, n2, y)
    _add_upper_bound(a, out, "nthrt_2_upper", nonneg_x, sq_x, n2, y)
    _add_lower_bound(a, out, "nthrt_3_lower", List[Literal](), cb_x, n3, y)
    _add_upper_bound(a, out, "nthrt_3_upper", List[Literal](), cb_x, n3, y)
    _add_lower_bound(a, out, "nthrt_4_lower", nonneg_x, n4_lo, n4, y)
    _add_upper_bound(a, out, "nthrt_4_upper", nonneg_x, n4_hi, n4, y)


def add_arctan_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`arctan-lower.ax` and `arctan-upper.ax` (Cuyt CF + reciprocal bounds for `|X| > 1`)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var neg_one = a.mk_int(-1)
    var atan_x = a.mk_unary(SYM_ARCTAN, x)
    var x2 = _pow(a, x, 2)
    var nonneg_x: List[Literal] = [_not_le(a, zero, x)]
    var neg_x: List[Literal] = [_not_lt(a, x, zero)]
    var gt_one: List[Literal] = [_not_lt(a, one, x)]
    var lt_m1: List[Literal] = [_not_lt(a, x, neg_one)]

    var cf2 = _div(a, _mul(a, _q(a, 3), x), _add(a, x2, _q(a, 3)))
    var pi2_lo = _q(a, 157079, 100000)
    var pi2_hi = _q(a, 157080, 100000)
    var rec_l_pos = _sub(a, pi2_lo, _div(a, one, x))
    var rec_u_pos = _sub(a, pi2_hi, _div(a, _mul(a, _q(a, 3), x), _add(a, one, _mul(a, _q(a, 3), x2))))
    var rec_l_neg = _sub(a, _neg(a, pi2_hi), _div(a, _mul(a, _q(a, 3), x), _add(a, one, _mul(a, _q(a, 3), x2))))
    var rec_u_neg = _sub(a, _neg(a, pi2_lo), _div(a, one, x))

    _add_lower_bound(a, out, "atan_lower_pos_cf2", nonneg_x, cf2, atan_x, y)
    _add_lower_bound(a, out, "atan_lower_gt1_rec1", gt_one, rec_l_pos, atan_x, y)
    _add_lower_bound(a, out, "atan_lower_neg_cf1", neg_x, x, atan_x, y)
    _add_lower_bound(a, out, "atan_lower_ltm1_rec2", lt_m1, rec_l_neg, atan_x, y)

    _add_upper_bound(a, out, "atan_upper_pos_cf1", nonneg_x, x, atan_x, y)
    _add_upper_bound(a, out, "atan_upper_gt1_rec2", gt_one, rec_u_pos, atan_x, y)
    _add_upper_bound(a, out, "atan_upper_neg_cf2", neg_x, cf2, atan_x, y)
    _add_upper_bound(a, out, "atan_upper_ltm1_rec1", lt_m1, rec_u_neg, atan_x, y)

    if record_audit:
        audit.append(BoundRecord("atan_lower_pos_cf2", SYM_ARCTAN, True, cf2, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("atan_lower_gt1_rec1", SYM_ARCTAN, True, rec_l_pos, True, 1.0, True, False, 0.0, False))
        audit.append(BoundRecord("atan_lower_neg_cf1", SYM_ARCTAN, True, x, False, 0.0, False, True, 0.0, True))
        audit.append(BoundRecord("atan_lower_ltm1_rec2", SYM_ARCTAN, True, rec_l_neg, False, 0.0, False, True, -1.0, True))
        audit.append(BoundRecord("atan_upper_pos_cf1", SYM_ARCTAN, False, x, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("atan_upper_gt1_rec2", SYM_ARCTAN, False, rec_u_pos, True, 1.0, True, False, 0.0, False))
        audit.append(BoundRecord("atan_upper_neg_cf2", SYM_ARCTAN, False, cf2, False, 0.0, False, True, 0.0, True))
        audit.append(BoundRecord("atan_upper_ltm1_rec1", SYM_ARCTAN, False, rec_u_neg, False, 0.0, False, True, -1.0, True))

    if tier >= 1:
        var x4 = _pow(a, x, 4)
        var x6 = _pow(a, x, 6)
        var cf5 = _div(
            a,
            _mul(a, _add(a, _add(a, _mul(a, _q(a, 64), x4), _mul(a, _q(a, 735), x2)), _q(a, 945)), x),
            _mul(a, _q(a, 15), _add(a, _add(a, _mul(a, _q(a, 15), x4), _mul(a, _q(a, 70), x2)), _q(a, 63))),
        )
        var cf6 = _div(
            a,
            _mul(a, _mul(a, _q(a, 7), _add(a, _add(a, _mul(a, _q(a, 33), x4), _mul(a, _q(a, 170), x2)), _q(a, 165))), x),
            _mul(a, _q(a, 5), _add(a, _add(a, _mul(a, _q(a, 5), x6), _mul(a, _q(a, 105), x4)), _add(a, _mul(a, _q(a, 315), x2), _q(a, 231)))),
        )
        _add_upper_bound(a, out, "atan_upper_pos_cf5", nonneg_x, cf5, atan_x, y)
        _add_lower_bound(a, out, "atan_lower_pos_cf6", nonneg_x, cf6, atan_x, y)
        _add_lower_bound(a, out, "atan_lower_neg_cf5", neg_x, cf5, atan_x, y)
        _add_upper_bound(a, out, "atan_upper_neg_cf6", neg_x, cf6, atan_x, y)
        if record_audit:
            audit.append(BoundRecord("atan_upper_pos_cf5", SYM_ARCTAN, False, cf5, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("atan_lower_pos_cf6", SYM_ARCTAN, True, cf6, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("atan_lower_neg_cf5", SYM_ARCTAN, True, cf5, False, 0.0, False, True, 0.0, True))
            audit.append(BoundRecord("atan_upper_neg_cf6", SYM_ARCTAN, False, cf6, False, 0.0, False, True, 0.0, True))


def add_arcsin_arccos_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`arcsin-lower.ax`, `arcsin-upper.ax`, `arccos.ax`."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var neg_one = a.mk_int(-1)
    var asin_x = a.mk_unary(SYM_ARCSIN, x)
    var acos_x = a.mk_unary(SYM_ARCCOS, x)
    var x2 = _pow(a, x, 2)
    var x3 = _pow(a, x, 3)
    var x5 = _pow(a, x, 5)
    var dom_pos_cl: List[Literal] = [_not_le(a, zero, x), _not_le(a, x, one)]
    var dom_pos_op: List[Literal] = [_not_le(a, zero, x), _not_lt(a, x, one)]
    var dom_neg_cl: List[Literal] = [_not_le(a, neg_one, x), _not_le(a, x, zero)]
    var dom_neg_op: List[Literal] = [_not_lt(a, neg_one, x), _not_le(a, x, zero)]

    var m1 = _add(a, _mul(a, _q(a, 1, 6), x3), x)
    var m2 = _add(a, _mul(a, _q(a, 3, 40), x5), m1)
    var s1mx2 = a.mk_unary(SYM_SQRT, _sub(a, one, x2))
    var cf_s = _div(a, x, s1mx2)
    var zhu = _div(a, _mul(a, _q(a, 2752, 1000), x), _add(a, _q(a, 17519, 10000), s1mx2))

    _add_lower_bound(a, out, "arcsin_lower_pos_1", dom_pos_cl, m1, asin_x, y)
    _add_lower_bound(a, out, "arcsin_lower_pos_2", dom_pos_cl, m2, asin_x, y)
    _add_upper_bound(a, out, "arcsin_upper_pos_1", dom_pos_op, cf_s, asin_x, y)
    _add_upper_bound(a, out, "arcsin_upper_pos_2", dom_pos_op, zhu, asin_x, y)

    _add_upper_bound(a, out, "arcsin_upper_neg_1", dom_neg_cl, m1, asin_x, y)
    _add_upper_bound(a, out, "arcsin_upper_neg_2", dom_neg_cl, m2, asin_x, y)
    _add_lower_bound(a, out, "arcsin_lower_neg_1", dom_neg_op, cf_s, asin_x, y)
    _add_lower_bound(a, out, "arcsin_lower_neg_2", dom_neg_op, zhu, asin_x, y)

    var pi_half = _div(a, a.mk_const(SYM_PI), _q(a, 2))
    var acos_def = _sub(a, pi_half, asin_x)
    var dom_cl: List[Literal] = [_not_le(a, neg_one, x), _not_le(a, x, one)]
    _add_lower_bound(a, out, "arccos_lower", dom_cl, acos_def, acos_x, y)
    _add_upper_bound(a, out, "arccos_upper", dom_cl, acos_def, acos_x, y)

    if record_audit:
        audit.append(BoundRecord("arcsin_lower_pos_1", SYM_ARCSIN, True, m1, True, 0.0, False, True, 1.0, False))
        audit.append(BoundRecord("arcsin_lower_pos_2", SYM_ARCSIN, True, m2, True, 0.0, False, True, 1.0, False))
        audit.append(BoundRecord("arcsin_upper_pos_1", SYM_ARCSIN, False, cf_s, True, 0.0, False, True, 1.0, True))
        audit.append(BoundRecord("arcsin_upper_pos_2", SYM_ARCSIN, False, zhu, True, 0.0, False, True, 1.0, True))
        audit.append(BoundRecord("arcsin_upper_neg_1", SYM_ARCSIN, False, m1, True, -1.0, False, True, 0.0, False))
        audit.append(BoundRecord("arcsin_upper_neg_2", SYM_ARCSIN, False, m2, True, -1.0, False, True, 0.0, False))
        audit.append(BoundRecord("arcsin_lower_neg_1", SYM_ARCSIN, True, cf_s, True, -1.0, True, True, 0.0, False))
        audit.append(BoundRecord("arcsin_lower_neg_2", SYM_ARCSIN, True, zhu, True, -1.0, True, True, 0.0, False))

    if tier >= 1:
        var x7 = _pow(a, x, 7)
        var m3 = _add(a, _mul(a, _q(a, 5, 112), x7), m2)
        _add_lower_bound(a, out, "arcsin_lower_pos_3", dom_pos_cl, m3, asin_x, y)
        _add_upper_bound(a, out, "arcsin_upper_neg_3", dom_neg_cl, m3, asin_x, y)
        if record_audit:
            audit.append(BoundRecord("arcsin_lower_pos_3", SYM_ARCSIN, True, m3, True, 0.0, False, True, 1.0, False))
            audit.append(BoundRecord("arcsin_upper_neg_3", SYM_ARCSIN, False, m3, True, -1.0, False, True, 0.0, False))


def add_hyperbolic_axioms(
    mut a: TermArena,
    mut out: List[AxiomDef],
    mut audit: List[BoundRecord],
    tier: Int = 0,
    record_audit: Bool = False,
) raises:
    """`sinh`, `cosh`, `tanh` lower & upper bounds (with fixed `sinh_taylor_upper_neg1`)."""
    var x = a.mk_var_named("AX_X")
    var y = a.mk_var_named("AX_Y")
    var zero = a.mk_int(0)
    var one = a.mk_int(1)
    var sinh_x = a.mk_unary(SYM_SINH, x)
    var cosh_x = a.mk_unary(SYM_COSH, x)
    var tanh_x = a.mk_unary(SYM_TANH, x)
    var x2 = _pow(a, x, 2)
    var x3 = _pow(a, x, 3)
    var x4 = _pow(a, x, 4)

    var s_cf1 = _div(a, _mul(a, _q(a, -4), x), _mul(a, _sub(a, x, _q(a, 2)), _add(a, x, _q(a, 2))))
    var s_cf2 = _div(
        a,
        _mul(a, _mul(a, _q(a, 12), x), _add(a, x2, _q(a, 12))),
        _mul(a, _add(a, _sub(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12)), _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12))),
    )
    var s_tay1 = _add(a, x, _mul(a, _q(a, 1, 6), x3))
    _add_lower_bound(a, out, "sinh_lower_tay0_pos", [_not_le(a, zero, x)], x, sinh_x, y)
    _add_lower_bound(a, out, "sinh_lower_tay1_pos", [_not_le(a, zero, x)], s_tay1, sinh_x, y)
    _add_upper_bound(a, out, "sinh_upper_tay0_neg", [_not_le(a, x, zero)], x, sinh_x, y)
    _add_upper_bound(a, out, "sinh_upper_tay1_neg", [_not_le(a, x, zero)], s_tay1, sinh_x, y)

    _add_lower_bound(a, out, "sinh_lower_neg1", [_not_lt(a, x, zero), _not_le(a, _q(a, -3, 2), x)], s_cf1, sinh_x, y)
    _add_lower_bound(a, out, "sinh_lower_pos1", [_not_le(a, zero, x), _not_le(a, x, _q(a, 5, 2))], s_cf2, sinh_x, y)
    _add_upper_bound(a, out, "sinh_upper_pos1", [_not_le(a, zero, x), _not_le(a, x, _q(a, 3, 2))], s_cf1, sinh_x, y)
    _add_upper_bound(a, out, "sinh_upper_neg1", [_not_lt(a, x, zero), _not_le(a, _q(a, -5, 2), x)], s_cf2, sinh_x, y)

    var ch_tay2 = _add(a, one, _mul(a, _q(a, 1, 2), x2))
    var ch_tay4 = _add(a, ch_tay2, _mul(a, _q(a, 1, 24), x4))
    var c_cf0 = _div(a, _q(a, 2), _add(a, x, _q(a, 2)))
    var c_cf1 = _div(
        a,
        _mul(a, _q(a, -8), _add(a, x2, _q(a, 3))),
        _mul(a, _sub(a, x, _q(a, 2)), _add(a, _add(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12))),
    )
    var c_cf2 = _div(
        a,
        _mul(a, _q(a, 6), _add(a, _add(a, _mul(a, _q(a, 3), x4), _mul(a, _q(a, 104), x2)), _q(a, 240))),
        _mul(
            a,
            _add(a, _sub(a, x2, _mul(a, _q(a, 6), x)), _q(a, 12)),
            _add(a, _add(a, x3, _mul(a, _q(a, 12), x2)), _add(a, _mul(a, _q(a, 60), x), _q(a, 120))),
        ),
    )
    _add_lower_bound(a, out, "cosh_lower_const", List[Literal](), one, cosh_x, y)
    _add_lower_bound(a, out, "cosh_lower_tay2", List[Literal](), ch_tay2, cosh_x, y)
    _add_lower_bound(a, out, "cosh_lower_tay4", List[Literal](), ch_tay4, cosh_x, y)
    _add_lower_bound(a, out, "cosh_lower_neg1", [_not_lt(a, x, zero), _not_le(a, _q(a, -5, 2), x)], c_cf1, cosh_x, y)
    _add_lower_bound(a, out, "cosh_lower_pos1", [_not_le(a, zero, x), _not_le(a, x, _q(a, 5, 2))], c_cf2, cosh_x, y)
    _add_upper_bound(a, out, "cosh_upper_neg0", [_not_lt(a, x, zero), _not_le(a, _q(a, -3, 2), x)], c_cf0, cosh_x, y)
    _add_upper_bound(a, out, "cosh_upper_pos1", [_not_le(a, zero, x), _not_le(a, x, _q(a, 3, 2))], c_cf1, cosh_x, y)
    _add_upper_bound(a, out, "cosh_upper_neg1", [_not_lt(a, x, zero), _not_le(a, _q(a, -4), x)], c_cf2, cosh_x, y)

    var th_cf2 = _div(a, _mul(a, _q(a, 3), x), _add(a, x2, _q(a, 3)))
    var th_cf3 = _div(a, _mul(a, _add(a, x2, _q(a, 15)), x), _mul(a, _q(a, 3), _add(a, _mul(a, _q(a, 2), x2), _q(a, 5))))
    _add_lower_bound(a, out, "tanh_lower_const", List[Literal](), _q(a, -1), tanh_x, y)
    _add_upper_bound(a, out, "tanh_upper_const", List[Literal](), one, tanh_x, y)
    _add_lower_bound(a, out, "tanh_lower_neg0", [_not_lt(a, x, zero)], x, tanh_x, y)
    _add_lower_bound(a, out, "tanh_lower_neg1", [_not_lt(a, x, zero)], th_cf3, tanh_x, y)
    _add_lower_bound(a, out, "tanh_lower_pos1", [_not_le(a, zero, x)], th_cf2, tanh_x, y)
    _add_upper_bound(a, out, "tanh_upper_neg1", [_not_lt(a, x, zero)], th_cf2, tanh_x, y)
    _add_upper_bound(a, out, "tanh_upper_pos0", [_not_le(a, zero, x)], x, tanh_x, y)
    _add_upper_bound(a, out, "tanh_upper_pos1", [_not_le(a, zero, x)], th_cf3, tanh_x, y)

    if record_audit:
        audit.append(BoundRecord("sinh_lower_tay0_pos", SYM_SINH, True, x, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sinh_lower_tay1_pos", SYM_SINH, True, s_tay1, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sinh_upper_tay0_neg", SYM_SINH, False, x, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("sinh_upper_tay1_neg", SYM_SINH, False, s_tay1, False, 0.0, False, True, 0.0, False))
        audit.append(BoundRecord("cosh_lower_tay2", SYM_COSH, True, ch_tay2, False, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("cosh_lower_tay4", SYM_COSH, True, ch_tay4, False, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("sinh_lower_neg1", SYM_SINH, True, s_cf1, True, -1.5, False, True, 0.0, True))
        audit.append(BoundRecord("sinh_lower_pos1", SYM_SINH, True, s_cf2, True, 0.0, False, True, 2.5, False))
        audit.append(BoundRecord("sinh_upper_pos1", SYM_SINH, False, s_cf1, True, 0.0, False, True, 1.5, False))
        audit.append(BoundRecord("sinh_upper_neg1", SYM_SINH, False, s_cf2, True, -2.5, False, True, 0.0, True))
        audit.append(BoundRecord("cosh_lower_neg1", SYM_COSH, True, c_cf1, True, -2.5, False, True, 0.0, True))
        audit.append(BoundRecord("cosh_lower_pos1", SYM_COSH, True, c_cf2, True, 0.0, False, True, 2.5, False))
        audit.append(BoundRecord("cosh_upper_neg0", SYM_COSH, False, c_cf0, True, -1.5, False, True, 0.0, True))
        audit.append(BoundRecord("cosh_upper_pos1", SYM_COSH, False, c_cf1, True, 0.0, False, True, 1.5, False))
        audit.append(BoundRecord("cosh_upper_neg1", SYM_COSH, False, c_cf2, True, -4.0, False, True, 0.0, True))
        audit.append(BoundRecord("tanh_lower_neg0", SYM_TANH, True, x, False, 0.0, False, True, 0.0, True))
        audit.append(BoundRecord("tanh_lower_neg1", SYM_TANH, True, th_cf3, False, 0.0, False, True, 0.0, True))
        audit.append(BoundRecord("tanh_lower_pos1", SYM_TANH, True, th_cf2, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("tanh_upper_neg1", SYM_TANH, False, th_cf2, False, 0.0, False, True, 0.0, True))
        audit.append(BoundRecord("tanh_upper_pos0", SYM_TANH, False, x, True, 0.0, False, False, 0.0, False))
        audit.append(BoundRecord("tanh_upper_pos1", SYM_TANH, False, th_cf3, True, 0.0, False, False, 0.0, False))

    if tier >= 1:
        var th_cf4 = _div(
            a,
            _mul(a, _mul(a, _q(a, 5), _add(a, _mul(a, _q(a, 2), x2), _q(a, 21))), x),
            _add(a, _add(a, x4, _mul(a, _q(a, 45), x2)), _q(a, 105)),
        )
        var th_cf5 = _div(
            a,
            _mul(a, _add(a, _add(a, x4, _mul(a, _q(a, 105), x2)), _q(a, 945)), x),
            _mul(a, _q(a, 15), _add(a, _add(a, x4, _mul(a, _q(a, 28), x2)), _q(a, 63))),
        )
        _add_lower_bound(a, out, "tanh_lower_pos2", [_not_le(a, zero, x)], th_cf4, tanh_x, y)
        _add_upper_bound(a, out, "tanh_upper_neg2", [_not_lt(a, x, zero)], th_cf4, tanh_x, y)
        _add_upper_bound(a, out, "tanh_upper_pos2", [_not_le(a, zero, x)], th_cf5, tanh_x, y)
        _add_lower_bound(a, out, "tanh_lower_neg2", [_not_lt(a, x, zero)], th_cf5, tanh_x, y)

        # Fixed sinh_taylor_lower_pos1 (x >= 1) and sinh_taylor_upper_neg1 (x <= -1).
        var x5 = _pow(a, x, 5)
        var sp = _add(
            a,
            _add(a, _add(a, one, _mul(a, _q(a, 1, 3), x)), _mul(a, _q(a, 1, 18), x2)),
            _add(a, _add(a, _mul(a, _q(a, 1, 162), x3), _mul(a, _q(a, 1, 1944), x4)), _mul(a, _q(a, 1, 29160), x5)),
        )
        var dp = _add(a, _add(a, x3, _mul(a, _q(a, 6), x2)), _add(a, _mul(a, _q(a, 24), x), _q(a, 48)))
        var st_lo = _sub(a, _mul(a, _q(a, 1, 2), _pow(a, sp, 3)), _div(a, _q(a, 1152), _pow(a, dp, 2)))
        _add_lower_bound(a, out, "sinh_taylor_lower_pos1", [_not_le(a, one, x)], st_lo, sinh_x, y)

        var sm = _add(
            a,
            _add(a, _sub(a, one, _mul(a, _q(a, 1, 3), x)), _mul(a, _q(a, 1, 18), x2)),
            _sub(a, _add(a, _mul(a, _q(a, -1, 162), x3), _mul(a, _q(a, 1, 1944), x4)), _mul(a, _q(a, 1, 29160), x5)),
        )
        var dm = _add(a, _sub(a, _add(a, _neg(a, x3), _mul(a, _q(a, 6), x2)), _mul(a, _q(a, 24), x)), _q(a, 48))
        var st_hi = _add(a, _mul(a, _q(a, -1, 2), _pow(a, sm, 3)), _div(a, _q(a, 1152), _pow(a, dm, 2)))
        _add_upper_bound(a, out, "sinh_taylor_upper_neg1", [_not_le(a, x, _q(a, -1))], st_hi, sinh_x, y)

        if record_audit:
            audit.append(BoundRecord("tanh_lower_pos2", SYM_TANH, True, th_cf4, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("tanh_upper_neg2", SYM_TANH, False, th_cf4, False, 0.0, False, True, 0.0, True))
            audit.append(BoundRecord("tanh_upper_pos2", SYM_TANH, False, th_cf5, True, 0.0, False, False, 0.0, False))
            audit.append(BoundRecord("tanh_lower_neg2", SYM_TANH, True, th_cf5, False, 0.0, False, True, 0.0, True))
            audit.append(BoundRecord("sinh_taylor_lower_pos1", SYM_SINH, True, st_lo, True, 1.0, False, False, 0.0, False))
            audit.append(BoundRecord("sinh_taylor_upper_neg1", SYM_SINH, False, st_hi, False, 0.0, False, True, -1.0, False))


def collect_all_audit_bounds(mut arena: TermArena) raises -> List[BoundRecord]:
    """Return all structured `BoundRecord` entries across all families (Tier 0 + Tier 1) for soundness auditing."""
    var dummy = List[AxiomDef]()
    var audit = List[BoundRecord]()
    add_exp_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_ln_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_trig_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_tan_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_sqrt_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_cbrt_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_arctan_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_arcsin_arccos_axioms(arena, dummy, audit, tier=1, record_audit=True)
    add_hyperbolic_axioms(arena, dummy, audit, tier=1, record_audit=True)
    return audit^


def auto_include_axioms(
    mut arena: TermArena,
    goal_clauses: List[List[Literal]],
    tier: Int = 0,
) raises -> List[AxiomDef]:
    """Inspect special functions occurring in `goal_clauses` and load only needed bound families."""
    var syms = Dict[SymId, Bool]()
    for i in range(len(goal_clauses)):
        ref cl = goal_clauses[i]
        for j in range(len(cl)):
            arena.collect_special_syms(cl[j].atom, syms)
    # Transitive dependencies between families.
    if SYM_ARCCOS in syms:
        syms[SYM_ARCSIN] = True
    if SYM_ARCSIN in syms:
        syms[SYM_SQRT] = True
    if SYM_LOG in syms:
        syms[SYM_LN] = True
    if SYM_NTHRT in syms:
        syms[SYM_SQRT] = True
        syms[SYM_CBRT] = True

    var out = List[AxiomDef]()
    var no_audit = List[BoundRecord]()
    add_general_axioms(arena, out)
    if SYM_ABS in syms:
        add_abs_axioms(arena, out)
    if (SYM_MIN in syms) or (SYM_MAX in syms):
        add_minmax_axioms(arena, out)
    if SYM_EXP in syms:
        add_exp_axioms(arena, out, no_audit, tier=tier)
    if SYM_LN in syms:
        add_ln_axioms(arena, out, no_audit, tier=tier)
    if SYM_LOG in syms:
        add_log_axioms(arena, out)
    if (SYM_SIN in syms) or (SYM_COS in syms):
        add_trig_axioms(arena, out, no_audit, tier=tier)
    if SYM_TAN in syms:
        add_tan_axioms(arena, out, no_audit, tier=tier)
    if SYM_SQRT in syms:
        add_sqrt_axioms(arena, out, no_audit, tier=tier)
    if SYM_CBRT in syms:
        add_cbrt_axioms(arena, out, no_audit, tier=tier)
    if SYM_NTHRT in syms:
        add_nthrt_axioms(arena, out)
    if SYM_ARCTAN in syms:
        add_arctan_axioms(arena, out, no_audit, tier=tier)
    if (SYM_ARCSIN in syms) or (SYM_ARCCOS in syms):
        add_arcsin_arccos_axioms(arena, out, no_audit, tier=tier)
    if (SYM_SINH in syms) or (SYM_COSH in syms) or (SYM_TANH in syms):
        add_hyperbolic_axioms(arena, out, no_audit, tier=tier)
    return out^
