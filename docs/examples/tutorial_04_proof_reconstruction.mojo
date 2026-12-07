"""Tutorial Part 4: Finite-real domain guards and independent proof reconstruction."""

from std.testing import assert_true, assert_false, assert_equal
from metitarski import Context, Expr, Real, RatVal, Ne, exp, cos, ln
from metitarski_judgment import (
    MetiTarskiEngine,
    engine_outcome_status, engine_outcome_is_checked, engine_outcome_message, engine_outcome_recipe,
    ENGINE_PROVED_CHECKED, ENGINE_REFUSED_DOMAIN,
    DEP_EXTERNAL, EVIDENCE_CHECKED,
)


def main() raises:
    var ctx = Context()
    var x = Real("x", ctx)
    var y = Real("y", ctx)
    var engine = MetiTarskiEngine()

    # 1. Without finite-real guards, ordered/special-function goals are refused.
    var empty_vars = List[Expr]()
    var refused = engine.prove_checked(exp(x) > 0, real_vars=empty_vars).get[0]().value.copy()
    assert_equal(engine_outcome_status(refused), ENGINE_REFUSED_DOMAIN)
    print("[Domain Refused]", engine_outcome_message(refused))

    # 2. Once real(x) is certified, cos(x) - 1 + x^2/2 >= 0 proves with ZERO external claims.
    var out2 = engine.prove_checked(cos(x) - 1 + x**2 / 2 >= 0, real_vars=[x]).get[0]().value.copy()
    assert_equal(engine_outcome_status(out2), ENGINE_PROVED_CHECKED)
    var rec2 = engine_outcome_recipe(out2).value().copy()
    assert_true(rec2.verified)
    assert_equal(rec2.evidence_level, EVIDENCE_CHECKED)
    assert_false(rec2.has_external_claims())
    print("[Verified Native] cos_t | ops:", len(rec2.ops), "| external_claims:", len(rec2.external_claims))

    # 3. Multivariate 2-variable proof explicitly flags z3_mojo QF_NRA steps as DEP_EXTERNAL.
    var out3 = engine.prove_checked(
        RatVal(1, 2, ctx) * ln(x / y) > (x - y) / (x + y),
        real_vars=[x, y],
        assume=[y > 0, y < x],
    ).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(out3))
    var rec3 = engine_outcome_recipe(out3).value().copy()
    assert_true(rec3.has_external_claims())
    assert_true(rec3.has_dependency_class(DEP_EXTERNAL))
    print("[Verified External] ln_ratio | ops:", len(rec3.ops), "| external_claims:", len(rec3.external_claims))

    # 4. Division-by-zero safety: unguarded `1 / x != 0` is NOT proved, guarded IS proved.
    assert_false(engine_outcome_is_checked(engine.prove_checked(Ne(1 / x, 0), real_vars=[x]).get[0]().value.copy()))
    assert_true(engine_outcome_is_checked(engine.prove_checked(Ne(1 / x, 0), real_vars=[x], assume=[Ne(x, 0)]).get[0]().value.copy()))
    print("[Div-Zero Safe] Unguarded 1/x != 0 rejected; guarded x != 0 => 1/x != 0 verified.")
