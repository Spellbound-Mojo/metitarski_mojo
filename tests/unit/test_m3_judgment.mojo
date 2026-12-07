"""Milestone M3 tests: Gates MT-G5 (Scalar domain & div-by-zero), MT-G6 (proof reconstruction &
EvidenceLevel/DependencyClass accuracy), and MT-G8 (adversarial fault injection).
"""

from std.testing import assert_true, assert_false, assert_equal, TestSuite
from metitarski import (
    TermArena, Literal, ProofId, MTProof,
    prove_result_proof, prove_result_proof_root,
    INF_ASSUME, INF_AXIOM, INF_RESOLVE, INF_DECISION,
    parse_tptp_conjecture,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_POW, SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_ARCTAN, SYM_SQRT, SYM_ABS,
)
from metitarski_judgment import (
    DomainContext, MetiTarskiEngine, reconstruct_recipe,
    engine_outcome_status, engine_outcome_is_checked, engine_outcome_message,
    engine_outcome_domain_check, engine_outcome_recipe, engine_outcome_prove_result,
    domain_missing_real_symbols,
    ENGINE_PROVED_CHECKED, ENGINE_REFUSED_DOMAIN, ENGINE_COUNTEREXAMPLE, ENGINE_INCOMPLETE,
    DEP_CORE, DEP_THEOREM, DEP_IMPORTED_STATEMENT, DEP_EXTERNAL,
    EVIDENCE_CHECKED, EVIDENCE_UNCHECKED,
)


def _declare_all_skolems_real(arena: TermArena) -> DomainContext:
    var ctx = DomainContext()
    for i in range(len(arena.sym_names)):
        var sid = UInt16(i)
        if arena.is_skolem_sym(sid):
            ctx.declare_real_sym(sid)
    return ctx^


def test_mt_g5_scalar_domain_and_divzero_soundness() raises:
    """Gate MT-G5: Refuse unguarded non-real Scalar goals; preserve x != 0 division guards."""
    var engine = MetiTarskiEngine()

    # 1. Without real(x), `exp(x) > 0` MUST be refused!
    var a1 = TermArena()
    var x1 = a1.fresh_skolem("x")
    var neg_exp_pos = Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_EXP, x1), a1.mk_int(0)))
    var empty_ctx = DomainContext()
    var r_refused = engine.prove_checked(a1, [[neg_exp_pos]], empty_ctx).get[0]().value.copy()
    assert_equal(engine_outcome_status(r_refused), ENGINE_REFUSED_DOMAIN)
    assert_true(len(domain_missing_real_symbols(engine_outcome_domain_check(r_refused))) == 1)

    # 2. Without real(x), `sin(x) <= 1` MUST be refused!
    var a2 = TermArena()
    var x2 = a2.fresh_skolem("x")
    var neg_sin_le1 = Literal(True, a2.mk_binary(SYM_LE, a2.mk_unary(SYM_SIN, x2), a2.mk_int(1)))
    var r_sin_refused = engine.prove_checked(a2, [[neg_sin_le1]], empty_ctx).get[0]().value.copy()
    assert_equal(engine_outcome_status(r_sin_refused), ENGINE_REFUSED_DOMAIN)

    # 3. Once real(x) IS declared, both `exp(x) > 0` and `sin(x) <= 1` prove and independently verify!
    var ctx1 = DomainContext()
    ctx1.declare_real(a1, x1)
    var r_ok1 = engine.prove_checked(a1, [[neg_exp_pos]], ctx1).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(r_ok1))
    assert_true(engine_outcome_recipe(r_ok1).value().verified)

    var ctx2 = DomainContext()
    ctx2.declare_real(a2, x2)
    var r_ok2 = engine.prove_checked(a2, [[neg_sin_le1]], ctx2).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(r_ok2))
    assert_true(engine_outcome_recipe(r_ok2).value().verified)

    # 4. Division-by-zero soundness: `x / x = 1`, `1 / x != 0`, and `0 / x = 0` WITHOUT `x != 0`
    #    MUST NOT be falsely proved!
    var a3 = TermArena()
    var x3 = a3.fresh_skolem("x")
    var neg_div_eq = Literal(True, a3.mk_binary(SYM_EQ, a3.mk_binary(SYM_DIV, x3, x3), a3.mk_int(1)))
    var ctx3 = DomainContext()
    ctx3.declare_real(a3, x3)
    var r_div = engine.prove_checked(a3, [[neg_div_eq]], ctx3).get[0]().value.copy()
    assert_false(engine_outcome_is_checked(r_div))

    var a4 = TermArena()
    var p4 = parse_tptp_conjecture(a4, "fof(inv_nz_unguarded, conjecture, ! [X] : (1 / X != 0)).")
    var r4 = engine.prove_checked(a4, p4[1], _declare_all_skolems_real(a4)).get[0]().value.copy()
    assert_false(engine_outcome_is_checked(r4))

    var a5 = TermArena()
    var p5 = parse_tptp_conjecture(a5, "fof(inv_nz_guarded, conjecture, ! [X] : (X != 0 => 1 / X != 0)).")
    var r5 = engine.prove_checked(a5, p5[1], _declare_all_skolems_real(a5)).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(r5))
    assert_true(engine_outcome_recipe(r5).value().verified)

    var a6 = TermArena()
    var p6 = parse_tptp_conjecture(a6, "fof(zero_div_unguarded, conjecture, ! [X] : (0 / X = 0)).")
    var r6 = engine.prove_checked(a6, p6[1], _declare_all_skolems_real(a6)).get[0]().value.copy()
    assert_false(engine_outcome_is_checked(r6))

    # 5. Pole soundness (modeled on `nfm-middle-right-verify-2`, where MetiTarski 2.4 relies on
    #    totalized `x/0 = 0`): `arctan(1 / (X - 1)) > -3*pi/4` on `(0, 2)` has a pole at `X = 1`
    #    and MUST NOT be falsely proved under `Scalar`; on pole-free `(1.1, 2)` it MUST prove & verify!
    var a7 = TermArena()
    var p7 = parse_tptp_conjecture(
        a7,
        "fof(atan_pole_unsafe, conjecture, ! [X] : ((0 < X & X < 2) => -3*pi/4 < arctan(1 / (X - 1)))).",
    )
    var r7 = engine.prove_checked(a7, p7[1], _declare_all_skolems_real(a7)).get[0]().value.copy()
    assert_false(engine_outcome_is_checked(r7))

    var a8 = TermArena()
    var p8 = parse_tptp_conjecture(
        a8,
        "fof(atan_pole_free, conjecture, ! [X] : ((11/10 < X & X < 2) => -3*pi/4 < arctan(1 / (X - 1)))).",
    )
    var r8 = engine.prove_checked(a8, p8[1], _declare_all_skolems_real(a8)).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(r8))
    assert_true(engine_outcome_recipe(r8).value().verified)

    print("  [PASS] Gate MT-G5: Scalar domain refusals, real(x) acceptance, x/0 & pole soundness verified")


def test_mt_g6_table1_reconstruction_and_evidence_labels() raises:
    """Gate MT-G6: Reconstruct & independently verify Table 1 + SplitStack + nested ln proofs."""
    var engine = MetiTarskiEngine()
    var tptp_cases: List[String] = [
        "fof(cos_t, conjecture, ! [X] : (cos(X) - 1 + X^2/2 >= 0)).",
        "fof(exp_t, conjecture, ! [X] : ((0 <= X & X <= 1) => exp(X - X^2) <= 1 + X)).",
        "fof(ln_t, conjecture, ! [X] : (0 <= X => 2*X/(2 + X) <= ln(1 + X))).",
        "fof(ln_ratio, conjecture, ! [X, Y] : ((0 < Y & Y < X) => (1/2)*ln(X/Y) > (X - Y)/(X + Y))).",
        "fof(atan_t, conjecture, ! [X] : (0 < X => (X + 1/X)*arctan(X) > 1)).",
        "fof(abs_exp, conjecture, ! [X] : (abs(exp(X) - 1) <= exp(abs(X)) - 1)).",
        "fof(exp_p1, conjecture, ! [X] : ((0 <= X & X <= 1) => exp(X) - (1 + X) <= X^2 * exp(X))).",
        "fof(sqrt_p1, conjecture, ! [X] : ((0 <= X & X <= 2) => sqrt(X) + sqrt(3) < 3.15)).",
        "fof(split_disj, conjecture, ! [X] : ((X <= -1 | 1 <= X) => exp(abs(X)) >= 2)).",
        "fof(log_p1, conjecture, ! [X] : (1 < X => 1 <= ln(2.79 + ln(X)))).",
    ]

    for i in range(len(tptp_cases)):
        var a = TermArena()
        var parsed = parse_tptp_conjecture(a, tptp_cases[i])
        var ctx = _declare_all_skolems_real(a)
        var out = engine.prove_checked(a, parsed[1], ctx).get[0]().value.copy()
        if not engine_outcome_is_checked(out):
            print("  [FAIL MT-G6]", parsed[0], "status:", Int(engine_outcome_status(out)), "msg:", engine_outcome_message(out))
        assert_true(engine_outcome_is_checked(out))
        var rec = engine_outcome_recipe(out).value().copy()
        assert_true(rec.verified)
        assert_equal(rec.evidence_level, EVIDENCE_CHECKED)
        # Verify cos_t has ZERO EXTERNAL dependencies (closed purely by exact arith/ICP/Sturm)!
        if parsed[0] == "cos_t":
            assert_false(rec.has_external_claims())
            assert_false(rec.has_dependency_class(DEP_EXTERNAL))
        # Verify 2-variable nonlinear ln_ratio explicitly records its EXTERNAL RCF claims!
        if parsed[0] == "ln_ratio":
            assert_true(rec.has_external_claims())
            assert_true(rec.has_dependency_class(DEP_EXTERNAL))
        print(
            "  [CHECKED]", parsed[0],
            "| ops:", len(rec.ops),
            "| ext_claims:", len(rec.external_claims),
            "| dep_classes:", len(rec.dependency_classes),
        )


def test_mt_g8_adversarial_fault_injection() raises:
    """Gate MT-G8: Corrupting ANY inference step or RCF premise is caught 100% by `reconstruct_recipe`."""
    # First obtain a genuine verified proof of `cos(X) - 1 + X^2/2 >= 0`.
    var a = TermArena()
    var parsed = parse_tptp_conjecture(a, "fof(cos_t, conjecture, ! [X] : (cos(X) - 1 + X^2/2 >= 0)).")
    var ctx = _declare_all_skolems_real(a)
    var engine = MetiTarskiEngine()
    var ok_out = engine.prove_checked(a, parsed[1], ctx).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(ok_out))
    var base_res = engine_outcome_prove_result(ok_out).value().copy()

    # Fault 1: Forged INF_ASSUME not in goal clauses!
    var p1 = MTProof()
    var bad_assume = p1.record(INF_ASSUME, [Literal(False, a.mk_binary(SYM_LE, a.mk_int(1), a.mk_int(0)))], List[ProofId](), "forged_assume")
    var bad_root1 = p1.record(INF_DECISION, List[Literal](), [bad_assume], "rcf_contradiction")
    var r1 = reconstruct_recipe(a, parsed[1], p1, bad_root1)
    assert_false(r1.verified)
    assert_equal(r1.evidence_level, EVIDENCE_UNCHECKED)

    # Fault 2: Forged INF_AXIOM (`2 <= cos(X)`)!
    var p2 = MTProof()
    var v_x = a.mk_var_named("FAKE_X")
    var fake_ax = p2.record(INF_AXIOM, [Literal(False, a.mk_binary(SYM_LE, a.mk_int(2), a.mk_unary(SYM_COS, v_x)))], List[ProofId](), "fake_cos_axiom")
    var bad_root2 = p2.record(INF_DECISION, List[Literal](), [fake_ax], "rcf_contradiction")
    var r2 = reconstruct_recipe(a, parsed[1], p2, bad_root2)
    assert_false(r2.verified)

    # Fault 3: Corrupted INF_DECISION claiming `rcf_contradiction` from SAT premises (`0 <= x`)!
    var a_sat = TermArena()
    var xs = a_sat.fresh_skolem("x")
    var sat_goal: List[List[Literal]] = [[Literal(False, a_sat.mk_binary(SYM_LE, a_sat.mk_int(0), xs))]]
    var p3 = MTProof()
    var s_ass = p3.record(INF_ASSUME, [Literal(False, a_sat.mk_binary(SYM_LE, a_sat.mk_int(0), xs))], List[ProofId](), "goal_0")
    var bad_rcf = p3.record(INF_DECISION, List[Literal](), [s_ass], "rcf_contradiction")
    var r3 = reconstruct_recipe(a_sat, sat_goal, p3, bad_rcf)
    assert_false(r3.verified)

    # Fault 4: Corrupted INF_RESOLVE *inside the proof cone* (illegally altering a cone step)!
    var p4 = prove_result_proof(base_res).value().copy()
    var cone4 = p4.extract_cone(prove_result_proof_root(base_res))
    var corrupted_resolve = False
    for i in range(len(cone4)):
        if cone4[i].rule == INF_RESOLVE:
            var target_id = Int(cone4[i].id)
            p4.steps[target_id].conclusion = [Literal(False, a.mk_binary(SYM_LE, a.mk_int(0), a.mk_int(1)))]
            corrupted_resolve = True
            break
    assert_true(corrupted_resolve)
    var r4 = reconstruct_recipe(a, parsed[1], p4, prove_result_proof_root(base_res))
    assert_false(r4.verified)

    # Fault 5: Non-empty root step!
    var p5 = prove_result_proof(base_res).value().copy()
    p5.steps[Int(prove_result_proof_root(base_res))].conclusion = [Literal(False, a.mk_binary(SYM_LE, a.mk_int(0), a.mk_int(1)))]
    var r5 = reconstruct_recipe(a, parsed[1], p5, prove_result_proof_root(base_res))
    assert_false(r5.verified)

    # Fault 6: Corrupted `alg_lit_del` inside the proof cone of `exp_t` (fabricating a literal)!
    var a_exp = TermArena()
    var p_exp = parse_tptp_conjecture(a_exp, "fof(exp_t, conjecture, ! [X] : ((0 <= X & X <= 1) => exp(X - X^2) <= 1 + X)).")
    var out_exp = engine.prove_checked(a_exp, p_exp[1], _declare_all_skolems_real(a_exp)).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(out_exp))
    var res_exp = engine_outcome_prove_result(out_exp).value().copy()
    var p6 = prove_result_proof(res_exp).value().copy()
    var cone6 = p6.extract_cone(prove_result_proof_root(res_exp))
    var corrupted_del = False
    for i in range(len(cone6)):
        if cone6[i].rule == INF_DECISION and cone6[i].note == "alg_lit_del":
            var tid = Int(cone6[i].id)
            p6.steps[tid].conclusion.append(Literal(False, a_exp.mk_binary(SYM_LE, a_exp.mk_int(1), a_exp.mk_int(0))))
            corrupted_del = True
            break
    assert_true(corrupted_del)
    var r6 = reconstruct_recipe(a_exp, p_exp[1], p6, prove_result_proof_root(res_exp))
    assert_false(r6.verified)

    print("  [PASS] Gate MT-G8: All 6 adversarial proof corruptions caught 100% by independent verifier")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
