"""Unit tests for Track A MetiTarski 2.4 faithfulness items.

Covers:
- Item 2: KBO weights, subterm_coeff, arityPrecedence, overflow-free Integer fallback, atomToTerms
- Item 3: Horner-form spoly_to_term, quotient-before-special isolation, nontrivRat, split largestLiterals/Skolem
- Item 6: WaitingQueue exact formula & default max_weight=2000.0
- Item 8: FOF free-var rejection, missing-include warnings, first-class lgen/interval, TSTP formatter, SMT-LIB2 I/O
- Item 9: Sound sqrt domain guards in _simp_rel_zero
"""

from std.testing import assert_true, assert_false, assert_equal
from apn_mojo import Rational
from metitarski import (
    TermArena, Literal, Clause, ProofId, MTProof, NO_PROOF,
    prove_result_proof, prove_result_proof_root,
    INF_ASSUME, INF_AXIOM, INF_RESOLVE, INF_CASE_SPLIT, INF_DECISION,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW, SYM_LE, SYM_EQ,
    SYM_EXP, SYM_SINH, SYM_COSH, SYM_TANH, SYM_LN, SYM_SIN, SYM_COS, SYM_TAN, SYM_ARCTAN, SYM_ARCCOS, SYM_ARCSIN,
    SYM_SQRT, SYM_CBRT, SYM_NTHRT, SYM_MIN, SYM_MAX, SYM_ABS, SYM_PI,
    KBO_LESS, KBO_EQUAL, KBO_GREATER, KBO_INCOMPARABLE,
    kbo_compare, select_maximal_literals,
    simplify_literal_arith, simplify_clause_arith,
    product_split_clause, equals_split_clause, square_split_clause,
    parse_tptp_conjecture,
    Context, Formula, Real, ExistsReal, AxiomVar, Function, Axiom, LowerBoundAxiom,
    RealVal, RatVal, Eq, Solver, ProverConfig, build_goal_clauses, check_sat, RCF_UNSAT,
    sqrt, cbrt, nthrt, tan, ln, arcsin, arccos, exp, pi, prove,
)
from metitarski.clause import simplify_clause_eq_rules, expand_abbrevs_one_step
from metitarski.kbo import sym_weight, sym_subterm_coeff, sym_precedence
from metitarski.poly import _horner_priority_gt
from metitarski.arith import (
    lower_rfrac, spoly_to_term, _is_elem_prod, is_arith_tautology,
    _has_piecewise_sym, _collect_mul_factors, _drop_subsumed_zero_eqs,
    LIT_KEEP, LIT_TRUE, LIT_FALSE,
)
from metitarski.formula import (
    FNode, FM_LIT, FM_NOT, FM_AND, FM_OR, FM_IFF, FM_FORALL, FM_EXISTS,
    parse_exact_rational, formula_to_cnf, skolemize_and_cnf, split_goal_formula,
)
from metitarski.waiting import (
    WaitingQueue, clause_priority_weight, DEFAULT_MAX_WEIGHT, _clause_typed_symbols_and_vars,
)
from metitarski.tptp import (
    format_tstp_proof, parse_smt2_conjecture, format_smt2_clauses,
    parse_tptp_file, parse_smt2_file, _check_missing_includes,
)
from metitarski_judgment import (
    DomainContext, MetiTarskiEngine, classify_scalar_domain, domain_check_status, reconstruct_recipe,
    engine_outcome_status, engine_outcome_is_checked, engine_outcome_domain_check, engine_outcome_recipe,
    DOMAIN_OK, DOMAIN_MISSING_REAL_GUARD, ENGINE_REFUSED_DOMAIN,
    DEP_THEOREM, DEP_IMPORTED_STATEMENT, DEP_EXTERNAL, OP_RCF_EXTERNAL_CLAIM,
)
from metitarski_judgment.domain_check import DOMAIN_OUT_OF_DOMAIN, DOMAIN_EMPTY_GOAL
from metitarski_judgment.reconstruct import _clauses_alpha_equiv


def test_item2_kbo_and_atom_to_terms() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    var u_sym = a.intern_sym("my_user_fn")
    var p_sym = a.intern_sym("pow")

    # 1. Exact MetiTarski 2.4 weights (`KnuthBendixOrder.sml:43-91`, with `arccos=5500 > pi/2 - arcsin`)
    assert_equal(sym_weight(a, SYM_ARCCOS, 1), 5500)
    assert_equal(sym_weight(a, SYM_ARCSIN, 1), 5000)
    assert_equal(sym_weight(a, SYM_MIN, 2), 5)
    assert_equal(sym_weight(a, SYM_MAX, 2), 5)
    assert_equal(sym_weight(a, u_sym, 1), 5)
    assert_equal(sym_weight(a, p_sym, 2), 5500)

    # 2. Exact subterm coefficients (`KnuthBendixOrder.sml:98-146`)
    assert_equal(sym_subterm_coeff(a, u_sym, 1), 1000)
    assert_equal(sym_subterm_coeff(a, p_sym, 2), 10000)
    assert_equal(sym_subterm_coeff(a, SYM_MIN, 2), 1)
    assert_equal(sym_subterm_coeff(a, SYM_ARCCOS, 1), 200)

    # 3. `arityPrecedence`: arity first, then alphabetical name
    assert_equal(sym_precedence(a, SYM_SIN, SYM_COS, 1, 1), 1)   # "sin" > "cos"
    assert_equal(sym_precedence(a, SYM_COS, SYM_SIN, 1, 1), -1)
    assert_equal(sym_precedence(a, SYM_MIN, SYM_EXP, 2, 1), 1)   # arity 2 > arity 1

    # 4. Overflow-free KBO on deeply nested special functions (`100^7 > 10^12` triggers Integer fallback)
    var t1 = x
    var t2 = y
    for _ in range(7):
        t1 = a.mk_unary(SYM_EXP, t1)
        t2 = a.mk_unary(SYM_EXP, t2)
    # t1 has larger child (`x` vs `y`: "x" < "y" alphabetically so t2 > t1)
    assert_equal(kbo_compare(a, t2, t1).get[0]().value.copy(), KBO_GREATER)
    var t3 = a.mk_unary(SYM_EXP, t1)
    assert_equal(kbo_compare(a, t3, t2).get[0]().value.copy(), KBO_GREATER)

    # 5. `atomToTerms`: `l = r` unpacked into `[l, r]` (doesn't get artificial `+5` weight over `<=`)
    # Compare `sin(x) = x` (terms: `[sin(x), x]`, max weight = 3500 + 500 = 4000)
    # vs `sin(x) <= 0` (term: `[sin(x) <= 0]`, weight = 5 + 4000 + 1 = 4006)
    var lit_eq = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, x), x))
    var lit_le = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), a.mk_int(0)))
    var sel = select_maximal_literals(a, [lit_eq, lit_le]).get[0]().value.copy()
    # Under `atomToTerms`, both `sin(x)` and `x` are strictly less than `sin(x) <= 0`, so only `lit_le` is maximal!
    assert_equal(len(sel), 1)
    assert_equal(sel[0], 1)
    print("  [PASS] Item 2: KBO weights, arityPrecedence, Integer fallback, atomToTerms")


def test_item3_and_item9_arith() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")

    # 1. Horner-form `spoly_to_term`: `1 + 2*x + 3*x^2` emits nested `*` without `^`
    var x2 = a.mk_binary(SYM_POW, x, a.mk_int(2))
    var poly_t = a.mk_binary(SYM_ADD, a.mk_int(1), a.mk_binary(SYM_ADD, a.mk_binary(SYM_MUL, a.mk_int(2), x), a.mk_binary(SYM_MUL, a.mk_int(3), x2)))
    var rf = lower_rfrac(a, poly_t)
    assert_true(Bool(rf))
    var reified = spoly_to_term(a, rf.value().num)
    var formatted = a.format_term(reified)
    assert_false("^" in formatted)

    # 2. Quotient-before-special isolation (`Poly.sml:60-69`): `1/y + sin(x) <= 0` isolates `1/y` outermost
    var inv_y = a.mk_binary(SYM_DIV, a.mk_int(1), y)
    var sum = a.mk_binary(SYM_ADD, inv_y, a.mk_unary(SYM_SIN, x))
    var lit_q = Literal(False, a.mk_binary(SYM_LE, sum, a.mk_int(0)))
    var simp_q = simplify_literal_arith(a, lit_q).get[0]().value.copy()
    assert_equal(simp_q[0], LIT_KEEP)
    var q_str = a.format_term(simp_q[1].atom)
    assert_true("/" in q_str)

    # 3. `equals_split_clause` requires maximal literal & Skolem constant (`Active.sml:117,134`)
    var v_var = a.mk_var_named("V")
    var eq_no_sk = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, v_var), v_var))
    assert_equal(len(equals_split_clause(a, [eq_no_sk]).get[0]().value.copy()), 0)

    # 4. Item 9 soundness: `sqrt(x) >= 0` WITHOUT `x >= 0` MUST NOT be falsely proved!
    var ctx = Context()
    var rx = Real("x", ctx)
    var r_unguarded = prove(sqrt(rx) >= 0).get[0]().value.copy()
    assert_false(r_unguarded.is_proved())
    # With `x >= 0`, it proves immediately!
    var r_guarded = prove(sqrt(rx) >= 0, assume=[rx >= 0]).get[0]().value.copy()
    assert_true(r_guarded.is_proved())
    # `sqrt(x^2) >= 0` proves without extra hypothesis since `x^2 >= 0`!
    var r_sq = prove(sqrt(rx**2) >= 0).get[0]().value.copy()
    assert_true(r_sq.is_proved())
    print("  [PASS] Items 3 & 9: Horner form, quotient-first isolation, split guards, sound sqrt")


def test_item6_waiting() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var lit = Literal(False, a.mk_binary(SYM_LE, x, a.mk_int(1)))
    var c_sos = Clause(1, [lit], is_sos=True, distance=1.0)
    var c_non = Clause(1, [lit], is_sos=False, distance=1.0)
    var w_sos = clause_priority_weight(a, c_sos)
    var w_non = clause_priority_weight(a, c_non)
    # Non-SOS gets exact 2.0x penalty (`Waiting.sml:191`)
    assert_true(w_non > 1.99 * w_sos and w_non < 2.01 * w_sos)
    var q = WaitingQueue()
    assert_equal(q.max_weight, DEFAULT_MAX_WEIGHT)

    # Shared DAG occurrences retain their original multiplicities, including depth-aware SF weights.
    var vx = a.mk_var_named("WEIGHT_X")
    var shared = a.mk_binary(SYM_MUL, a.mk_unary(SYM_SIN, vx), vx)
    var dag_lhs = a.mk_binary(SYM_ADD, shared, shared)
    var dag_lit = Literal(False, a.mk_binary(SYM_LE, dag_lhs, a.mk_int(0)))
    var dag_clause = Clause(2, [dag_lit], is_sos=True, distance=1.0)
    var dag_sv = _clause_typed_symbols_and_vars(a, dag_clause)
    assert_equal(dag_sv[0], 913)
    assert_equal(dag_sv[1], 1)
    print("  [PASS] Item 6: WaitingQueue exact formula, max_weight, and shared-DAG multiplicities")


def test_item8_tptp_tstp_smt2() raises:
    var a = TermArena()
    # 1. FOF free-variable rejection (`metis.sml:1078-1099`)
    var raised = False
    try:
        _ = parse_tptp_conjecture(a, "fof(bad_free, conjecture, exp(X) >= 1 + X).")
    except e:
        raised = "free variable" in String(e)
    assert_true(raised)

    # 2. Missing-include warning detection (`metis.sml:1114`)
    var p = parse_tptp_conjecture(a, "fof(ok_exp, conjecture, ! [X] : (exp(X) >= 1 + X)).")
    var warns = _check_missing_includes(a, p[1], ["Axioms/general.ax"])
    assert_equal(len(warns), 1)
    assert_true("exp" in warns[0])

    # 3. First-class `interval` preservation when `expand_lgen=False`
    var p_iv = parse_tptp_conjecture(
        a,
        "fof(iv_test, conjecture, ! [X] : (X : (= 0, 1 =) => exp(X) >= 1)).",
        expand_lgen=False,
    )
    var saw_interval = False
    for ci in range(len(p_iv[1])):
        for li in range(len(p_iv[1][ci])):
            if "interval" in a.format_term(p_iv[1][ci][li].atom):
                saw_interval = True
    assert_true(saw_interval)

    # 4. Standard TSTP CNFRefutation formatting
    var ctx = Context()
    var x = Real("x", ctx)
    var res = prove(exp(x) >= 1 + x).get[0]().value.copy()
    assert_true(res.is_proved())
    var tstp = format_tstp_proof(ctx.arena(), "exp_lb", prove_result_proof(res).value(), prove_result_proof_root(res))
    assert_true("% SZS status Theorem for exp_lb" in tstp)
    assert_true("% SZS output start CNFRefutation for exp_lb" in tstp)
    assert_true("$false" in tstp)

    # 5. SMT-LIB2 reader + writer round-trip
    var a2 = TermArena()
    var smt_src = """
    (set-logic QF_NRA)
    (declare-fun x () Real)
    (assert (not (>= (exp x) (+ 1 x))))
    (check-sat)
    """
    var smt_prob = parse_smt2_conjecture(a2, smt_src, "smt_exp")
    assert_equal(len(smt_prob.goal_clauses), 1)
    var smt_out = format_smt2_clauses(a2, smt_prob.goal_clauses)
    assert_true("(declare-fun x () Real)" in smt_out)
    assert_true("(check-sat)" in smt_out)
    print("  [PASS] Item 8: FOF free-var rejection, missing-include warnings, interval mode, TSTP, SMT-LIB2")


def test_round2_skolem_definitional_cnf_and_transitive_includes() raises:
    # 1. Polarity-aware quantifier Skolemization under implication LHS:
    #    `(! [X] : 0 <= X) => 0 <= 1` negated is `(! [X] : 0 <= X) & ~(0 <= 1)`:
    #    `X` on LHS of `=>` MUST stay a universal variable (non-ground), NOT a Skolem constant!
    var a1 = TermArena()
    var p_imp = parse_tptp_conjecture(
        a1,
        "fof(pol_imp, conjecture, (! [X] : (0 <= X)) => (0 <= 1)).",
    )
    var found_nonground_x = False
    for ci in range(len(p_imp[1])):
        for li in range(len(p_imp[1][ci])):
            if not a1.is_ground(p_imp[1][ci][li].atom):
                found_nonground_x = True
    assert_true(found_nonground_x)

    # 2. Alternating quantifiers `? [X] : ! [Y] : (X <= Y)` (negated: `! [X] : ? [Y] : ~(X <= Y)`):
    #    `Y` MUST become a unary Skolem function `sko_Y_...(V)` applied to universal `X`!
    var a2 = TermArena()
    var p_alt = parse_tptp_conjecture(
        a2,
        "fof(alt_q, conjecture, ? [X] : ! [Y] : (X <= Y)).",
    )
    assert_equal(len(p_alt[1]), 1)
    assert_equal(len(p_alt[1][0]), 1)
    var alt_atom = p_alt[1][0][0].atom
    var alt_lhs = a2.arg(alt_atom, 0)
    var alt_rhs = a2.arg(alt_atom, 1)
    assert_true(a2.is_var(alt_lhs))
    assert_true(a2.is_app(alt_rhs))
    assert_equal(Int(a2.nodes[Int(alt_rhs)].arity), 1)
    assert_true(a2.is_skolem_sym(a2.nodes[Int(alt_rhs)].sym))
    assert_equal(a2.arg(alt_rhs, 0), alt_lhs)

    # 3. Plaisted-Greenbaum Tseitin definitional CNF fallback prevents 2^8 = 256 clause blowup:
    var a3 = TermArena()
    var dummy = Literal(False, 0)
    var nodes = List[FNode]()
    var disj_root = -1
    for i in range(8):
        var s1 = a3.fresh_skolem(String("a", i))
        var s2 = a3.fresh_skolem(String("b", i))
        var l1 = Literal(False, a3.mk_binary(SYM_LE, s1, a3.mk_int(0)))
        var l2 = Literal(False, a3.mk_binary(SYM_LE, s2, a3.mk_int(0)))
        nodes.append(FNode(FM_LIT, -1, -1, l1))
        var n1 = len(nodes) - 1
        nodes.append(FNode(FM_LIT, -1, -1, l2))
        var n2 = len(nodes) - 1
        nodes.append(FNode(FM_AND, n1, n2, dummy))
        var conj = len(nodes) - 1
        if disj_root < 0:
            disj_root = conj
        else:
            nodes.append(FNode(FM_OR, disj_root, conj, dummy))
            disj_root = len(nodes) - 1
    var cnf = skolemize_and_cnf(a3, nodes, disj_root, False, max_clauses=512, tseitin_threshold=16)
    assert_true(len(cnf) < 48)
    var saw_def_pred = False
    for ci in range(len(cnf)):
        for li in range(len(cnf[ci])):
            if "def_cnf_" in a3.format_term(cnf[ci][li].atom):
                saw_def_pred = True
    assert_true(saw_def_pred)

    # 4. Transitive `.ax` includes + ground axioms inside `.ax` stay in `axioms` (not `goal_clauses`):
    with open("/tmp/mt_trans_b.ax", "w") as fb:
        fb.write("cnf(b_ground, axiom, 0 <= 1).\ncnf(b_univ, axiom, X <= X).\n")
    with open("/tmp/mt_trans_a.ax", "w") as fa:
        fa.write("include('mt_trans_b.ax').\ncnf(a_univ, axiom, 0 <= X | X <= 0).\n")
    with open("/tmp/mt_trans_prob.tptp", "w") as fp:
        fp.write("include('mt_trans_a.ax').\nfof(p, conjecture, ! [X] : (0 <= X^2)).\n")
    var a4 = TermArena()
    var prob = parse_tptp_file(a4, "/tmp/mt_trans_prob.tptp", tptp_root="/tmp")
    assert_equal(len(prob.goal_clauses), 1)
    assert_equal(len(prob.axioms), 3)
    var saw_b_ground = False
    for ai in range(len(prob.axioms)):
        if prob.axioms[ai].name == "b_ground":
            saw_b_ground = True
    assert_true(saw_b_ground)
    print("  [PASS] Round-2 #1 & #10: Polarity Skolem functions, Tseitin CNF, transitive .ax includes")


def test_round2_arith_ground_policy_and_type_preds() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var vX = a.mk_var_named("X")
    var vY = a.mk_var_named("Y")

    # 1. `$real`, `$rat`, `$int` predicates (`Poly.sml:542-544`)
    var real_s = a.intern_sym("$real")
    var rat_s = a.intern_sym("$rat")
    var int_s = a.intern_sym("$int")
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(real_s, x))).get[0]().value.copy()[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(True, a.mk_unary(real_s, x))).get[0]().value.copy()[0], LIT_FALSE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(rat_s, a.mk_frac(3, 2)))).get[0]().value.copy()[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(int_s, a.mk_int(4)))).get[0]().value.copy()[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(int_s, a.mk_frac(3, 2)))).get[0]().value.copy()[0], LIT_FALSE)
    assert_equal(simplify_literal_arith(a, Literal(True, a.mk_unary(int_s, a.mk_frac(3, 2)))).get[0]().value.copy()[0], LIT_TRUE)

    # 2. `_simp_rel_zero` handles `t * r <= 0` and `t * r = 0` (`Poly.sml:463,487,512`)
    var prod_neg = a.mk_binary(SYM_MUL, a.mk_unary(SYM_SIN, x), a.mk_int(-2))
    var s_neg = simplify_literal_arith(a, Literal(False, a.mk_binary(SYM_LE, prod_neg, a.mk_int(0)))).get[0]().value.copy()
    assert_equal(s_neg[0], LIT_KEEP)
    assert_equal(a.arg(s_neg[1].atom, 0), a.mk_int(0))
    assert_equal(a.arg(s_neg[1].atom, 1), a.mk_unary(SYM_SIN, x))

    # 3. Ground-only policy on non-ground comparisons (`Poly.sml:555-557`):
    #    simplifies each side independently without rearranging `X + 2 <= Y` to `X - Y + 2 <= 0`.
    var ng_lhs = a.mk_binary(SYM_ADD, vX, a.mk_binary(SYM_ADD, a.mk_int(1), a.mk_int(1)))
    var ng_rhs = a.mk_binary(SYM_ADD, vY, a.mk_int(0))
    var ng_lit = Literal(False, a.mk_binary(SYM_LE, ng_lhs, ng_rhs))
    var ng_res = simplify_literal_arith(a, ng_lit, ground_only=True).get[0]().value.copy()
    assert_equal(ng_res[0], LIT_KEEP)
    assert_equal(a.arg(ng_res[1].atom, 1), vY)

    # 4. `equals_split_clause(..., skip_piecewise=False)` splits `abs(x) = 1`
    var abs_eq = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_ABS, x), a.mk_int(1)))
    assert_equal(len(equals_split_clause(a, [abs_eq], skip_piecewise=True).get[0]().value.copy()), 0)
    assert_equal(len(equals_split_clause(a, [abs_eq], skip_piecewise=False).get[0]().value.copy()), 2)

    # 5. `Literal.is_algebraic(a, ground_only=False)` & `select_maximal_literals(..., ground_only=False)`
    var ng_alg = Literal(False, a.mk_binary(SYM_LE, vX, a.mk_int(0)))
    assert_false(ng_alg.is_algebraic(a, ground_only=True))
    assert_true(ng_alg.is_algebraic(a, ground_only=False))
    var ng_sf = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), a.mk_int(0)))
    var sel_ng = select_maximal_literals(a, [ng_alg, ng_sf], ground_only=False).get[0]().value.copy()
    assert_equal(len(sel_ng), 1)
    assert_equal(sel_ng[0], 1)
    print("  [PASS] Round-2 #2, #3, #8, #11: Type preds, non-ground arith policy, skip_piecewise, ground_only")


def test_round3_power_flags_split_goal_miniscoping_and_parsers() raises:
    # 1. Item #1 (`Poly.sml:139-145, 185`): power term flags (`x^2` pure poly, `x^(-2)` has_div,
    #    `x^(1/2)` and `2^x` have has_special).
    var a1 = TermArena()
    var x = a1.fresh_skolem("x")
    var x_sq = a1.mk_binary(SYM_POW, x, a1.mk_int(2))
    var x_neg2 = a1.mk_binary(SYM_POW, x, a1.mk_int(-2))
    var x_half = a1.mk_binary(SYM_POW, x, a1.mk_frac(1, 2))
    var two_pow_x = a1.mk_binary(SYM_POW, a1.mk_int(2), x)
    assert_true(a1.is_pure_poly_term(x_sq))
    assert_false(a1.has_div(x_sq))
    assert_false(a1.has_special(x_sq))
    assert_true(a1.has_div(x_neg2))
    assert_false(a1.has_special(x_neg2))
    assert_false(a1.is_pure_poly_term(x_neg2))
    assert_true(a1.has_special(x_half))
    assert_false(a1.is_pure_poly_term(x_half))
    assert_true(a1.has_special(two_pow_x))
    assert_false(a1.is_pure_poly_term(two_pow_x))

    # 2. Item #5 (`Formula.sml:585-609`, `Tptp.sml:1601`): goal splitting splits conjunctive
    #    and `<=>` conjectures into independent subgoals!
    var a2 = TermArena()
    var dummy = Literal(False, 0)
    var vx = a2.fresh_var()
    var tvx = a2.mk_var(vx)
    var l_a = Literal(False, a2.mk_binary(SYM_LE, a2.mk_int(0), tvx))
    var l_b = Literal(False, a2.mk_binary(SYM_LE, tvx, a2.mk_int(1)))
    var nodes = List[FNode]()
    nodes.append(FNode(FM_LIT, -1, -1, l_a))
    nodes.append(FNode(FM_LIT, -1, -1, l_b))
    nodes.append(FNode(FM_AND, 0, 1, dummy))
    nodes.append(FNode(FM_FORALL, 2, -1, dummy, vx, "X"))
    var sgs = split_goal_formula(nodes, 3)
    assert_equal(len(sgs), 2)
    # `<=>` splits into `A => B` and `B => A`
    nodes.append(FNode(FM_IFF, 0, 1, dummy))
    var iff_nid = len(nodes) - 1
    var iff_sgs = split_goal_formula(nodes, iff_nid)
    assert_equal(len(iff_sgs), 2)

    # Also test `parse_tptp_file` populates `subgoal_clauses` for multi-subgoal conjecture!
    with open("/tmp/mt_split_goal.tptp", "w") as f:
        f.write("fof(sg_conj, conjecture, ! [X] : (0 <= X^2 & 0 <= X^2 + 1)).\n")
    var a2f = TermArena()
    var prob_sg = parse_tptp_file(a2f, "/tmp/mt_split_goal.tptp", tptp_root="/tmp")
    assert_equal(len(prob_sg.subgoal_clauses), 2)

    # 3. Item #7 (`Poly.sml:533-534, 557`): non-`<=`/non-`=` predicate arguments are simplified!
    var a3 = TermArena()
    var sx = a3.fresh_skolem("x")
    var psym = a3.intern_sym("custom_p")
    var arg_expr = a3.mk_binary(SYM_ADD, sx, a3.mk_int(0))
    var plit = Literal(False, a3.mk_unary(psym, arg_expr))
    var sres = simplify_literal_arith(a3, plit).get[0]().value.copy()
    assert_equal(sres[0], LIT_KEEP)
    assert_equal(a3.arg(sres[1].atom, 0), sx)

    # 4. Item #8a (`Normalize.sml`): miniscoping drops vacuous quantifiers & restricts Skolem args!
    #    Negated `! [X] : ? [Y] : (Y <= 1)` -> `? [X] : ! [Y] : ~(Y <= 1)` (wait: let's test
    #    conjecture `? [X] : (0 <= X | ! [Y] : (Y <= 1))` negated:
    #    `! [X] : (~(0 <= X) & ? [Y] : ~(Y <= 1))` -> `Y` does NOT depend on `X`, so Skolem for `Y`
    #    MUST be 0-ary constant, NOT unary `sko_Y(X)`!)
    var a4 = TermArena()
    var p_mini = parse_tptp_conjecture(
        a4,
        "fof(mini_sk, conjecture, ? [X] : ((0 <= X) | (! [Y] : (Y <= 1)))).",
    )
    # Clause 1 is `~(sko_Y <= 1)` where `sko_Y` is 0-ary (ground!), NOT `sko_Y(X)`!
    var found_ground_sko_y = False
    for ci in range(len(p_mini[1])):
        for li in range(len(p_mini[1][ci])):
            var at = p_mini[1][ci][li].atom
            if a4.is_ground(at) and a4.has_skolem_const(at):
                found_ground_sko_y = True
    assert_true(found_ground_sko_y)

    # 5. Item #8b (`Tptp.sml`): rare FOF connectives `<~>`, `~&`, `~|`, and reverse implication `<=`
    var a5 = TermArena()
    var p_xor = parse_tptp_conjecture(a5, "fof(c_xor, conjecture, ! [X] : ((0 <= X) <~> (X < 0))).")
    assert_true(len(p_xor[1]) >= 2)
    var p_nand = parse_tptp_conjecture(a5, "fof(c_nand, conjecture, ! [X] : ((X < 0) ~& (1 <= X))).")
    assert_true(len(p_nand[1]) >= 1)
    var p_nor = parse_tptp_conjecture(a5, "fof(c_nor, conjecture, ! [X] : ((X < 0) ~| (X < -1))).")
    assert_true(len(p_nor[1]) >= 1)
    # Reverse implication `<=` between formulas: `(0 <= X) <= (1 <= X)` == `(1 <= X) => (0 <= X)`!
    var p_rimp = parse_tptp_conjecture(a5, "fof(c_rimp, conjecture, ! [X] : ((0 <= X) <= (1 <= X))).")
    assert_equal(len(p_rimp[1]), 2)  # negated: `(1 <= sko) & ~(0 <= sko)`

    # 6. Item #8c (`SMTLIB.sml`): `let` (term & formula), `distinct`, `ite`, `xor`, boolean `=`
    var a6 = TermArena()
    var smt_rich = """
    (set-logic QF_NRA)
    (declare-const x Real)
    (declare-const y Real)
    (assert (let ((z (+ x 1)) (b (<= x 0)))
              (and (ite b (<= z 1) (> z 1))
                   (distinct x y (+ x 2))
                   (xor (<= x 0) (> x 0))
                   (= (<= x 0) b))))
    (check-sat)
    """
    var smt_p = parse_smt2_conjecture(a6, smt_rich, "smt_rich")
    assert_true(len(smt_p.goal_clauses) >= 5)
    # Term-level `let`: `(assert (<= (let ((u (+ x 1))) (* u u)) 0))`
    var smt_tlet = """
    (declare-const x Real)
    (assert (<= (let ((u (+ x 1))) (* u u)) 0))
    """
    var smt_tp = parse_smt2_conjecture(a6, smt_tlet, "smt_tlet")
    assert_equal(len(smt_tp.goal_clauses), 1)
    print("  [PASS] Round-3 #1, #5, #7-arith, #8: Power flags, splitGoal, pred arg simp, miniscoping, TPTP & SMT2 connectives/let")


def test_round4_rule_simplify_arith_and_include_warnings() raises:
    # 1. Item #1 (`Rule.sml:498-569`): `simplify_clause_eq_rules` & `expand_abbrevs_one_step`
    var a1 = TermArena()
    var x = a1.fresh_skolem("x")
    var y = a1.fresh_skolem("y")
    var vX = a1.mk_var_named("X")
    var p_sym = a1.intern_sym("p_pred")
    # Reflexive tautology `x = x` -> tautology
    var eq_xx = Literal(False, a1.mk_binary(SYM_EQ, x, x))
    assert_true(simplify_clause_eq_rules(a1, [eq_xx])[1])
    # Irreflexive `~(x = x) | p(x)` -> `[p(x)]`
    var neq_xx = Literal(True, a1.mk_binary(SYM_EQ, x, x))
    var px = Literal(False, a1.mk_unary(p_sym, x))
    var r_irrefl = simplify_clause_eq_rules(a1, [neq_xx, px])
    assert_false(r_irrefl[1])
    assert_equal(len(r_irrefl[0]), 1)
    assert_true(r_irrefl[0][0] == px)
    # Symmetric duplicate `x = y | y = x` -> 1 literal
    var eq_xy = Literal(False, a1.mk_binary(SYM_EQ, x, y))
    var eq_yx = Literal(False, a1.mk_binary(SYM_EQ, y, x))
    var r_sym_dup = simplify_clause_eq_rules(a1, [eq_xy, eq_yx])
    assert_false(r_sym_dup[1])
    assert_equal(len(r_sym_dup[0]), 1)
    # Symmetric tautology `x = y | ~(y = x)` -> tautology
    var neq_yx = Literal(True, a1.mk_binary(SYM_EQ, y, x))
    assert_true(simplify_clause_eq_rules(a1, [eq_xy, neq_yx])[1])
    # `expand_abbrevs_one_step`: `~(X = sin(x)) | p(X)` -> `[p(sin(x))]`
    var sin_x = a1.mk_unary(SYM_SIN, x)
    var neq_ab = Literal(True, a1.mk_binary(SYM_EQ, vX, sin_x))
    var pX = Literal(False, a1.mk_unary(p_sym, vX))
    var exp_res = expand_abbrevs_one_step(a1, [neq_ab, pX])
    assert_true(Bool(exp_res))
    assert_equal(len(exp_res.value()), 1)
    assert_equal(exp_res.value()[0].atom, a1.mk_unary(p_sym, sin_x))
    # Occurs check rejects `~(X = sin(X)) | p(X)`
    var neq_occ = Literal(True, a1.mk_binary(SYM_EQ, vX, a1.mk_unary(SYM_SIN, vX)))
    assert_false(Bool(expand_abbrevs_one_step(a1, [neq_occ, pX])))

    # 2. Item #4a (`Active.sml:20-27`): `_is_elem_prod` excludes `abs(x) * y`
    var abs_prod = a1.mk_binary(SYM_MUL, a1.mk_unary(SYM_ABS, x), y)
    var exp_prod = a1.mk_binary(SYM_MUL, a1.mk_unary(SYM_EXP, x), y)
    assert_false(_is_elem_prod(a1, abs_prod))
    assert_true(_is_elem_prod(a1, exp_prod))

    # 3. Item #4b (`Active.sml:238`): `square_split_clause` selects KBO-maximal splittable literal
    # `sin(x)^2 * y <= 0` vs `exp(x)^2 * y <= 0` (`exp` weight 2500 < `sin` weight 3500, so `sin` is KBO-greater!)
    var l_exp_sq = Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, a1.mk_binary(SYM_POW, a1.mk_unary(SYM_EXP, x), a1.mk_int(2)), y), a1.mk_int(0)))
    var l_sin_sq = Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, a1.mk_binary(SYM_POW, sin_x, a1.mk_int(2)), y), a1.mk_int(0)))
    # Put smaller `exp` literal FIRST and larger `sin` literal SECOND (`only_maximal=False`)
    var sq_out = square_split_clause(a1, [l_exp_sq, l_sin_sq], only_maximal=False).get[0]().value.copy()
    assert_equal(len(sq_out), 1)
    # The split must have targeted `sin(x)^2 * y <= 0`, leaving `l_exp_sq` untouched and emitting `sin(x) = 0`!
    var saw_sin_zero = False
    for li in range(len(sq_out[0])):
        if sq_out[0][li].atom == a1.mk_binary(SYM_EQ, sin_x, a1.mk_int(0)):
            saw_sin_zero = True
    assert_true(saw_sin_zero)

    # 4. Item #4c (`Poly.sml:367`): non-ground `(-X) <= (-Y)` flips to `Y <= X` under `ground_only=True`
    var vY = a1.mk_var_named("Y")
    var neg_x = a1.mk_unary(SYM_NEG, vX)
    var neg_y = a1.mk_unary(SYM_NEG, vY)
    var neg_le = Literal(False, a1.mk_binary(SYM_LE, neg_x, neg_y))
    var s_neg_le = simplify_literal_arith(a1, neg_le, ground_only=True).get[0]().value.copy()
    assert_equal(s_neg_le[0], LIT_KEEP)
    assert_equal(a1.arg(s_neg_le[1].atom, 0), vY)
    assert_equal(a1.arg(s_neg_le[1].atom, 1), vX)

    # 5. Item #5 (`metis.sml:939-993`): missing `general.ax`, transitive deps (`log -> ln`),
    #    order-sensitive `includeToFn` (`arccos` does not cover `cos`), and `warn_on_functions` (`atan`)!
    var a5 = TermArena()
    var p_log = parse_tptp_conjecture(a5, "fof(c_log, conjecture, ! [X] : (0 < X => log(X) <= X)).")
    var w_log = _check_missing_includes(a5, p_log[1], ["Axioms/log.ax"])
    var saw_gen = False
    var saw_ln_dep = False
    for wi in range(len(w_log)):
        if "general.ax" in w_log[wi]:
            saw_gen = True
        if "'ln'" in w_log[wi] and "'log'" in w_log[wi]:
            saw_ln_dep = True
    assert_true(saw_gen)
    assert_true(saw_ln_dep)

    var a6 = TermArena()
    var p_atan = parse_tptp_conjecture(a6, "fof(c_atan, conjecture, ! [X] : (atan(X) <= 2)).")
    var w_atan = _check_missing_includes(a6, p_atan[1], ["Axioms/general.ax"])
    var saw_unrec = False
    for wi in range(len(w_atan)):
        if "Unrecognized Special Functions" in w_atan[wi] and "atan" in w_atan[wi]:
            saw_unrec = True
    assert_true(saw_unrec)
    print("  [PASS] Round-4 #1, #4, #5: Rule.simplify eq/abbrevs, arith splits/neg-flip, include & unknown-fn warnings")


def test_round5_linear_order_taut_and_smt2_includes() raises:
    # 1. Item #1 (`Thm.sml:139-165`): `isLinearTaut` (`x <= y | y <= x`, `x <= x`) & `isOrderTaut`
    #    symmetric `neg` branch + quotient `/` + unary `-`!
    var a1 = TermArena()
    var x = a1.fresh_skolem("x")
    var y = a1.fresh_skolem("y")
    # `x <= y | y <= x` works even BEFORE `0` is interned in `a1`!
    assert_true(is_arith_tautology(a1, [
        Literal(False, a1.mk_binary(SYM_LE, x, y)),
        Literal(False, a1.mk_binary(SYM_LE, y, x)),
    ]))
    assert_true(is_arith_tautology(a1, [Literal(False, a1.mk_binary(SYM_LE, x, x))]))

    var z = a1.mk_int(0)
    var x_le_0 = Literal(False, a1.mk_binary(SYM_LE, x, z))       # assume x > 0
    var zero_le_y = Literal(False, a1.mk_binary(SYM_LE, z, y))    # assume y < 0
    var xy = a1.mk_binary(SYM_MUL, x, y)
    var x_div_y = a1.mk_binary(SYM_DIV, x, y)
    # `x <= 0 | 0 <= y | x*y <= 0` -> neg branch of `isOrderTaut`!
    assert_true(is_arith_tautology(a1, [x_le_0, zero_le_y, Literal(False, a1.mk_binary(SYM_LE, xy, z))]))
    # `x <= 0 | 0 <= y | ~(0 <= x/y)` -> quotient neg branch!
    assert_true(is_arith_tautology(a1, [x_le_0, zero_le_y, Literal(True, a1.mk_binary(SYM_LE, z, x_div_y))]))
    # `x <= 0 | (-x) <= 0` -> unary neg!
    assert_true(is_arith_tautology(a1, [x_le_0, Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_NEG, x), z))]))
    # Non-tautology negative check: `x <= 0 | 0 <= y | 0 <= x*y` is NOT a tautology!
    assert_false(is_arith_tautology(a1, [x_le_0, zero_le_y, Literal(False, a1.mk_binary(SYM_LE, z, xy))]))

    # 2. Item #4 (`SMTLIB.sml:138-142`): `|quoted symbols|` + `(set-option includes (...))`
    with open("/tmp/mt_r5_inc.ax", "w") as fax:
        fax.write("cnf(r5_ax, axiom, 0 <= X | X <= 0).\n")
    with open("/tmp/mt_r5_prob.smt2", "w") as fs:
        fs.write(
            '(set-option includes ("mt_r5_inc.ax"))\n'
            '(declare-fun |my var| () Real)\n'
            '(assert (<= |my var| 0))\n'
            '(check-sat)\n'
        )
    var a2 = TermArena()
    var smt_p = parse_smt2_file(a2, "/tmp/mt_r5_prob.smt2", tptp_root="/tmp")
    assert_equal(len(smt_p.goal_clauses), 1)
    assert_true(smt_p.has_explicit_axioms)
    assert_equal(len(smt_p.axioms), 1)
    assert_equal(smt_p.axioms[0].name, "r5_ax")
    print("  [PASS] Round-5 #1 & #4: isLinearTaut, isOrderTaut neg/div, SMT-LIB2 quoted symbols & includes")


def test_round8_track_local_soundness() raises:
    # 1. `formula.mojo`: `split_goal_formula` on negated `<=>` produces TWO DISTINCT subgoals
    #    (`A => ~B` and `~A => B`), NOT two copies of `~(A & B)`!
    var a1 = TermArena()
    var sx1 = a1.fresh_skolem("x")
    var sy1 = a1.fresh_skolem("y")
    var l_a1 = Literal(False, a1.mk_binary(SYM_LE, sx1, a1.mk_int(0)))
    var l_b1 = Literal(False, a1.mk_binary(SYM_LE, sy1, a1.mk_int(0)))
    var dummy = Literal(False, 0)
    var fn1 = List[FNode]()
    fn1.append(FNode(FM_LIT, -1, -1, l_a1))
    fn1.append(FNode(FM_LIT, -1, -1, l_b1))
    fn1.append(FNode(FM_IFF, 0, 1, dummy))
    fn1.append(FNode(FM_NOT, 2, -1, dummy))
    var neg_iff_sgs = split_goal_formula(fn1, 3)
    assert_equal(len(neg_iff_sgs), 2)
    var cnf_sg0 = skolemize_and_cnf(a1, fn1, neg_iff_sgs[0], True)
    var cnf_sg1 = skolemize_and_cnf(a1, fn1, neg_iff_sgs[1], True)
    # Negated `(A => ~B)` is `A & B`; negated `(~A => B)` is `~A & ~B`.
    assert_equal(len(cnf_sg0), 2)
    assert_equal(len(cnf_sg1), 2)
    assert_false(cnf_sg0[0][0].negated == cnf_sg1[0][0].negated and cnf_sg0[1][0].negated == cnf_sg1[1][0].negated)

    # 2. `formula.mojo`: `skolemize_and_cnf` skips pre-existing `def_cnf_0` symbol!
    var a2 = TermArena()
    var user_def0 = a2.intern_sym("def_cnf_0")
    var fn2 = List[FNode]()
    var disj2 = -1
    for i in range(6):
        var u1 = a2.fresh_skolem(String("u", i))
        var u2 = a2.fresh_skolem(String("v", i))
        fn2.append(FNode(FM_LIT, -1, -1, Literal(False, a2.mk_binary(SYM_LE, u1, a2.mk_int(0)))))
        var id1 = len(fn2) - 1
        fn2.append(FNode(FM_LIT, -1, -1, Literal(False, a2.mk_binary(SYM_LE, u2, a2.mk_int(0)))))
        var id2 = len(fn2) - 1
        fn2.append(FNode(FM_AND, id1, id2, dummy))
        var cid = len(fn2) - 1
        if disj2 < 0:
            disj2 = cid
        else:
            fn2.append(FNode(FM_OR, disj2, cid, dummy))
            disj2 = len(fn2) - 1
    var cnf2 = skolemize_and_cnf(a2, fn2, disj2, False, max_clauses=512, tseitin_threshold=8)
    for ci in range(len(cnf2)):
        for li in range(len(cnf2[ci])):
            var atom = cnf2[ci][li].atom
            if a2.is_app(atom):
                assert_false(a2.nodes[Int(atom)].sym == user_def0)

    # 3. `tptp.mojo`: mixed constant+var `lgen`, parenthesized `(lgen(...))`, and inline ground axioms!
    var a3 = TermArena()
    var p_mix = parse_tptp_conjecture(
        a3,
        "cnf(mix, axiom, lgen(0, 1, 2) | lgen(R, X, Y)).\n"
        "fof(g_hyp, axiom, 0 <= 1).\n"
        "fof(p_lgen, conjecture, ! [X] : ((lgen(0, 0, X)) => 0 <= X)).\n",
    )
    # Inline ground axiom `0 <= 1` MUST be preserved (not dropped), and `p_lgen` parses cleanly!
    assert_true(len(p_mix[1]) >= 3)
    with open("/tmp/mt_r8_mix_lgen.tptp", "w") as fm:
        fm.write("cnf(mix, axiom, lgen(0, 1, 2) | lgen(R, X, Y)).\nfof(c, conjecture, 0 <= 1).\n")
    var a3f = TermArena()
    var prob_mix = parse_tptp_file(a3f, "/tmp/mt_r8_mix_lgen.tptp", tptp_root="/tmp")
    assert_equal(len(prob_mix.axioms), 2)
    # In BOTH R=0 and R=1 expansions, constant `lgen(0, 1, 2)` MUST remain `1 <= 2` (NOT `~(2 <= 1)`)!
    var one_le_two = Literal(False, a3f.mk_binary(SYM_LE, a3f.mk_int(1), a3f.mk_int(2)))
    for ai in range(len(prob_mix.axioms)):
        var has_1le2 = False
        for li in range(len(prob_mix.axioms[ai].lits)):
            if prob_mix.axioms[ai].lits[li] == one_le_two:
                has_1le2 = True
        assert_true(has_1le2)

    # 4. `kbo.mojo`: cumulative variable-count check across lexicographic descent!
    #    `f(c_hi, V)` vs `f(c_lo, W)` with `c_hi > c_lo` (same weight): MUST be KBO_INCOMPARABLE!
    var a4 = TermArena()
    var fsym = a4.intern_sym("f_pair")
    var c_lo = a4.fresh_skolem("aaa")
    var c_hi = a4.fresh_skolem("zzz")
    var vV = a4.mk_var_named("V")
    var vW = a4.mk_var_named("W")
    var t_hi = a4.mk_binary(fsym, c_hi, vV)
    var t_lo = a4.mk_binary(fsym, c_lo, vW)
    assert_equal(kbo_compare(a4, t_hi, t_lo).get[0]().value.copy(), KBO_INCOMPARABLE)
    assert_equal(kbo_compare(a4, t_lo, t_hi).get[0]().value.copy(), KBO_INCOMPARABLE)

    # 5. `poly.mojo`: zero denominator via `_reduce_root_powers` and `0^0` / `(x - x)^0`!
    var a5 = TermArena()
    var sx5 = a5.fresh_skolem("x")
    var sqrt2 = a5.mk_unary(SYM_SQRT, a5.mk_int(2))
    var sqrt2_sq = a5.mk_binary(SYM_POW, sqrt2, a5.mk_int(2))
    var zero_den = a5.mk_binary(SYM_SUB, sqrt2_sq, a5.mk_int(2))
    var bad_div = a5.mk_binary(SYM_DIV, a5.mk_int(1), zero_den)
    assert_false(Bool(lower_rfrac(a5, bad_div)))
    var zero_pow_zero = a5.mk_binary(SYM_POW, a5.mk_int(0), a5.mk_int(0))
    assert_false(Bool(lower_rfrac(a5, zero_pow_zero)))
    var x_minus_x_pow0 = a5.mk_binary(SYM_POW, a5.mk_binary(SYM_SUB, sx5, sx5), a5.mk_int(0))
    assert_false(Bool(lower_rfrac(a5, x_minus_x_pow0)))

    # 6. `arith.mojo`: `arcsin(2)` guards, positive `0 <= sqrt(-1)`, `already_single_quo` cancelled
    #    factor, and secondary guard worklist (`1 / ln(-1) = 0`)!
    var a6 = TermArena()
    var sx6 = a6.fresh_skolem("x")
    var sy6 = a6.fresh_skolem("y")
    var sz6 = a6.fresh_skolem("z")
    # `arcsin(2) <= 0` must emit `[-1, 1]` guards -> tautology (None), NOT false!
    var asin2_le0 = Literal(False, a6.mk_binary(SYM_LE, a6.mk_unary(SYM_ARCSIN, a6.mk_int(2)), a6.mk_int(0)))
    assert_false(Bool(simplify_clause_arith(a6, [asin2_le0]).get[0]().value.copy()))
    # Positive `0 <= sqrt(-1)` MUST NOT simplify to `LIT_TRUE`!
    var sqrt_neg1_pos = Literal(False, a6.mk_binary(SYM_LE, a6.mk_int(0), a6.mk_unary(SYM_SQRT, a6.mk_int(-1))))
    assert_false(simplify_literal_arith(a6, sqrt_neg1_pos).get[0]().value.copy()[0] == LIT_TRUE)
    # Single-quotient `(x * y) / (x * z) <= 0` cancels `x` -> MUST still emit `x = 0` guard!
    var xy_div_xz = a6.mk_binary(SYM_DIV, a6.mk_binary(SYM_MUL, sx6, sy6), a6.mk_binary(SYM_MUL, sx6, sz6))
    var q_simp = simplify_clause_arith(a6, [Literal(False, a6.mk_binary(SYM_LE, xy_div_xz, a6.mk_int(0)))]).get[0]().value.copy()
    assert_true(Bool(q_simp))
    assert_true(len(q_simp.value()) >= 2)
    # Secondary guard worklist: `1 / ln(-1) = 0` -> guard `ln(-1) = 0` -> secondary guard `-1 <= 0` (TRUE) -> None!
    var inv_ln_neg1 = a6.mk_binary(SYM_DIV, a6.mk_int(1), a6.mk_unary(SYM_LN, a6.mk_int(-1)))
    var inv_ln_eq0 = Literal(False, a6.mk_binary(SYM_EQ, inv_ln_neg1, a6.mk_int(0)))
    assert_false(Bool(simplify_clause_arith(a6, [inv_ln_eq0]).get[0]().value.copy()))

    # 7. `axioms.mojo`: `arccos` domain guard, negative-domain `cbrt`, and `nthrt`!
    var ctx7 = Context()
    var x7 = Real("x", ctx7)
    # Out-of-domain `arccos(2) <= pi/2 - arcsin(2)` MUST NOT prove!
    assert_false(prove(arccos(ctx7.val(2)) <= pi(ctx7) / 2 - arcsin(ctx7.val(2))).get[0]().value.copy().is_proved())
    # Negative-domain `cbrt` bounds work!
    assert_true(prove(cbrt(x7) >= x7 / 3 - ctx7.rat(2, 3), assume=[x7 <= 0]).get[0]().value.copy().is_proved())
    # `nthrt(2, x) >= 0` for `x >= 0` proves!
    assert_true(prove(nthrt(2, x7) >= 0, assume=[x7 >= 0]).get[0]().value.copy().is_proved())

    # 8. `api.mojo`: `ExistsReal` inside `assume=[...]` raises; `LowerBoundAxiom` avoids `__MT_BOUND_Y` capture!
    var ctx8 = Context()
    var ex_y = ExistsReal("y", ctx8)
    var x8 = Real("x", ctx8)
    var ex_raised = False
    try:
        _ = build_goal_clauses(x8 >= 0, assume=[ex_y >= 0])
    except:
        ex_raised = True
    assert_true(ex_raised)
    var u_cap = AxiomVar("__MT_BOUND_Y", ctx8)
    var f_cap = Function("f_cap", ctx8)
    var lb_cap = LowerBoundAxiom("f_cap_lb", f_cap(u_cap), u_cap + 1)
    assert_equal(len(lb_cap), 2)
    # The fresh bound variable MUST differ from `u_cap` (`f_cap(u_cap)` argument != fresh `y` in `y <= u_cap + 1`)!
    var saw_two_distinct_vars = False
    var cap_lits = lb_cap[0].lits.copy()
    for li in range(len(cap_lits)):
        var s = ctx8.arena().format_term(cap_lits[li].atom)
        if "AX___MT_BOUND_Y" in s and "V" in s:
            saw_two_distinct_vars = True
    assert_true(saw_two_distinct_vars)

    # 9. `domain_check.mojo` & `engine.mojo`: cross-context checks, `SYM_EQ`, user funcs, OOD constants, Solver axioms!
    var ctx9a = Context()
    var ctx9b = Context()
    var x9a = Real("x", ctx9a)
    var x9b = Real("x", ctx9b)
    var eng = MetiTarskiEngine()
    var cross_var_raised = False
    try:
        _ = eng.prove_checked(x9a**2 >= 0, real_vars=[x9b]).get[0]().value.copy()
    except:
        cross_var_raised = True
    assert_true(cross_var_raised)
    var s9b = Solver(ctx9b)
    var cross_solver_raised = False
    try:
        _ = eng.prove_checked(s9b, x9a**2 >= 0, real_vars=[x9a]).get[0]().value.copy()
    except:
        cross_solver_raised = True
    assert_true(cross_solver_raised)
    # `SYM_EQ` without `real(x)` (`x^2 + 1 != 0`) MUST be refused!
    var a9_eq = TermArena()
    var x9_eq = a9_eq.fresh_skolem("x")
    var eq_cl: List[List[Literal]] = [[Literal(False, a9_eq.mk_binary(SYM_EQ, a9_eq.mk_binary(SYM_ADD, a9_eq.mk_binary(SYM_POW, x9_eq, a9_eq.mk_int(2)), a9_eq.mk_int(1)), a9_eq.mk_int(0)))]]
    assert_equal(domain_check_status(classify_scalar_domain(a9_eq, eq_cl, DomainContext())), DOMAIN_MISSING_REAL_GUARD)
    # Uncertified user function `f(x) <= 1` MUST be refused even when `x` is certified real!
    var f9 = Function("my_u_fn", ctx9a)
    var dc9 = DomainContext()
    dc9.declare_real(x9a)
    var f9_cl = build_goal_clauses(f9(x9a) <= 1)
    assert_equal(domain_check_status(classify_scalar_domain(ctx9a.arena(), f9_cl, dc9)), DOMAIN_MISSING_REAL_GUARD)
    # Constant out-of-domain `sqrt(-1) >= 0` MUST be refused!
    var ood_cl = build_goal_clauses(sqrt(ctx9a.val(-1)) >= 0)
    assert_equal(domain_check_status(classify_scalar_domain(ctx9a.arena(), ood_cl, dc9)), DOMAIN_OUT_OF_DOMAIN)
    # `engine.prove_checked(solver, ...)` forwards `solver.axioms()` and tags them `DEP_IMPORTED_STATEMENT`!
    var ctx9c = Context()
    var x9c = Real("x", ctx9c)
    var u9c = AxiomVar("u", ctx9c)
    var g9c = Function("g_custom", ctx9c)
    var s9c = Solver(ctx9c)
    s9c.add_lower_bound("sqrt_spoof_name", g9c(u9c), u9c**2 + 1)
    var dc9c = DomainContext()
    dc9c.declare_real(x9c)
    dc9c.declare_real_sym(ctx9c.arena().intern_sym("g_custom"))
    var out_ax = eng.prove_checked(g9c(x9c) >= 1, dc9c, extra_axioms=s9c.axioms()).get[0]().value.copy()
    assert_true(engine_outcome_is_checked(out_ax))
    var rec_ax = engine_outcome_recipe(out_ax).value().copy()
    assert_true(rec_ax.has_dependency_class(DEP_IMPORTED_STATEMENT))
    # Verify the custom axiom named `"sqrt_spoof_name"` was NOT misclassified as native `DEP_THEOREM`!
    for oi in range(len(rec_ax.ops)):
        if rec_ax.ops[oi].note == "sqrt_spoof_name_le" or rec_ax.ops[oi].note == "sqrt_spoof_name_lt":
            assert_equal(rec_ax.ops[oi].dep_class, DEP_IMPORTED_STATEMENT)

    # 10. `reconstruct.mojo`: `split_left` forgery, `right_collapse` forgery, `_lits_key` tautology
    #     forgery, `rcf_contradiction` non-algebraic forgery, `rcf_univ_contradiction` predicate forgery,
    #     and cyclic proof DAG!
    var ar = TermArena()
    var xr = ar.fresh_skolem("x")
    var l_pos = Literal(False, ar.mk_binary(SYM_LE, ar.mk_int(1), ar.mk_int(0)))  # false literal (1 <= 0)
    var l_sat = Literal(False, ar.mk_binary(SYM_LE, ar.mk_int(0), xr))            # satisfiable (0 <= x)
    var disj_goal: List[List[Literal]] = [[l_pos, l_sat]]
    # (a) Forged `split_left` picking false branch `1 <= 0` -> `[]` without closing `0 <= x`!
    var pf_sl = MTProof()
    var s_g = pf_sl.record(INF_ASSUME, [l_pos, l_sat], List[ProofId](), "goal_0")
    var s_left = pf_sl.record(INF_CASE_SPLIT, List[Literal](), [s_g], "split_left")
    assert_false(reconstruct_recipe(ar, disj_goal, pf_sl, s_left).verified)
    # (b) Forged `right_collapse(s_left, s_left)`!
    var s_rc = pf_sl.record(INF_CASE_SPLIT, List[Literal](), [s_left, s_left], "right_collapse")
    assert_false(reconstruct_recipe(ar, disj_goal, pf_sl, s_rc).verified)
    # (c) Forged tautology `[l_sat, ~l_sat, l_pos]` claiming to match `INF_ASSUME`!
    var pf_taut = MTProof()
    var s_taut = pf_taut.record(INF_ASSUME, [l_sat, l_sat.negate(), l_pos], List[ProofId](), "taut")
    var s_taut_root = pf_taut.record(INF_DECISION, List[Literal](), [s_taut], "rcf_contradiction")
    assert_false(reconstruct_recipe(ar, [[l_sat]], pf_taut, s_taut_root).verified)
    # (d) Forged `rcf_contradiction` on non-algebraic `sin(x) <= 0`!
    var sin_lit = Literal(False, ar.mk_binary(SYM_LE, ar.mk_unary(SYM_SIN, xr), ar.mk_int(0)))
    var pf_na = MTProof()
    var s_na = pf_na.record(INF_ASSUME, [sin_lit], List[ProofId](), "goal_0")
    var s_na_root = pf_na.record(INF_DECISION, List[Literal](), [s_na], "rcf_contradiction")
    assert_false(reconstruct_recipe(ar, [[sin_lit]], pf_na, s_na_root).verified)
    # (e) Forged `rcf_univ_contradiction` on non-algebraic user predicate `p(X)`!
    var vX_r = ar.mk_var_named("X")
    var p_u = ar.intern_sym("pred_u")
    var pred_lit = Literal(False, ar.mk_unary(p_u, vX_r))
    var pf_pu = MTProof()
    var s_pu = pf_pu.record(INF_ASSUME, [pred_lit], List[ProofId](), "goal_0")
    var s_pu_root = pf_pu.record(INF_DECISION, List[Literal](), [s_pu], "rcf_univ_contradiction")
    assert_false(reconstruct_recipe(ar, [[pred_lit]], pf_pu, s_pu_root).verified)
    # (f) Cyclic proof DAG MUST be rejected immediately!
    var pf_cyc = MTProof()
    var cyc0 = pf_cyc.record(INF_CASE_SPLIT, List[Literal](), List[ProofId](), "right_collapse")
    pf_cyc.steps[Int(cyc0)].parents = [cyc0, cyc0]
    assert_false(reconstruct_recipe(ar, disj_goal, pf_cyc, cyc0).verified)

    print("  [PASS] Round-8 Track Local: formula, tptp, kbo, poly, arith, axioms, api, domain_check, engine, reconstruct")


def test_round9_track_local_soundness() raises:
    # 1. `reconstruct.mojo` S1: 5-step non-ground `INF_CASE_SPLIT` verifier bypass MUST be rejected!
    var a1 = TermArena()
    var x1 = a1.fresh_skolem("x")
    var sat_goal: List[List[Literal]] = [[Literal(False, a1.mk_binary(SYM_LE, a1.mk_int(0), x1))]]
    var ax_x = a1.mk_var_named("AX_X")
    var ax_y = a1.mk_var_named("AX_Y")
    var ax_z = a1.mk_var_named("AX_Z")
    var raw_ax: List[Literal] = [
        Literal(True, a1.mk_binary(SYM_LE, ax_x, a1.mk_binary(SYM_DIV, ax_y, ax_z))),
        Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, ax_x, ax_z), ax_y)),
        Literal(False, a1.mk_binary(SYM_LE, ax_z, a1.mk_int(0))),
    ]
    var cleaned_ax = simplify_clause_eq_rules(a1, raw_ax.copy())[0].copy()
    var z_le_0 = Literal(False, a1.mk_binary(SYM_LE, ax_z, a1.mk_int(0)))
    var pf_ng = MTProof()
    var s0 = pf_ng.record(INF_AXIOM, cleaned_ax, List[ProofId](), "leq_left_mul_divide_pos")
    var s1 = pf_ng.record(INF_CASE_SPLIT, [z_le_0], [s0], "split_left")
    var s2 = pf_ng.record(INF_DECISION, List[Literal](), [s1], "rcf_univ_contradiction")
    var s3 = pf_ng.record(INF_CASE_SPLIT, [z_le_0.negate()], [s0, s2], "split_learn")
    var s4 = pf_ng.record(INF_DECISION, List[Literal](), [s3], "rcf_univ_contradiction")
    assert_false(reconstruct_recipe(a1, sat_goal, pf_ng, s4).verified)

    # 2. `reconstruct.mojo` S4: mismatched `st.id != index` MUST be rejected!
    var pf_id = MTProof()
    var si0 = pf_id.record(INF_ASSUME, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_int(1), a1.mk_int(0)))], List[ProofId](), "g")
    var si1 = pf_id.record(INF_DECISION, List[Literal](), [si0], "rcf_contradiction")
    pf_id.steps[Int(si0)].id = ProofId(99)
    assert_false(reconstruct_recipe(a1, [[Literal(False, a1.mk_binary(SYM_LE, a1.mk_int(1), a1.mk_int(0)))]], pf_id, si1).verified)

    # 3. `reconstruct.mojo` B1: alpha-equivalence accepts valid non-ground `unit_del` (`INF_RESOLVE`)
    #    even with `[unit_pid, target_pid]` order, and rejects non-bijective variable collapse!
    var a3 = TermArena()
    var p_sym = a3.intern_sym("P_ng")
    var q_sym = a3.intern_sym("Q_ng")
    var vX = a3.mk_var_named("X")
    var vY = a3.mk_var_named("Y")
    var l_p0 = Literal(False, a3.mk_unary(p_sym, a3.mk_int(0)))
    var l_qxy = Literal(False, a3.mk_binary(q_sym, vX, vY))
    var l_qxx = Literal(False, a3.mk_binary(q_sym, vX, vX))
    var l_false = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(1), a3.mk_int(0)))
    var g3: List[List[Literal]] = [[l_p0], [l_p0.negate(), l_qxy], [l_qxy.negate(), l_false]]
    var pf_ok = MTProof()
    var u0 = pf_ok.record(INF_ASSUME, [l_p0], List[ProofId](), "g0")
    var u1 = pf_ok.record(INF_ASSUME, [l_p0.negate(), l_qxy], List[ProofId](), "g1")
    var u2 = pf_ok.record(INF_RESOLVE, [l_qxy], [u0, u1], "unit_del")
    var u3 = pf_ok.record(INF_ASSUME, [l_qxy.negate(), l_false], List[ProofId](), "g2")
    var u4 = pf_ok.record(INF_RESOLVE, List[Literal](), [u2, u3], "res")
    assert_true(reconstruct_recipe(a3, g3, pf_ok, u4).verified)
    # Non-bijective collapse `[Q(X, X)]` from `[~P(0), Q(X, Y)]` + `[P(0)]` MUST be rejected!
    var pf_bad_col = MTProof()
    var b0 = pf_bad_col.record(INF_ASSUME, [l_p0], List[ProofId](), "g0")
    var b1 = pf_bad_col.record(INF_ASSUME, [l_p0.negate(), l_qxy], List[ProofId](), "g1")
    var b2 = pf_bad_col.record(INF_RESOLVE, [l_qxx], [b0, b1], "forged_collapse")
    var b3 = pf_bad_col.record(INF_ASSUME, [l_qxx.negate(), l_false], List[ProofId](), "g2")
    var b4 = pf_bad_col.record(INF_RESOLVE, List[Literal](), [b2, b3], "res")
    assert_false(reconstruct_recipe(a3, [[l_p0], [l_p0.negate(), l_qxy], [l_qxx.negate(), l_false]], pf_bad_col, b4).verified)

    # 4. `reconstruct.mojo` S4a: Z3 subset-cache hit STILL records `DEP_EXTERNAL` / `OP_RCF_EXTERNAL_CLAIM`!
    var a4 = TermArena()
    var sx4 = a4.fresh_skolem("x")
    var sy4 = a4.fresh_skolem("y")
    var diff4 = a4.mk_binary(SYM_SUB, sx4, sy4)
    var nl_unsat = Literal(False, a4.mk_binary(SYM_LE, a4.mk_binary(SYM_ADD, a4.mk_binary(SYM_POW, diff4, a4.mk_int(2)), a4.mk_int(1)), a4.mk_int(0)))
    var extra_l = Literal(False, a4.mk_binary(SYM_LE, a4.mk_int(0), sx4))
    var g4: List[List[Literal]] = [[nl_unsat], [extra_l]]
    var pf_sub = MTProof()
    var ps0 = pf_sub.record(INF_ASSUME, [nl_unsat], List[ProofId](), "g0")
    var ps1 = pf_sub.record(INF_ASSUME, [extra_l], List[ProofId](), "g1")
    var ps2 = pf_sub.record(INF_DECISION, List[Literal](), [ps0], "rcf_contradiction")
    var ps3 = pf_sub.record(INF_DECISION, List[Literal](), [ps0, ps1], "rcf_contradiction")
    var ps4 = pf_sub.record(INF_CASE_SPLIT, List[Literal](), [ps2, ps3], "right_collapse")
    var rec_sub = reconstruct_recipe(a4, g4, pf_sub, ps4)
    assert_true(rec_sub.verified)
    assert_true(rec_sub.has_dependency_class(DEP_EXTERNAL))
    var ext_rcf_ops = 0
    for oi in range(len(rec_sub.ops)):
        if rec_sub.ops[oi].op == OP_RCF_EXTERNAL_CLAIM:
            ext_rcf_ops += 1
    assert_equal(ext_rcf_ops, 2)

    # 5. `poly.mojo`: `Monomial.mul` overflow guard & `_horner_priority_gt` strict total order!
    var a5 = TermArena()
    var x5 = a5.fresh_skolem("x")
    var y5 = a5.fresh_skolem("y")
    var t_ov = x5
    for _ in range(5):
        t_ov = a5.mk_binary(SYM_POW, t_ov, a5.mk_int(4096))
    t_ov = a5.mk_binary(SYM_POW, t_ov, a5.mk_int(16))
    assert_false(Bool(lower_rfrac(a5, t_ov)))
    # Transitivity check on `x/y`, `arcsin(x + y)`, `nthrt(2, x + y)` (previously a 3-cycle!).
    var h_div = a5.mk_binary(SYM_DIV, x5, y5)
    var h_asin = a5.mk_unary(SYM_ARCSIN, a5.mk_binary(SYM_ADD, x5, y5))
    var h_nth = a5.mk_binary(SYM_NTHRT, a5.mk_int(2), a5.mk_binary(SYM_ADD, x5, y5))
    assert_true(_horner_priority_gt(a5, h_div, h_asin).get[0]().value.copy())
    assert_true(_horner_priority_gt(a5, h_div, h_nth).get[0]().value.copy())
    assert_false(_horner_priority_gt(a5, h_nth, h_div).get[0]().value.copy())

    # 6. `kbo.mojo`: well-founded `KIND_RAT` order & O(N) DAG memoization!
    var a6 = TermArena()
    var r0 = a6.mk_int(0)
    var rm1 = a6.mk_int(-1)
    var rm2 = a6.mk_int(-2)
    var r_half = a6.mk_frac(1, 2)
    var r_third = a6.mk_frac(1, 3)
    # Unique minimum `0` < `-1` < `-2`, and `1/2` < `1/3` (strictly ascending, no infinite descent!).
    assert_equal(kbo_compare(a6, r0, rm1).get[0]().value.copy(), KBO_LESS)
    assert_equal(kbo_compare(a6, rm1, rm2).get[0]().value.copy(), KBO_LESS)
    assert_equal(kbo_compare(a6, r_half, r_third).get[0]().value.copy(), KBO_LESS)
    # Depth-40 shared DAG `t_{k+1} = t_k + t_k` compares instantaneously!
    var dag_a = a6.fresh_skolem("da")
    var dag_b = a6.fresh_skolem("db")
    for _ in range(40):
        dag_a = a6.mk_binary(SYM_ADD, dag_a, dag_a)
        dag_b = a6.mk_binary(SYM_ADD, dag_b, dag_b)
    assert_equal(kbo_compare(a6, dag_b, dag_a).get[0]().value.copy(), KBO_GREATER)

    # 7. `arith.mojo`: `$int(2 + 2)` and `$rat(1 + 1/2)` simplify their argument!
    var a7 = TermArena()
    var int_s = a7.intern_sym("$int")
    var rat_s = a7.intern_sym("$rat")
    var two_plus_two = a7.mk_binary(SYM_ADD, a7.mk_int(2), a7.mk_int(2))
    var one_plus_half = a7.mk_binary(SYM_ADD, a7.mk_int(1), a7.mk_frac(1, 2))
    assert_equal(simplify_literal_arith(a7, Literal(False, a7.mk_unary(int_s, two_plus_two))).get[0]().value.copy()[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a7, Literal(False, a7.mk_unary(rat_s, one_plus_half))).get[0]().value.copy()[0], LIT_TRUE)

    # 8. `axioms.mojo`: `nthrt(4, x)` bounds are KBO-active and prove `x >= 0 => nthrt(4, x) <= (x + 3) / 4`!
    var ctx8 = Context()
    var x8 = Real("x", ctx8)
    assert_true(prove(nthrt(4, x8) <= (x8 + 3) / 4, assume=[x8 >= 0]).get[0]().value.copy().is_proved())

    # 9. `formula.mojo`: `parse_exact_rational("1e999999999")` raises; `formula_to_cnf` raises on quantifiers!
    var ov_raised = False
    try:
        _ = parse_exact_rational("1e999999999")
    except:
        ov_raised = True
    assert_true(ov_raised)
    var q_raised = False
    try:
        var dummy9 = Literal(False, 0)
        var qnodes = List[FNode]()
        qnodes.append(FNode(FM_LIT, -1, -1, Literal(False, a7.mk_binary(SYM_LE, a7.mk_int(0), a7.mk_int(1)))))
        qnodes.append(FNode(FM_FORALL, 0, -1, dummy9, a7.fresh_var(), "X"))
        _ = formula_to_cnf(qnodes, 1, False)
    except:
        q_raised = True
    assert_true(q_raised)

    # 10. `tptp.mojo`: inline ground axiom without `include` keeps `has_explicit_axioms == False`!
    with open("/tmp/mt_r9_inline_ghyp.tptp", "w") as fg:
        fg.write("fof(h, axiom, 0 <= 1).\nfof(c, conjecture, ! [X] : (exp(X) >= 1 + X)).\n")
    var a10 = TermArena()
    var p_ghyp = parse_tptp_file(a10, "/tmp/mt_r9_inline_ghyp.tptp", tptp_root="/tmp")
    assert_false(p_ghyp.has_explicit_axioms)
    assert_equal(len(p_ghyp.axioms), 0)

    # 11. `smt2.mojo`: reject `push`/`pop`/`define-fun`/`Int`; honor `exit`, `pi` shadowing,
    #     `forall` shadowing `form_bindings`, `|quoted|` tokens, parallel `let`, and `(- x)` formatting!
    var smt_bad: List[String] = [
        "(declare-const x Real) (push 1) (assert (< x 0)) (pop 1) (assert (> x 0))",
        "(define-fun c () Real 5) (assert (<= c 0))",
        "(declare-const n Int) (assert (< 0 n))",
        "(assert (forall ((n Int)) (<= 0 n)))",
        "(declare-const x Real) (assert (= (ite (<= x 0) 1 2) 1))",
        "(assert (forall ((",
    ]
    for bi in range(len(smt_bad)):
        var a_b = TermArena()
        var b_raised = False
        try:
            _ = parse_smt2_conjecture(a_b, smt_bad[bi])
        except:
            b_raised = True
        assert_true(b_raised)
    # `(let ((pi 0)) (= pi 0))` binds `pi -> 0`, NOT `SYM_PI`!
    var a_pi = TermArena()
    var p_pi = parse_smt2_conjecture(a_pi, "(assert (let ((pi 0)) (= pi 0)))")
    assert_equal(a_pi.arg(p_pi.goal_clauses[0][0].atom, 0), a_pi.mk_int(0))
    # `forall` shadows outer `form_bindings`!
    var a_sh = TermArena()
    var p_sh = parse_smt2_conjecture(a_sh, "(declare-const a Real) (assert (let ((x (<= a 0))) (forall ((x Real)) (= x 1))))")
    assert_equal(len(p_sh.goal_clauses), 1)
    # Quoted `|(|` and `|123|` and `(exit)` stopping!
    var a_q = TermArena()
    var p_q = parse_smt2_conjecture(a_q, "(declare-const |123| Real) (assert (<= |123| 0)) (exit) (assert (< 1 0))")
    assert_equal(len(p_q.goal_clauses), 1)
    assert_false(a_q.is_rat(a_q.arg(p_q.goal_clauses[0][0].atom, 0)))
    # `format_smt2_clauses` prints `(- x)` instead of `(neg x)`!
    var a_fmt = TermArena()
    var xf = a_fmt.fresh_skolem("x")
    var fmt_s = format_smt2_clauses(a_fmt, [[Literal(False, a_fmt.mk_binary(SYM_LE, a_fmt.mk_unary(SYM_NEG, xf), a_fmt.mk_int(0)))]])
    assert_true("(- " in fmt_s)
    assert_false("(neg " in fmt_s)

    # 12. `api.mojo`: `check_sat` works on non-ground `ExistsReal` queries!
    var ctx12 = Context()
    var ex12 = ExistsReal("x", ctx12)
    var ey12 = ExistsReal("y", ctx12)
    assert_equal(check_sat([Eq(ex12 * ey12, 1), Eq(ex12, 0)]), RCF_UNSAT)

    # 13. `domain_check.mojo` & `engine.mojo`: folded constants, `SYM_NEG`, `SYM_POW`/`SYM_NTHRT`/`SYM_TAN`,
    #     and `extra_axioms` domain checks!
    var ctx13 = Context()
    var x13 = Real("x", ctx13)
    var dc13 = DomainContext()
    dc13.declare_real(x13)
    var ood_formulas: List[Formula] = [
        sqrt(-RealVal(1, ctx13)) >= 0,
        sqrt(RealVal(1, ctx13) - RealVal(2, ctx13)) >= 0,
        ln(RealVal(1, ctx13) - RealVal(1, ctx13)) <= 0,
        RealVal(1, ctx13) / (RealVal(1, ctx13) - RealVal(1, ctx13)) <= 0,
        RealVal(0, ctx13) ** RealVal(-1, ctx13) >= 0,
        RealVal(-1, ctx13) ** RatVal(1, 2, ctx13) >= 0,
        nthrt(0, RealVal(2, ctx13)) >= 0,
        nthrt(2, RealVal(-1, ctx13)) >= 0,
        tan(pi(ctx13) / 2) >= 0,
    ]
    for oi in range(len(ood_formulas)):
        var cl = build_goal_clauses(ood_formulas[oi])
        assert_equal(domain_check_status(classify_scalar_domain(ctx13.arena(), cl, dc13)), DOMAIN_OUT_OF_DOMAIN)
    # `extra_axioms` with uncertified Skolem `c_uncert` MUST be refused by `engine.prove_checked`!
    var ctx13b = Context()
    var x13b = Real("x", ctx13b)
    var c_uncert = Real("c_uncert", ctx13b)
    var eng13 = MetiTarskiEngine()
    var bad_ax = Axiom("uncert_ax", c_uncert**2 + 1 <= 0)
    var out_bad_ax = eng13.prove_checked(x13b**2 >= 0, real_vars=[x13b], extra_axioms=bad_ax).get[0]().value.copy()
    assert_equal(engine_outcome_status(out_bad_ax), ENGINE_REFUSED_DOMAIN)

    print("  [PASS] Round-9 Track Local: reconstruct bypass/alpha/subset-ext, poly overflow/horner, kbo wf/DAG, smt2, api, domain_check")


def test_round10_track_local_soundness() raises:
    # 1. `arith.mojo`: Scalar domain guards in `_simp_rel_zero` and negated `square_split_clause`,
    #    plus DAG memoization in `_has_piecewise_sym` and factor cap in `_collect_mul_factors`.
    var a1 = TermArena()
    var sk_a = a1.fresh_skolem("a")
    var z0 = a1.mk_int(0)
    var o1 = a1.mk_int(1)
    var inv0 = a1.mk_binary(SYM_DIV, o1, z0)
    var inva = a1.mk_binary(SYM_DIV, o1, sk_a)
    var pow00 = a1.mk_binary(SYM_POW, z0, z0)

    # `~((1/0)*0 = 0)`, `~((1/a)*0 = 0)`, `~((0^0)*0 = 0)`, `exp(1/a) <= 0`, `cosh(1/a) <= 0`
    # MUST NOT drop their Scalar div/0^0 guards and collapse to `[]`!
    var bad_zero_lits: List[Literal] = [
        Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, inv0, z0), z0)),
        Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, inva, z0), z0)),
        Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, pow00, z0), z0)),
        Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_EXP, inva), z0)),
        Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_COSH, inva), z0)),
    ]
    for bi in range(len(bad_zero_lits)):
        var sc = simplify_clause_arith(a1, [bad_zero_lits[bi]]).get[0]().value.copy()
        if case .Some(slits) = sc:
            assert_true(len(slits) > 0)
    # Specifically, `exp(1/a) <= 0` and `cosh(1/a) <= 0` stay `LIT_KEEP` (not `LIT_FALSE`).
    assert_equal(simplify_literal_arith(a1, bad_zero_lits[3]).get[0]().value.copy()[0], LIT_KEEP)
    assert_equal(simplify_literal_arith(a1, bad_zero_lits[4]).get[0]().value.copy()[0], LIT_KEEP)

    # Negated `square_split_clause` must skip expressions containing division / `0^0`.
    var sq_bad = square_split_clause(a1, [Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, sk_a, inv0), z0))]).get[0]().value.copy()
    assert_equal(len(sq_bad), 0)

    # `_has_piecewise_sym` DAG memoization: depth-35 diamond returns immediately!
    var dag_p = sk_a
    for _ in range(35):
        dag_p = a1.mk_binary(SYM_ADD, dag_p, dag_p)
    assert_false(_has_piecewise_sym(a1, dag_p))

    # `_collect_mul_factors` cap: depth-10 `t^8` diamond stays bounded and returns immediately!
    var dag_m = sk_a
    for _ in range(10):
        dag_m = a1.mk_binary(SYM_POW, dag_m, a1.mk_int(8))
    var mfacs = _collect_mul_factors(a1, dag_m)
    assert_equal(len(mfacs), 0)

    # 2. `smt2.mojo`: quoted numbers/built-ins, duplicate `let`, arbitrary depth formula `let`,
    #    unary `distinct`, unclosed parens at EOF, and quoted identifier round-tripping.
    # Unquoted `0` inside `(exists ((|0| Real)) (= 0 1))` remains numeric `KIND_RAT(0)`.
    var a_q0 = TermArena()
    var p_q0 = parse_smt2_conjecture(a_q0, "(assert (exists ((|0| Real)) (= 0 1)))")
    assert_true(a_q0.is_rat(a_q0.arg(p_q0.goal_clauses[0][0].atom, 0)))

    # Quoted `|pi|` and `|sin|` do NOT taint built-in `SYM_PI`/`SYM_SIN` as Skolems, and `(|+| x y)` is not `SYM_ADD`.
    var a_qb = TermArena()
    var p_qb = parse_smt2_conjecture(
        a_qb,
        "(declare-const |pi| Real) (declare-fun |sin| (Real) Real) (declare-fun |+| (Real Real) Real) (declare-const x Real) (assert (<= (|+| |pi| (|sin| x)) 0))",
    )
    assert_false(SYM_PI in a_qb.skolem_syms)
    assert_false(SYM_SIN in a_qb.skolem_syms)
    var lhs_qb = a_qb.arg(p_qb.goal_clauses[0][0].atom, 0)
    assert_true(a_qb.nodes[Int(lhs_qb)].sym != SYM_ADD)

    # Depth-3 nested formula `let` parses cleanly!
    var a_let3 = TermArena()
    var p_let3 = parse_smt2_conjecture(
        a_let3,
        "(declare-const x Real) (assert (let ((p (let ((q (let ((r (< x 0))) r))) q))) (= p true)))",
    )
    assert_true(len(p_let3.goal_clauses) >= 1)

    # Malformed SMT-LIB2 inputs MUST raise clean parse errors (no crashes / silent drops).
    var smt_r10_bad: List[String] = [
        "(assert (<= (let ((x 1) (x 2)) x) 3))",
        "(assert (let ((p (< 0 1)) (p (< 1 2))) p))",
        "(declare-const x Real) (assert (distinct x))",
        "(set-logic QF_NRA",
        "(declare-const x Real) (assert (= x \"abc\"))",
        "(declare-const x Real) (assert (<= (^ x 2 3) 0))",
    ]
    for bi in range(len(smt_r10_bad)):
        var a_b = TermArena()
        var raised = False
        try:
            _ = parse_smt2_conjecture(a_b, smt_r10_bad[bi])
        except:
            raised = True
        assert_true(raised)

    # `format_smt2_clauses` quotes non-simple identifiers with `|...|` and round-trips!
    var a_rt = TermArena()
    var sym_sp = a_rt.intern_sym("my var")
    var sk_sp = a_rt.mk_const(sym_sp)
    var rt_txt = format_smt2_clauses(a_rt, [[Literal(False, a_rt.mk_binary(SYM_LE, sk_sp, a_rt.mk_int(0)))]])
    assert_true("|my var|" in rt_txt)
    var a_rt2 = TermArena()
    var p_rt2 = parse_smt2_conjecture(a_rt2, rt_txt)
    assert_equal(len(p_rt2.goal_clauses), 1)

    # 3. `tptp.mojo`: truncated `fof(` / `fof(a,` / `include(` raise clean parse errors (no OOB crash).
    var tptp_bad: List[String] = ["fof(", "fof(a,", "include("]
    for ti in range(len(tptp_bad)):
        var a_tb = TermArena()
        var raised = False
        try:
            _ = parse_tptp_conjecture(a_tb, tptp_bad[ti])
        except:
            raised = True
        assert_true(raised)

    # 4. `domain_check.mojo` & `engine.mojo`: `_CVAL_PI_MUL` domain violations, `0/pi`, `0^65`, and empty goal with `extra_axioms`.
    var ctx4 = Context()
    var x4 = Real("x", ctx4)
    var dc4 = DomainContext()
    dc4.declare_real(x4)
    var pi_ood: List[Formula] = [
        sqrt(-pi(ctx4)) >= 0,
        ln(-pi(ctx4)) <= 0,
        arcsin(pi(ctx4)) >= 0,
        arccos(-pi(ctx4) / 3) >= 0,
        (-pi(ctx4)) ** RatVal(1, 2, ctx4) >= 0,
        nthrt(2, -pi(ctx4)) >= 0,
        RealVal(1, ctx4) / (RealVal(0, ctx4) / pi(ctx4)) <= 0,
        RealVal(1, ctx4) / (RealVal(0, ctx4) ** RealVal(65, ctx4)) <= 0,
    ]
    for oi in range(len(pi_ood)):
        var cl = build_goal_clauses(pi_ood[oi])
        assert_equal(domain_check_status(classify_scalar_domain(ctx4.arena(), cl, dc4)), DOMAIN_OUT_OF_DOMAIN)
    # Zero false positives: `arcsin(pi/4)` is strictly inside `[-1, 1]`!
    var cl_ok = build_goal_clauses(arcsin(pi(ctx4) / 4) >= 0)
    assert_equal(domain_check_status(classify_scalar_domain(ctx4.arena(), cl_ok, dc4)), DOMAIN_OK)

    # Empty `negated_goal_clauses` MUST still return `DOMAIN_EMPTY_GOAL` even when `extra_axioms` is non-empty!
    var eng4 = MetiTarskiEngine()
    var ax_ok = Axiom("ok_ax", x4**2 >= 0)
    var out_empty = eng4.prove_checked(ctx4.arena(), List[List[Literal]](), dc4, extra_axioms=ax_ok).get[0]().value.copy()
    assert_equal(engine_outcome_status(out_empty), ENGINE_REFUSED_DOMAIN)
    assert_equal(domain_check_status(engine_outcome_domain_check(out_empty)), DOMAIN_EMPTY_GOAL)

    # 5. `reconstruct.mojo`: non-greedy `SYM_EQ` backtracking in `_clauses_alpha_equiv`!
    var a5 = TermArena()
    var vx = a5.mk_var(a5.fresh_var())
    var vy = a5.mk_var(a5.fresh_var())
    var va = a5.mk_var(a5.fresh_var())
    var vb = a5.mk_var(a5.fresh_var())
    var c_xy: List[Literal] = [
        Literal(False, a5.mk_binary(SYM_EQ, vx, vy)),
        Literal(False, a5.mk_binary(SYM_LE, vx, a5.mk_int(0))),
    ]
    var c_ba: List[Literal] = [
        Literal(False, a5.mk_binary(SYM_EQ, vb, va)),
        Literal(False, a5.mk_binary(SYM_LE, va, a5.mk_int(0))),
    ]
    assert_true(_clauses_alpha_equiv(a5, c_xy, c_ba))

    # 6. `reconstruct.mojo` + `rcf.mojo` provenance: open-clause-first sub-query `[C_open_1, C_open_2, C_closed]`
    #    followed by `[C_open_1, C_open_2]` cache hit MUST tag BOTH steps as `OP_RCF_EXTERNAL_CLAIM` / `DEP_EXTERNAL`!
    var a6 = TermArena()
    var rx = a6.fresh_skolem("rx")
    var ry = a6.fresh_skolem("ry")
    var rx2 = a6.mk_binary(SYM_MUL, rx, rx)
    var ry2 = a6.mk_binary(SYM_MUL, ry, ry)
    var rxy = a6.mk_binary(SYM_MUL, rx, ry)
    # `x^2 + y^2 < 1` (open strict) and `x*y > 1/2` (open strict) are UNSAT over R via Z3,
    # and `x <= 10` is a closed inequality that triggers `check_sat`'s open-clause-first sub-query!
    var l_open1 = Literal(True, a6.mk_binary(SYM_LE, a6.mk_int(1), a6.mk_binary(SYM_ADD, rx2, ry2)))
    var l_open2 = Literal(True, a6.mk_binary(SYM_LE, rxy, a6.mk_frac(1, 2)))
    var l_cl1 = Literal(False, a6.mk_binary(SYM_LE, rx, a6.mk_int(10)))
    var l_cl2 = Literal(False, a6.mk_binary(SYM_LE, ry, a6.mk_int(10)))
    var goal6: List[List[Literal]] = [[l_open1], [l_open2], [l_cl1, l_cl2]]
    var pf6 = MTProof()
    var id_o1 = pf6.record(INF_ASSUME, [l_open1], List[ProofId](), "goal")
    var id_o2 = pf6.record(INF_ASSUME, [l_open2], List[ProofId](), "goal")
    var id_sp = pf6.record(INF_ASSUME, [l_cl1, l_cl2], List[ProofId](), "goal")
    var id_sl = pf6.record(INF_CASE_SPLIT, [l_cl1], [id_sp], "split_left")
    var id_e1 = pf6.record(INF_DECISION, List[Literal](), [id_o1, id_o2, id_sl], "rcf_contradiction")
    var id_sr = pf6.record(INF_CASE_SPLIT, [l_cl2], [id_sp, id_e1], "split_right")
    var id_e2 = pf6.record(INF_DECISION, List[Literal](), [id_o1, id_o2], "rcf_contradiction")
    var id_rt = pf6.record(INF_CASE_SPLIT, List[Literal](), [id_e1, id_e2], "right_collapse")
    _ = id_sr
    var rec6 = reconstruct_recipe(a6, goal6, pf6, id_rt)
    assert_true(rec6.verified)
    assert_equal(len(rec6.external_claims), 2)
    var ext_ops6 = 0
    for oi in range(len(rec6.ops)):
        if rec6.ops[oi].op == OP_RCF_EXTERNAL_CLAIM:
            assert_equal(rec6.ops[oi].dep_class, DEP_EXTERNAL)
            ext_ops6 += 1
    assert_equal(ext_ops6, 2)

    print("  [PASS] Round-10 Track Local: arith Scalar/DAG, smt2 quotes/let/eof, tptp EOF, domain_check pi/empty, alpha SYM_EQ, open-subquery ext provenance")


def test_round11_track_local_soundness() raises:
    # 1. `poly.mojo`: `lower_rfrac` propagates failure on `1/0` child & preserves `SYM_POW` fallback guards,
    #    and guards constant non-positive base on 2-ary `pow(0, 2)` / `pow(-2, 3)`.
    var a1 = TermArena()
    var sk_a = a1.fresh_skolem("a")
    var sk_x = a1.fresh_skolem("x")
    var sk_y = a1.fresh_skolem("y")
    var z0 = a1.mk_int(0)
    var o1 = a1.mk_int(1)
    var inv0 = a1.mk_binary(SYM_DIV, o1, z0)
    var inva = a1.mk_binary(SYM_DIV, o1, sk_a)
    var exp_inv0 = a1.mk_unary(SYM_EXP, inv0)
    var sin_inv0 = a1.mk_unary(SYM_SIN, inv0)

    # `~(0 * exp(1/0) = 0)` and `sin(1/0) + 1 <= sin(1/0)` MUST NOT simplify to `[]`!
    var c_exp0 = simplify_clause_arith(a1, [Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, z0, exp_inv0), z0))]).get[0]().value.copy()
    if case .Some(sl) = c_exp0:
        assert_true(len(sl) > 0)
    var c_sin0 = simplify_clause_arith(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_ADD, sin_inv0, o1), sin_inv0))]).get[0]().value.copy()
    if case .Some(sl) = c_sin0:
        assert_true(len(sl) > 0)

    # `((1/a)^x) + 1 <= ((1/a)^x)` and `~(0 * (1/a)^(1/2) = 0)` MUST preserve guard `a = 0`!
    var pow_inva_x = a1.mk_binary(SYM_POW, inva, sk_x)
    var c_px = simplify_clause_arith(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_ADD, pow_inva_x, o1), pow_inva_x))]).get[0]().value.copy()
    assert_true(Bool(c_px))
    assert_true(len(c_px.value()) > 0)
    var pow_inva_half = a1.mk_binary(SYM_POW, inva, a1.mk_frac(1, 2))
    var c_ph = simplify_clause_arith(a1, [Literal(True, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, z0, pow_inva_half), z0))]).get[0]().value.copy()
    assert_true(Bool(c_ph))
    assert_true(len(c_ph.value()) > 0)

    # 2-ary `pow`: reject constant `<= 0` base while preserving symbolic `pow(x, y) > 0`.
    var pow_sym = a1.intern_sym("pow")
    var pow_0_2 = a1.mk_binary(pow_sym, z0, a1.mk_int(2))
    var pow_m2_3 = a1.mk_binary(pow_sym, a1.mk_int(-2), a1.mk_int(3))
    var pow_xy = a1.mk_binary(pow_sym, sk_x, sk_y)
    var c_p0 = simplify_clause_arith(a1, [Literal(False, a1.mk_binary(SYM_LE, pow_0_2, z0))]).get[0]().value.copy()
    assert_true(Bool(c_p0) and len(c_p0.value()) > 0)
    var c_pm = simplify_clause_arith(a1, [Literal(False, a1.mk_binary(SYM_LE, pow_m2_3, z0))]).get[0]().value.copy()
    assert_true(Bool(c_pm) and len(c_pm.value()) > 0)
    assert_false(is_arith_tautology(a1, [Literal(True, a1.mk_binary(SYM_LE, pow_m2_3, z0))]))
    assert_true(is_arith_tautology(a1, [Literal(True, a1.mk_binary(SYM_LE, pow_xy, z0))]))

    # 2. `arith.mojo`: negated `product_split_clause` skips `has_div(f)`, `is_arith_tautology` checks `has_div`,
    #    and `already_single_quo` handles `sf <= NUM / DEN` without guard loop or false tautology deletion!
    var invx = a1.mk_binary(SYM_DIV, o1, sk_x)
    var exp_invx = a1.mk_unary(SYM_EXP, invx)
    var ps_bad = product_split_clause(a1, [Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, exp_invx, sk_x), z0))]).get[0]().value.copy()
    # Branch 3 (`x = 0`) MUST emit the Scalar guard `x = 0`, so `[x = 0]` satisfies Branch 3 and cannot refute it!
    assert_equal(len(ps_bad), 3)
    var sb3 = simplify_clause_arith(a1, ps_bad[2]).get[0]().value.copy()
    var has_x_eq_0 = False
    var lit_x_eq0 = Literal(False, a1.mk_binary(SYM_EQ, sk_x, z0))
    if case .Some(b3l) = sb3:
        for bi in range(len(b3l)):
            if b3l[bi] == lit_x_eq0:
                has_x_eq_0 = True
    else:
        has_x_eq_0 = True
    assert_true(has_x_eq_0)
    assert_false(is_arith_tautology(a1, [Literal(True, a1.mk_binary(SYM_LE, exp_inv0, z0))]))
    assert_false(is_arith_tautology(a1, [Literal(False, a1.mk_binary(SYM_LE, z0, a1.mk_unary(SYM_ABS, inv0)))]))

    var lit_sf_quo = Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_EXP, sk_x), invx))
    var lit_x_neq0 = Literal(True, a1.mk_binary(SYM_EQ, sk_x, z0))
    var s_sq1 = simplify_clause_arith(a1, [lit_sf_quo]).get[0]().value.copy()
    assert_true(Bool(s_sq1))
    assert_equal(len(s_sq1.value()), 1)
    var s_sq2 = simplify_clause_arith(a1, [lit_sf_quo, lit_x_neq0]).get[0]().value.copy()
    assert_true(Bool(s_sq2))
    assert_equal(len(s_sq2.value()), 2)

    # Complex quotient denominators must retain their proof-critical zero-denominator branch.
    var tanh_x = a1.mk_unary(SYM_TANH, sk_x)
    var sinh_x = a1.mk_unary(SYM_SINH, sk_x)
    var cosh_x = a1.mk_unary(SYM_COSH, sk_x)
    var sinh_cosh = a1.mk_binary(SYM_MUL, sinh_x, cosh_x)
    var complex_den = a1.mk_binary(SYM_MUL, tanh_x, sinh_cosh)
    var tanh_quo = a1.mk_binary(SYM_DIV, a1.mk_binary(SYM_ADD, o1, sinh_cosh), complex_den)
    var lit_tanh_quo = Literal(False, a1.mk_binary(SYM_LE, tanh_x, tanh_quo))
    var s_tanh_quo = simplify_clause_arith(a1, [lit_tanh_quo]).get[0]().value.copy()
    assert_true(Bool(s_tanh_quo))
    # Strictly positive cosh is cancelled from the denominator guard.
    var lit_den_eq0 = Literal(False, a1.mk_binary(SYM_EQ, a1.mk_binary(SYM_MUL, tanh_x, sinh_x), z0))
    var has_den_eq0 = False
    for li in range(len(s_tanh_quo.value())):
        if s_tanh_quo.value()[li] == lit_den_eq0:
            has_den_eq0 = True
    assert_true(has_den_eq0)

    # Internal denominator guards must not block syntactic `f = c | f <= c` redundancy elimination.
    var guarded_atan = a1.mk_unary(SYM_ARCTAN, invx)
    var lit_guarded_eq = Literal(False, a1.mk_binary(SYM_EQ, guarded_atan, z0))
    var lit_guarded_le = Literal(False, a1.mk_binary(SYM_LE, guarded_atan, z0))
    var pruned_guarded = _drop_subsumed_zero_eqs(a1, [lit_guarded_eq, lit_guarded_le])
    assert_equal(len(pruned_guarded), 1)
    assert_true(pruned_guarded[0] == lit_guarded_le)

    # 3. `smt2.mojo`: leading-dot Skolem `|.5|` & formula-head `|and|` round-tripping + `(declare-const |pi| Real)` scoping!
    var a_dot = TermArena()
    var p_dot = parse_smt2_conjecture(a_dot, "(declare-const |.5| Real) (assert (= |.5| 0))")
    var s_dot = format_smt2_clauses(a_dot, p_dot.goal_clauses)
    assert_true("|.5|" in s_dot)
    var a_dot2 = TermArena()
    var p_dot2 = parse_smt2_conjecture(a_dot2, s_dot)
    assert_equal(len(p_dot2.goal_clauses), 1)
    assert_false(a_dot2.is_rat(a_dot2.arg(p_dot2.goal_clauses[0][0].atom, 0)))

    var a_and = TermArena()
    var p_and = parse_smt2_conjecture(a_and, "(declare-const x Real) (declare-fun |and| (Real) Real) (assert (= (|and| x) 0))")
    var s_and = format_smt2_clauses(a_and, p_and.goal_clauses)
    assert_true("|and|" in s_and)
    var a_and2 = TermArena()
    var p_and2 = parse_smt2_conjecture(a_and2, s_and)
    assert_equal(len(p_and2.goal_clauses), 1)

    # `(declare-const |pi| Real)` MUST NOT hijack subsequent unquoted built-in `pi` (`SYM_PI`)!
    var a_qpi = TermArena()
    var p_qpi = parse_smt2_conjecture(a_qpi, "(declare-const |pi| Real) (assert (= |pi| 0)) (assert (< 3 pi))")
    assert_equal(len(p_qpi.goal_clauses), 2)
    var t_qpi = a_qpi.arg(p_qpi.goal_clauses[0][0].atom, 0)
    assert_true(a_qpi.nodes[Int(t_qpi)].sym != SYM_PI)
    # `(< 3 pi)` becomes `~(pi <= 3)`, so arg 0 of atom is `SYM_PI`!
    var a_lt = p_qpi.goal_clauses[1][0].atom
    assert_true(
        a_qpi.nodes[Int(a_qpi.arg(a_lt, 0))].sym == SYM_PI
        or a_qpi.nodes[Int(a_qpi.arg(a_lt, 1))].sym == SYM_PI
    )

    print("  [PASS] Round-11 Track Local: poly lower_rfrac/pow guards, arith product_split/single_quo/taut, smt2 |.5|/|and|/|pi|")


def test_round12_track_local_soundness() raises:
    # 1. `poly.mojo`: `_divide_spoly_by_factors` canonical `mono_lt` re-sorting (blocks `1/2 = 1`!)
    #    and `SYM_POW` fallback Scalar guards for `ei < -4096`, fractional, and symbolic powers.
    var a1 = TermArena()
    var sk_a = a1.fresh_skolem("a")
    var sk_b = a1.fresh_skolem("b")
    assert_true(sk_a < sk_b)
    var z0 = a1.mk_int(0)
    var o1 = a1.mk_int(1)
    var ab_plus_a2 = a1.mk_binary(SYM_ADD, a1.mk_binary(SYM_MUL, sk_a, sk_b), a1.mk_binary(SYM_MUL, sk_a, sk_a))
    var q_ab = a1.mk_binary(SYM_DIV, ab_plus_a2, sk_a)
    var num_t = a1.mk_binary(SYM_ADD, a1.mk_binary(SYM_SUB, q_ab, a1.mk_binary(SYM_ADD, sk_a, sk_b)), o1)
    var den_t = a1.mk_binary(SYM_ADD, sk_a, o1)
    var frac_t = a1.mk_binary(SYM_DIV, num_t, den_t)
    var rf_t = lower_rfrac(a1, frac_t)
    assert_true(Bool(rf_t))
    # Must reduce to `1 / (a + 1)` (non-constant denominator), NEVER `1 / 1`!
    assert_false(rf_t.value().den.is_const())

    # `0 * 0^(-5000)`, `0 * x^(-5000)`, `0 * 0^(-1/2)`, `0 * 0^y` MUST NOT simplify to `[]`!
    var bad_pows: List[Literal] = [
        Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, z0, a1.mk_binary(SYM_POW, z0, a1.mk_int(-5000))), z0)),
        Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, z0, a1.mk_binary(SYM_POW, sk_a, a1.mk_int(-5000))), z0)),
        Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, z0, a1.mk_binary(SYM_POW, z0, a1.mk_frac(-1, 2))), z0)),
        Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, z0, a1.mk_binary(SYM_POW, z0, sk_b)), z0)),
    ]
    for bi in range(len(bad_pows)):
        var sc = simplify_clause_arith(a1, [bad_pows[bi]]).get[0]().value.copy()
        assert_true(Bool(sc) and len(sc.value()) > 0)

    # 2. `arith.mojo`: positive `product_split_clause` skips `has_div(prod_f)`, and `$real(1/0)` / `$real(1/a)` keep `has_div`.
    var inv0 = a1.mk_binary(SYM_DIV, o1, z0)
    var inva = a1.mk_binary(SYM_DIV, o1, sk_a)
    var ps_pos = product_split_clause(
        a1,
        [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, a1.mk_unary(SYM_EXP, inv0), sk_a), a1.mk_int(-1)))],
    ).get[0]().value.copy()
    assert_equal(len(ps_pos), 0)
    var real_sym = a1.intern_sym("$real")
    var sc_r0 = simplify_clause_arith(a1, [Literal(True, a1.mk_unary(real_sym, inv0))]).get[0]().value.copy()
    assert_true(Bool(sc_r0) and len(sc_r0.value()) > 0)
    var sc_ra = simplify_clause_arith(a1, [Literal(True, a1.mk_unary(real_sym, inva))]).get[0]().value.copy()
    assert_true(Bool(sc_ra) and len(sc_ra.value()) > 0)

    # 3. `smt2.mojo`: bijective `__smt_q_` escaping, user `neg`, bare built-ins/predicates rejected,
    #    consistent `|pi|` vs `pi` `let` scoping, full `format_smt2_clauses` round-trip, and `(assert true)`.
    var a_col = TermArena()
    var p_col = parse_smt2_conjecture(
        a_col,
        "(declare-const |pi| Real) (declare-const __smt_q_pi Real) (assert (not (= |pi| __smt_q_pi)))",
    )
    var eq_col = p_col.goal_clauses[0][0].atom
    assert_true(a_col.arg(eq_col, 0) != a_col.arg(eq_col, 1))

    var a_neg = TermArena()
    var p_neg = parse_smt2_conjecture(a_neg, "(declare-fun neg (Real) Real) (assert (= (neg 1) 1))")
    var neg_call = a_neg.arg(p_neg.goal_clauses[0][0].atom, 0)
    assert_true(a_neg.nodes[Int(neg_call)].sym != SYM_NEG)

    var smt_r12_bad: List[String] = [
        "(declare-const exp Real) (assert (= exp 1))",
        "(declare-const x Real) (assert (<= (<= x 0) 1))",
    ]
    for bi in range(len(smt_r12_bad)):
        var a_b = TermArena()
        var raised = False
        try:
            _ = parse_smt2_conjecture(a_b, smt_r12_bad[bi])
        except:
            raised = True
        assert_true(raised)

    # Consistent `|pi|` vs `pi` binding keys in `let`!
    var a_lp1 = TermArena()
    var p_lp1 = parse_smt2_conjecture(a_lp1, "(declare-const |pi| Real) (assert (let ((pi 1)) (= |pi| 2)))")
    assert_false(a_lp1.is_rat(a_lp1.arg(p_lp1.goal_clauses[0][0].atom, 0)))

    var a_lp2 = TermArena()
    var p_lp2 = parse_smt2_conjecture(a_lp2, "(assert (let ((|pi| 1)) (= |pi| pi)))")
    var eq_lp2 = p_lp2.goal_clauses[0][0].atom
    assert_true(a_lp2.is_rat(a_lp2.arg(eq_lp2, 0)))
    assert_equal(a_lp2.nodes[Int(a_lp2.arg(eq_lp2, 1))].sym, SYM_PI)

    # Full `format_smt2_clauses` round-trip: n-ary user fn, non-Skolem const, free `KIND_VAR` -> `forall`, `|pi|`, `a|b`!
    var a_f = TermArena()
    var f_sym = a_f.intern_sym("my_fn", is_skolem=False)
    var c_sym = a_f.intern_sym("my_c", is_skolem=False)
    var bar_sym = a_f.intern_sym("a|b", is_skolem=True)
    var v0 = a_f.mk_var(a_f.fresh_var())
    var cl_f: List[List[Literal]] = [
        [Literal(False, a_f.mk_binary(SYM_LE, a_f.mk_unary(f_sym, v0), a_f.mk_const(c_sym)))],
        [Literal(False, a_f.mk_binary(SYM_LE, a_f.mk_const(bar_sym), a_f.mk_int(0)))],
    ]
    var txt_f = format_smt2_clauses(a_f, cl_f)
    assert_true("(declare-fun my_fn (Real) Real)" in txt_f)
    assert_true("(declare-fun my_c () Real)" in txt_f)
    assert_true("(forall ((v_0 Real))" in txt_f)
    var a_f2 = TermArena()
    var p_f2 = parse_smt2_conjecture(a_f2, txt_f)
    assert_equal(len(p_f2.goal_clauses), 2)
    assert_false(a_f2.is_ground(p_f2.goal_clauses[0][0].atom))

    # Quoted `|pi|` round-trips as `|pi|` (not `__smt_q_pi`)!
    var a_qp_rt = TermArena()
    var p_qp_rt = parse_smt2_conjecture(a_qp_rt, "(declare-const |pi| Real) (assert (<= |pi| 1))")
    var txt_qp = format_smt2_clauses(a_qp_rt, p_qp_rt.goal_clauses)
    assert_true("|pi|" in txt_qp)
    assert_false("__smt_q_pi" in txt_qp)

    # `(assert true)` succeeds with 0 goal clauses instead of raising "no assertions found"!
    var a_tr = TermArena()
    var p_tr = parse_smt2_conjecture(a_tr, "(set-logic QF_NRA) (assert true) (check-sat)")
    assert_equal(len(p_tr.goal_clauses), 0)

    print("  [PASS] Round-12 Track Local: poly mono_lt/pow guards, arith prod/real, smt2 bijective escaping/scoping/round-trip")


def test_round13_track_local_soundness() raises:
    # 1. `formula.mojo`: 30-level nested `let` DAG inside `forall`, 30-level `Formula` `&` DAG, and `max_clauses` OOM guard!
    var smt_dag = String("(assert (forall ((x Real)) (let ((p0 (<= x 0))) ")
    for k in range(1, 31):
        smt_dag += String("(let ((p", k, " (and p", k - 1, " p", k - 1, "))) ")
    smt_dag += "p30"
    for _ in range(31):
        smt_dag += ")"
    smt_dag += "))"
    var a_fdag = TermArena()
    var p_fdag = parse_smt2_conjecture(a_fdag, smt_dag)
    assert_true(len(p_fdag.goal_clauses) >= 1)

    var ctx_dag = Context()
    var x_dag = Real("x", ctx_dag)
    var f_dag = x_dag <= 0
    for _ in range(30):
        f_dag = f_dag & f_dag
    var cnf_dag = f_dag.to_clauses()
    assert_equal(len(cnf_dag), 1)

    # Pre-allocation OOM / `max_clauses` guard in `formula_to_cnf`!
    var a_oom = TermArena()
    var dummy_oom = Literal(False, 0)
    var nodes_oom = List[FNode]()
    for k in range(10):
        nodes_oom.append(FNode(FM_LIT, -1, -1, Literal(False, a_oom.mk_binary(SYM_LE, a_oom.fresh_skolem(String("u", k)), a_oom.mk_int(0)))))
    var cur_and = 0
    for k in range(1, 10):
        nodes_oom.append(FNode(FM_AND, cur_and, k, dummy_oom))
        cur_and = len(nodes_oom) - 1
    var oom_raised = False
    try:
        _ = formula_to_cnf(nodes_oom, cur_and, False, max_clauses=8)
    except:
        oom_raised = True
    assert_true(oom_raised)

    # 2. `reconstruct.mojo`: `_terms_alpha_match` depth-30 shared DAG returns immediately!
    var a_am = TermArena()
    var dm0 = a_am.mk_var(a_am.fresh_var())
    var um0 = a_am.mk_var(a_am.fresh_var())
    for _ in range(30):
        dm0 = a_am.mk_binary(SYM_ADD, dm0, dm0)
        um0 = a_am.mk_binary(SYM_ADD, um0, um0)
    assert_true(
        _clauses_alpha_equiv(
            a_am,
            [Literal(False, a_am.mk_binary(SYM_LE, dm0, a_am.mk_int(0)))],
            [Literal(False, a_am.mk_binary(SYM_LE, um0, a_am.mk_int(0)))],
        )
    )

    # 3. `tptp.mojo`: `neg(X)` does not hijack `SYM_NEG`, and `pi(1)` / bare `sin` / wrong-arity built-ins raise!
    var a_tneg = TermArena()
    var p_tneg = parse_tptp_conjecture(a_tneg, "fof(g, conjecture, ! [X] : neg(X) = 1).")
    var lhs_tneg = a_tneg.arg(p_tneg[1][0][0].atom, 0)
    assert_true(a_tneg.nodes[Int(lhs_tneg)].sym != SYM_NEG)

    var tptp_r13_bad: List[String] = [
        "fof(g, conjecture, pi(1) <= 0).",
        "fof(g, conjecture, sin <= 1).",
        "fof(g, conjecture, sin(1, 2) <= 0).",
        "fof(g, conjecture, min(1) <= 0).",
    ]
    for ti in range(len(tptp_r13_bad)):
        var a_tb = TermArena()
        var raised = False
        try:
            _ = parse_tptp_conjecture(a_tb, tptp_r13_bad[ti])
        except:
            raised = True
        assert_true(raised)

    # 4. `smt2.mojo`: `v_<vid>` capture avoidance, keyword isolation, built-in arity, backslash rejection, empty round-trip!
    var a_vc = TermArena()
    var p_vc = parse_smt2_conjecture(a_vc, "(declare-const v_1 Real) (assert (forall ((x Real)) (<= v_1 x)))")
    var txt_vc = format_smt2_clauses(a_vc, p_vc.goal_clauses)
    assert_false("(<= v_1 v_1)" in txt_vc)
    var a_vc2 = TermArena()
    var p_vc2 = parse_smt2_conjecture(a_vc2, txt_vc)
    var at_vc2 = p_vc2.goal_clauses[0][0].atom
    assert_true(a_vc2.arg(at_vc2, 0) != a_vc2.arg(at_vc2, 1))
    assert_true(a_vc2.is_ground(a_vc2.arg(at_vc2, 0)))
    assert_false(a_vc2.is_ground(a_vc2.arg(at_vc2, 1)))

    var smt_r13_bad: List[String] = [
        "(declare-const |true| Real) (assert (<= true 1))",
        "(declare-const true Real) (assert (<= true 1))",
        "(assert (let ((true (<= 0 1))) true))",
        "(assert (<= (pi 1) 0))",
        "(assert (<= (sin) 0))",
        "(assert (<= (min 1) 0))",
        "(declare-const |a\\b| Real) (assert (<= |a\\b| 0))",
    ]
    for bi in range(len(smt_r13_bad)):
        var a_sb = TermArena()
        var raised = False
        try:
            _ = parse_smt2_conjecture(a_sb, smt_r13_bad[bi])
        except:
            raised = True
        assert_true(raised)

    # Empty `format_smt2_clauses(a, [])` emits `(assert true)` and round-trips cleanly!
    var a_emp = TermArena()
    var txt_emp = format_smt2_clauses(a_emp, List[List[Literal]]())
    assert_true("(assert true)" in txt_emp)
    var a_emp2 = TermArena()
    var p_emp2 = parse_smt2_conjecture(a_emp2, txt_emp)
    assert_equal(len(p_emp2.goal_clauses), 0)

    print("  [PASS] Round-13 Track Local: formula/reconstruct DAG memo, tptp/smt2 arity & keywords, smt2 v_1 capture & empty round-trip")


def test_round14_track_local_soundness() raises:
    # 1. `formula.mojo`: unbound free `KIND_VAR` in `skolemize_and_cnf` MUST appear as a Skolem function argument!
    var a1 = TermArena()
    var vx_free = a1.fresh_var()
    var vy_ex = a1.fresh_var()
    var dummy1 = Literal(False, 0)
    var nodes1 = List[FNode]()
    nodes1.append(FNode(FM_LIT, -1, -1, Literal(False, a1.mk_binary(SYM_LE, a1.mk_var(vx_free), a1.mk_var(vy_ex)))))
    nodes1.append(FNode(FM_EXISTS, 0, -1, dummy1, vy_ex, "Y"))
    var cnf1 = skolemize_and_cnf(a1, nodes1, 1, False)
    assert_equal(len(cnf1), 1)
    var sk_term = a1.arg(cnf1[0][0].atom, 1)
    assert_true(a1.is_app(sk_term))
    assert_equal(Int(a1.nodes[Int(sk_term)].arity), 1)
    assert_equal(a1.arg(sk_term, 0), a1.mk_var(vx_free))

    # 2. `formula.mojo`: depth-28 `FM_OR` DAG chains in BOTH `skolemize_and_cnf` (SMT2) and `formula_to_cnf` (API)
    #    finish instantaneously without single-clause literal-width OOM!
    var smt_or = String("(declare-const x Real) (assert (let ((p0 (<= 0 x))) ")
    for k in range(1, 29):
        smt_or += String("(let ((p", k, " (or p", k - 1, " (or p", k - 1, " (<= ", k, " x))))) ")
    smt_or += "p28"
    for _ in range(29):
        smt_or += ")"
    smt_or += ")"
    var a_or = TermArena()
    var p_or = parse_smt2_conjecture(a_or, smt_or)
    assert_true(len(p_or.goal_clauses) >= 1)

    var ctx_or = Context()
    var x_or = Real("x", ctx_or)
    var f_or = x_or <= 0
    for k in range(1, 29):
        f_or = f_or | (f_or | (x_or <= k))
    var cnf_or = f_or.to_clauses(negate=False)
    assert_equal(len(cnf_or), 1)
    assert_equal(len(cnf_or[0]), 29)

    # 3. `api.mojo`: `Function("neg", ctx)` / `Function("exp", ctx)` / `ctx.func("neg", x)` NEVER alias built-ins!
    var ctx_fn = Context()
    var x_fn = Real("x", ctx_fn)
    var f_neg = Function("neg", ctx_fn)
    var f_exp = Function("exp", ctx_fn)
    var res_neg = prove(Eq(f_neg(x_fn), -x_fn), config=ProverConfig(max_given=30, use_preflight_refute=False)).get[0]().value.copy()
    assert_false(res_neg.is_proved())
    var res_exp = prove(f_exp(x_fn) > 0, config=ProverConfig(max_given=30, use_preflight_refute=False)).get[0]().value.copy()
    assert_false(res_exp.is_proved())
    var res_func_neg = prove(Eq(ctx_fn.func("neg", x_fn), -x_fn), config=ProverConfig(max_given=30, use_preflight_refute=False)).get[0]().value.copy()
    assert_false(res_func_neg.is_proved())

    # 4. `tptp.mojo`: `__tptp_u_` escaping is cleanly unescaped in TSTP proofs and unrecognized-function warnings!
    var a_tp = TermArena()
    var p_tp = parse_tptp_conjecture(a_tp, "fof(c, conjecture, neg <= neg).")
    var pf_tp = MTProof()
    var r_tp = pf_tp.record(INF_ASSUME, p_tp[1][0].copy(), List[ProofId](), "goal")
    var tstp_txt = format_tstp_proof(a_tp, "c", pf_tp, r_tp)
    assert_true("neg" in tstp_txt)
    assert_false("__tptp_u_" in tstp_txt)

    var a_tw = TermArena()
    var p_tw = parse_tptp_conjecture(a_tw, "fof(c, conjecture, neg(1) <= neg(1)).")
    var warns_tw = _check_missing_includes(a_tw, p_tw[1], List[String]())
    var saw_neg_warn = False
    for wi in range(len(warns_tw)):
        assert_false("__tptp_u_" in warns_tw[wi])
        if "neg" in warns_tw[wi]:
            saw_neg_warn = True
    assert_true(saw_neg_warn)

    print("  [PASS] Round-14 Track Local: free-var Skolem, FM_OR DAG width, api Function/func escaping, TSTP/warn unescape")


def main() raises:
    print("=== MetiTarski Track A Faithfulness Tests ===")
    test_item2_kbo_and_atom_to_terms()
    test_item3_and_item9_arith()
    test_item6_waiting()
    test_item8_tptp_tstp_smt2()
    test_round2_skolem_definitional_cnf_and_transitive_includes()
    test_round2_arith_ground_policy_and_type_preds()
    test_round3_power_flags_split_goal_miniscoping_and_parsers()
    test_round4_rule_simplify_arith_and_include_warnings()
    test_round5_linear_order_taut_and_smt2_includes()
    test_round8_track_local_soundness()
    test_round9_track_local_soundness()
    test_round10_track_local_soundness()
    test_round11_track_local_soundness()
    test_round12_track_local_soundness()
    test_round13_track_local_soundness()
    test_round14_track_local_soundness()
    print("=== ALL TRACK A FAITHFULNESS TESTS PASSED ===")
