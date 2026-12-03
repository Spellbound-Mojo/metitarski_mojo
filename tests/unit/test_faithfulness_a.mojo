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
    TermArena, Literal, Clause, MTProof, NO_PROOF,
    SYM_ADD, SYM_MUL, SYM_DIV, SYM_NEG, SYM_POW, SYM_LE, SYM_EQ,
    SYM_EXP, SYM_LN, SYM_SIN, SYM_COS, SYM_ARCCOS, SYM_ARCSIN,
    SYM_SQRT, SYM_MIN, SYM_MAX, SYM_ABS,
    KBO_LESS, KBO_EQUAL, KBO_GREATER, KBO_INCOMPARABLE,
    kbo_compare, select_maximal_literals,
    simplify_literal_arith, simplify_clause_arith,
    product_split_clause, equals_split_clause, square_split_clause,
    parse_tptp_conjecture,
    Context, Real, sqrt, exp, prove,
)
from metitarski.clause import simplify_clause_eq_rules, expand_abbrevs_one_step
from metitarski.kbo import sym_weight, sym_subterm_coeff, sym_precedence
from metitarski.arith import lower_rfrac, spoly_to_term, _is_elem_prod, is_arith_tautology, LIT_KEEP, LIT_TRUE, LIT_FALSE
from metitarski.formula import (
    FNode, FM_LIT, FM_AND, FM_OR, FM_IFF, FM_FORALL,
    skolemize_and_cnf, split_goal_formula,
)
from metitarski.waiting import WaitingQueue, clause_priority_weight, DEFAULT_MAX_WEIGHT
from metitarski.tptp import (
    format_tstp_proof, parse_smt2_conjecture, format_smt2_clauses,
    parse_tptp_file, parse_smt2_file, _check_missing_includes,
)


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
    assert_equal(kbo_compare(a, t2, t1), KBO_GREATER)
    var t3 = a.mk_unary(SYM_EXP, t1)
    assert_equal(kbo_compare(a, t3, t2), KBO_GREATER)

    # 5. `atomToTerms`: `l = r` unpacked into `[l, r]` (doesn't get artificial `+5` weight over `<=`)
    # Compare `sin(x) = x` (terms: `[sin(x), x]`, max weight = 3500 + 500 = 4000)
    # vs `sin(x) <= 0` (term: `[sin(x) <= 0]`, weight = 5 + 4000 + 1 = 4006)
    var lit_eq = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, x), x))
    var lit_le = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), a.mk_int(0)))
    var sel = select_maximal_literals(a, [lit_eq, lit_le])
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
    var simp_q = simplify_literal_arith(a, lit_q)
    assert_equal(simp_q[0], LIT_KEEP)
    var q_str = a.format_term(simp_q[1].atom)
    assert_true("/" in q_str)

    # 3. `equals_split_clause` requires maximal literal & Skolem constant (`Active.sml:117,134`)
    var v_var = a.mk_var_named("V")
    var eq_no_sk = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_SIN, v_var), v_var))
    assert_equal(len(equals_split_clause(a, [eq_no_sk])), 0)

    # 4. Item 9 soundness: `sqrt(x) >= 0` WITHOUT `x >= 0` MUST NOT be falsely proved!
    var ctx = Context()
    var rx = Real("x", ctx)
    var r_unguarded = prove(sqrt(rx) >= 0)
    assert_false(r_unguarded.is_proved())
    # With `x >= 0`, it proves immediately!
    var r_guarded = prove(sqrt(rx) >= 0, assume=[rx >= 0])
    assert_true(r_guarded.is_proved())
    # `sqrt(x^2) >= 0` proves without extra hypothesis since `x^2 >= 0`!
    var r_sq = prove(sqrt(rx**2) >= 0)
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
    print("  [PASS] Item 6: WaitingQueue exact formula & default max_weight=2000.0")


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
    var res = prove(exp(x) >= 1 + x)
    assert_true(res.is_proved())
    var tstp = format_tstp_proof(ctx.arena(), "exp_lb", res.proof, res.proof_root)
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
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(real_s, x)))[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(True, a.mk_unary(real_s, x)))[0], LIT_FALSE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(rat_s, a.mk_frac(3, 2))))[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(int_s, a.mk_int(4))))[0], LIT_TRUE)
    assert_equal(simplify_literal_arith(a, Literal(False, a.mk_unary(int_s, a.mk_frac(3, 2))))[0], LIT_FALSE)
    assert_equal(simplify_literal_arith(a, Literal(True, a.mk_unary(int_s, a.mk_frac(3, 2))))[0], LIT_TRUE)

    # 2. `_simp_rel_zero` handles `t * r <= 0` and `t * r = 0` (`Poly.sml:463,487,512`)
    var prod_neg = a.mk_binary(SYM_MUL, a.mk_unary(SYM_SIN, x), a.mk_int(-2))
    var s_neg = simplify_literal_arith(a, Literal(False, a.mk_binary(SYM_LE, prod_neg, a.mk_int(0))))
    assert_equal(s_neg[0], LIT_KEEP)
    assert_equal(a.arg(s_neg[1].atom, 0), a.mk_int(0))
    assert_equal(a.arg(s_neg[1].atom, 1), a.mk_unary(SYM_SIN, x))

    # 3. Ground-only policy on non-ground comparisons (`Poly.sml:555-557`):
    #    simplifies each side independently without rearranging `X + 2 <= Y` to `X - Y + 2 <= 0`.
    var ng_lhs = a.mk_binary(SYM_ADD, vX, a.mk_binary(SYM_ADD, a.mk_int(1), a.mk_int(1)))
    var ng_rhs = a.mk_binary(SYM_ADD, vY, a.mk_int(0))
    var ng_lit = Literal(False, a.mk_binary(SYM_LE, ng_lhs, ng_rhs))
    var ng_res = simplify_literal_arith(a, ng_lit, ground_only=True)
    assert_equal(ng_res[0], LIT_KEEP)
    assert_equal(a.arg(ng_res[1].atom, 1), vY)

    # 4. `equals_split_clause(..., skip_piecewise=False)` splits `abs(x) = 1`
    var abs_eq = Literal(False, a.mk_binary(SYM_EQ, a.mk_unary(SYM_ABS, x), a.mk_int(1)))
    assert_equal(len(equals_split_clause(a, [abs_eq], skip_piecewise=True)), 0)
    assert_equal(len(equals_split_clause(a, [abs_eq], skip_piecewise=False)), 2)

    # 5. `Literal.is_algebraic(a, ground_only=False)` & `select_maximal_literals(..., ground_only=False)`
    var ng_alg = Literal(False, a.mk_binary(SYM_LE, vX, a.mk_int(0)))
    assert_false(ng_alg.is_algebraic(a, ground_only=True))
    assert_true(ng_alg.is_algebraic(a, ground_only=False))
    var ng_sf = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), a.mk_int(0)))
    var sel_ng = select_maximal_literals(a, [ng_alg, ng_sf], ground_only=False)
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
    var sres = simplify_literal_arith(a3, plit)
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
    var sq_out = square_split_clause(a1, [l_exp_sq, l_sin_sq], only_maximal=False)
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
    var s_neg_le = simplify_literal_arith(a1, neg_le, ground_only=True)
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
    print("=== ALL TRACK A FAITHFULNESS TESTS PASSED ===")
