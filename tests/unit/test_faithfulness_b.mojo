"""Track B faithfulness unit tests.

Covers:
  - Item 1: Soft SOS, paramodulation post-subst ordering + single-path replacement, eager recursive
            factoring, splitting largestLiterals/Skolem checks, split-left direct execution,
            negated left-split indexing, uniform step distance, maxRunOutsideSOS, in-place maxalg=1001 retry
  - Item 4: SplitStack odd/even left/right frames, enterRight, branchCondense, rightCollapse,
            unforced_backtrack, cross-level deleted clause restoration, default max_split_depth=100
  - Item 5: RewriteSet inter-reduction, backward demodulation of active, unordered rewrite rules,
            general LHS, in-clause mkNeqConvs, UnitStore equality symmetry, complete forward subsumption
  - Item 7: Post-hoc unsat-core minimization, faithful conditional pi bounds, quick_alg_simp + timeouts
  - Item 9: ProverConfig toggles & full MT-G6 reconstruct_recipe verification
"""

from std.testing import assert_true, assert_false, assert_equal, TestSuite
from apn_mojo import Integer, Rational
from polynomials import QQ, Budget, NoContext, DensePoly, isolate_real_roots
from metitarski import (
    TermArena, Literal, Clause, ProofId, MTProof, NO_PROOF,
    prove_result_status, prove_result_proof, prove_result_proof_root,
    INF_ASSUME, INF_EQUALITY, INF_SUBST, INF_DECISION, INF_CASE_SPLIT, INF_RESOLVE, INF_SPLIT,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_DIV, SYM_POW, SYM_LE, SYM_EQ, SYM_SIN, SYM_EXP, SYM_ABS, SYM_PI,
    RCFEngine, RCF_SAT, RCF_UNSAT, RCF_UNKNOWN,
    RewriteSet, UnitStore,
    SplitStack, simplify_clause_arith,
    Prover, ProverConfig, AxiomDef, parse_tptp_conjecture,
    STATUS_PROVED, STATUS_EXHAUSTED, STATUS_COUNTEREXAMPLE,
)
from metitarski.smt2 import parse_smt2_conjecture
from metitarski.univar_cad import (
    check_univar_poly_unsat_on_box, decide_univariate_rcf, _compact_rat_in_iv,
    CAD_SAT, CAD_UNSAT,
)
from metitarski.refute import preflight_refute
from metitarski.clause import clause_subsumes, simplify_clause_eq_rules
from metitarski.arith import simplify_literal_arith, is_arith_tautology
from metitarski.poly import term_compare, kbo_or_term_gt
from metitarski.term import SYM_SINH, SYM_COSH, SYM_TANH, SYM_COS
from metitarski.split_stack import RestoredClause, labels_contains, empty_labels_better
from metitarski.rewrite import rewrite_neq_convs_one_step, _term_contains_sym
from metitarski.waiting import WaitingQueue, DEFAULT_MAX_WEIGHT, clause_priority_weight
from metitarski.univar_cad import _f64_iv_mul, _f64_iv_pow, bap_multivar_icp, CAD_UNKNOWN
from metitarski.net import LiteralNet
from metitarski.inference import _DerivedClause, collect_reflexivity_resolve
from metitarski_judgment import reconstruct_recipe


def test_config_defaults_and_soft_sos() raises:
    """Items 1.1, 4.4, 9: Verify Original-faithful defaults and soft vs hard SOS behavior."""
    var cfg = ProverConfig()
    assert_false(cfg.use_sos)
    assert_equal(cfg.max_split_depth, 100)
    assert_equal(cfg.max_run_outside_sos, 150)
    assert_true(cfg.rerun_high_max_alg)
    assert_true(cfg.quick_alg_simp)
    assert_true(cfg.use_quotient_zero_split)
    assert_true(cfg.use_sturm_deduce)
    assert_true(cfg.use_preflight_refute)

    # Two non-SOS axioms `p(a)` and `~p(a)` + unrelated SOS goal `q(a)`:
    # With soft SOS (`use_sos=False`), prover derives contradiction between the non-SOS axioms;
    # with hard SOS (`use_sos=True`), non-SOS x non-SOS resolution is blocked!
    var a1 = TermArena()
    var sym_p = a1.intern_sym("pred_p")
    var sym_q = a1.intern_sym("pred_q")
    var sk_a = a1.fresh_skolem("a")
    var p_a = Literal(False, a1.mk_unary(sym_p, sk_a))
    var not_p_a = Literal(True, a1.mk_unary(sym_p, sk_a))
    var q_a = Literal(False, a1.mk_unary(sym_q, sk_a))
    var extra: List[AxiomDef] = [
        AxiomDef("ax_pos", [p_a]),
        AxiomDef("ax_neg", [not_p_a]),
    ]
    var pr_soft = Prover(ProverConfig(max_given=50, use_sos=False, use_preflight_refute=False))
    var r_soft = pr_soft.prove(a1, [[q_a]], use_auto_axioms=False, extra_axioms=extra).get[0]().value.copy()
    assert_true(r_soft.is_proved())
    var rec = reconstruct_recipe(a1, [[q_a]], prove_result_proof(r_soft).value(), prove_result_proof_root(r_soft), extra_axioms=extra)
    assert_true(rec.verified)

    # With hard SOS (`use_sos=True`) and 4 non-unit non-SOS axioms (unsatisfiable 2-SAT, no units):
    # `p(a) | r(a)`, `~p(a) | r(a)`, `p(a) | ~r(a)`, `~p(a) | ~r(a)`:
    var a2 = TermArena()
    var p2 = a2.intern_sym("pred_p")
    var r2 = a2.intern_sym("pred_r")
    var q2 = a2.intern_sym("pred_q")
    var sa2 = a2.fresh_skolem("a")
    var ax1 = AxiomDef("ax1", [Literal(False, a2.mk_unary(p2, sa2)), Literal(False, a2.mk_unary(r2, sa2))])
    var ax2 = AxiomDef("ax2", [Literal(True, a2.mk_unary(p2, sa2)), Literal(False, a2.mk_unary(r2, sa2))])
    var ax3 = AxiomDef("ax3", [Literal(False, a2.mk_unary(p2, sa2)), Literal(True, a2.mk_unary(r2, sa2))])
    var ax4 = AxiomDef("ax4", [Literal(True, a2.mk_unary(p2, sa2)), Literal(True, a2.mk_unary(r2, sa2))])
    var extra2: List[AxiomDef] = [ax1^, ax2^, ax3^, ax4^]
    var goal2: List[List[Literal]] = [[Literal(False, a2.mk_unary(q2, sa2))]]
    var pr_hard = Prover(ProverConfig(max_given=50, use_sos=True, use_preflight_refute=False, rerun_high_max_alg=False))
    var r_hard = pr_hard.prove(a2, goal2, use_auto_axioms=False, extra_axioms=extra2).get[0]().value.copy()
    assert_false(r_hard.is_proved())

    var pr_soft2 = Prover(ProverConfig(max_given=50, use_sos=False, use_preflight_refute=False))
    var r_soft2 = pr_soft2.prove(a2, goal2, use_auto_axioms=False, extra_axioms=extra2).get[0]().value.copy()
    assert_true(r_soft2.is_proved())
    print("  [PASS] Soft SOS vs hard SOS + ProverConfig defaults verified")


def test_paramod_single_path_and_post_subst_ordering() raises:
    """Item 1.2: Single-path paramodulation replacement and post-substitution ordering checks."""
    var a = TermArena()
    var fn_f = a.intern_sym("f")
    var sk_a = a.fresh_skolem("a")
    var sk_b = a.fresh_skolem("b")
    var fa = a.mk_unary(fn_f, sk_a)
    var fb = a.mk_unary(fn_f, sk_b)
    var sum_fa = a.mk_binary(SYM_ADD, fa, fa)
    var atom = a.mk_binary(SYM_LE, sum_fa, a.mk_int(0))

    # `collect_nonvar_paths` must emit DISTINCT paths for both occurrences of `f(a)`!
    var paths = a.collect_nonvar_paths(atom)
    var fa_paths = List[List[Int]]()
    for i in range(len(paths)):
        if paths[i][1] == fa:
            fa_paths.append(paths[i][0].copy())
    assert_equal(len(fa_paths), 2)

    # Replacing at path 0 replaces ONLY the first `f(a)`, yielding `f(b) + f(a) <= 0`!
    var r0 = a.replace_at_path(atom, fa_paths[0], fb)
    var r1 = a.replace_at_path(atom, fa_paths[1], fb)
    var exp0 = a.mk_binary(SYM_LE, a.mk_binary(SYM_ADD, fb, fa), a.mk_int(0))
    var exp1 = a.mk_binary(SYM_LE, a.mk_binary(SYM_ADD, fa, fb), a.mk_int(0))
    assert_equal(r0, exp0)
    assert_equal(r1, exp1)
    assert_true(r0 != r1)

    # End-to-end paramodulation with conditional equation `p(a) | f(a) = 2` into `f(a) + f(a) <= 3` + `~p(a)` -> UNSAT!
    var a2 = TermArena()
    var sym_f = a2.intern_sym("myf")
    var sym_p = a2.intern_sym("myp")
    var sk = a2.fresh_skolem("s")
    var fs = a2.mk_unary(sym_f, sk)
    var c1: List[Literal] = [
        Literal(False, a2.mk_unary(sym_p, sk)),
        Literal(False, a2.mk_binary(SYM_EQ, fs, a2.mk_int(2))),
    ]
    var c2: List[Literal] = [Literal(True, a2.mk_unary(sym_p, sk))]
    var c3: List[Literal] = [Literal(False, a2.mk_binary(SYM_LE, a2.mk_binary(SYM_ADD, fs, fs), a2.mk_int(3)))]
    var goals: List[List[Literal]] = [c1^, c2^, c3^]
    var pr = Prover(ProverConfig(max_given=50, use_preflight_refute=False))
    var res = pr.prove(a2, goals, use_auto_axioms=False).get[0]().value.copy()
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a2, goals, prove_result_proof(res).value(), prove_result_proof_root(res))
    assert_true(rec.verified)
    print("  [PASS] Single-path paramodulation & post-subst ordering verified")


def test_eager_recursive_factoring() raises:
    """Item 1.3: Eager recursive factoring on `largestLiterals` with verified single-step INF_SUBST."""
    var a = TermArena()
    var sym_p = a.intern_sym("pred_p")
    var vx = a.mk_var(0)
    var vy = a.mk_var(1)
    var sk_a = a.fresh_skolem("a")
    # 3-literal clause `p(X) | p(Y) | p(a)` + `~p(a)` -> factors recursively to `p(a)` and refutes!
    var c1: List[Literal] = [
        Literal(False, a.mk_unary(sym_p, vx)),
        Literal(False, a.mk_unary(sym_p, vy)),
        Literal(False, a.mk_unary(sym_p, sk_a)),
    ]
    var c2: List[Literal] = [Literal(True, a.mk_unary(sym_p, sk_a))]
    var goals: List[List[Literal]] = [c1^, c2^]
    var pr = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var res = pr.prove(a, goals, use_auto_axioms=False).get[0]().value.copy()
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a, goals, prove_result_proof(res).value(), prove_result_proof_root(res))
    assert_true(rec.verified)
    print("  [PASS] Eager recursive factoring + INF_SUBST reconstruction verified")


def test_split_stack_right_frames_condense_collapse_and_unforced() raises:
    """Item 4: Odd/even left/right frames, enterRight, branchCondense, rightCollapse,
    unforcedBacktrack, and cross-level deleted-clause restoration.
    """
    var a = TermArena()
    var sym_p = a.intern_sym("p")
    var la = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("a")))
    var lb = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("b")))
    var lc = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("c")))
    var ld = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("d")))
    var le = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("e")))
    var lf = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("f")))
    var lg = Literal(False, a.mk_unary(sym_p, a.fresh_skolem("g")))

    var ss = SplitStack()
    assert_equal(ss.max_depth, 100)

    # Push 3 left frames: odd levels 1, 3, 5.
    var p1 = ss.push_split(la, [lb], [la, lb], List[Int32](), 10, 2.5, True)
    var p2 = ss.push_split(lc, [ld], [lc, ld], List[Int32](), 20, 2.5, True)
    var p3 = ss.push_split(le, [lf], [le, lf], List[Int32](), 30, 2.5, True)
    assert_equal(Int(p1[0]), 1)
    assert_equal(Int(p2[0]), 3)
    assert_equal(Int(p3[0]), 5)
    assert_equal(ss.depth(), 3)

    # Record a level-0 clause deleted under split level 3 (should restore when level 3 is condensed!).
    var del_lbls3: List[Int32] = [3]
    ss.save_deleted_clause(del_lbls3, RestoredClause([lg], List[Int32](), 99, 2.5, True))

    # Close left frame 5 with `empty_labels = [1, 5]` (does NOT depend on level 3!):
    # -> `enterRight` replaces frame 5 with even right frame 6,
    # -> `branchCondense` prunes non-contributing left frame 3 and restores BOTH `P2` and `lg`!
    var bt1 = ss.handle_empty_clause([1, 5], 100)
    assert_false(bt1.globally_proved)
    assert_equal(ss.total_condenses, 1)
    assert_equal(ss.depth(), 2)  # [frame 1 (left), frame 6 (right)]
    assert_equal(Int(ss.frames[0].level), 1)
    assert_false(ss.frames[0].is_right)
    assert_equal(Int(ss.frames[1].level), 6)
    assert_true(ss.frames[1].is_right)
    # `learn_labels` is [1] (no 6!), `new_labels` is [1, 6].
    assert_true(labels_contains(bt1.learn_labels, 1))
    assert_false(labels_contains(bt1.learn_labels, 6))
    assert_true(labels_contains(bt1.new_labels, 1))
    assert_true(labels_contains(bt1.new_labels, 6))
    # Both `P2` (pid 20) and cross-level deleted `lg` (pid 99) must be restored!
    var found_p2 = False
    var found_lg = False
    for i in range(len(bt1.restored_parents)):
        if bt1.restored_parents[i].proof_id == 20:
            found_p2 = True
        if bt1.restored_parents[i].proof_id == 99:
            found_lg = True
    assert_true(found_p2)
    assert_true(found_lg)

    # Close right frame 6 with `[1, 6]`:
    # -> `rightCollapse` closes right frame 6, continues unwinding to left frame 1 -> enters right frame 2!
    var bt2 = ss.handle_empty_clause([1, 6], 101)
    assert_false(bt2.globally_proved)
    assert_equal(ss.total_right_collapses, 1)
    assert_equal(ss.depth(), 1)
    assert_equal(Int(ss.frames[0].level), 2)
    assert_true(ss.frames[0].is_right)
    assert_equal(len(bt2.learn_labels), 0)  # `~la` learned at level 0!
    assert_true(labels_contains(bt2.new_labels, 2))

    # Close right frame 2 with `[2]` -> `rightCollapse` unwinds to global UNSAT!
    var bt3 = ss.handle_empty_clause([2], 102)
    assert_true(bt3.globally_proved)
    assert_equal(ss.total_right_collapses, 2)
    assert_equal(ss.depth(), 0)

    # Test `unforced_backtrack` + cross-level deleted restoration.
    var ss2 = SplitStack()
    var q1 = ss2.push_split(la, [lb], [la, lb], List[Int32](), 50, 2.5, True)
    ss2.save_deleted_clause([q1[0]], RestoredClause([lg], List[Int32](), 77, 2.5, True))
    var ubt = ss2.unforced_backtrack()
    assert_true(ubt.did_backtrack)
    assert_equal(ss2.depth(), 0)
    assert_equal(Int(ubt.popped_parent_proof_id), 50)
    var got_parent = False
    var got_del = False
    for i in range(len(ubt.restored_clauses)):
        if ubt.restored_clauses[i].proof_id == 50:
            got_parent = True
        if ubt.restored_clauses[i].proof_id == 77:
            got_del = True
    assert_true(got_parent)
    assert_true(got_del)
    print("  [PASS] SplitStack right frames, branchCondense, rightCollapse, unforcedBacktrack & cross-level restore verified")


def test_rewrite_inter_reduce_unordered_neq_convs_and_unit_sym() raises:
    """Item 5: RewriteSet inter-reduction, unordered rules, mkNeqConvs, UnitStore symmetry, backward demod."""
    # 1. RewriteSet inter-reduction (`reduce_rules`): `z_a = y_b` reduced by `y_b = a_c` -> `z_a = a_c`.
    var a = TermArena()
    var sk_a = a.fresh_skolem("z_a")
    var sk_b = a.fresh_skolem("y_b")
    var sk_c = a.fresh_skolem("a_c")
    var eq_ab = Literal(False, a.mk_binary(SYM_EQ, sk_a, sk_b))
    var eq_bc = Literal(False, a.mk_binary(SYM_EQ, sk_b, sk_c))
    var proof = MTProof()
    var pid1 = proof.record(INF_ASSUME, [eq_ab], List[ProofId](), "g1")
    var pid2 = proof.record(INF_ASSUME, [eq_bc], List[ProofId](), "g2")
    var rw = RewriteSet()
    assert_true(rw.add_unit_eq(a, eq_ab, pid1, List[Int32]()).get[0]().value.copy())
    assert_true(rw.add_unit_eq(a, eq_bc, pid2, List[Int32]()).get[0]().value.copy())
    var changed = rw.reduce_rules(a, proof).get[0]().value.copy()
    assert_true(len(changed) >= 1)
    # After inter-reduction, `z_a` should rewrite directly to `a_c` in ONE step!
    var step = rw.rewrite_one_step(a, [Literal(False, a.mk_binary(SYM_LE, sk_a, a.mk_int(0)))], List[Int32](), NO_PROOF).get[0]().value.copy()
    assert_true(Bool(step))
    assert_equal(step.value()[0][0].atom, a.mk_binary(SYM_LE, sk_c, a.mk_int(0)))

    # 2. Unordered rewrite rule (`f(X, a) = f(a, X)`): KBO-incomparable, checked dynamically!
    var a2 = TermArena()
    var fn_h = a2.intern_sym("h")
    var vx = a2.mk_var(0)
    var ca = a2.fresh_skolem("a_lo")
    var cb = a2.fresh_skolem("z_hi")
    var h_xa = a2.mk_binary(fn_h, vx, ca)
    var h_ax = a2.mk_binary(fn_h, ca, vx)
    var eq_unord = Literal(False, a2.mk_binary(SYM_EQ, h_xa, h_ax))
    var rw2 = RewriteSet()
    assert_true(rw2.add_unit_eq(a2, eq_unord, 1, List[Int32]()).get[0]().value.copy())
    # `h(z_hi, a_lo) > h(a_lo, z_hi)` in KBO -> rewrites!
    var h_ba = a2.mk_binary(fn_h, cb, ca)
    var h_ab = a2.mk_binary(fn_h, ca, cb)
    var st_ba = rw2.rewrite_one_step(a2, [Literal(False, a2.mk_binary(SYM_LE, h_ba, a2.mk_int(0)))], List[Int32](), NO_PROOF).get[0]().value.copy()
    assert_true(Bool(st_ba))
    assert_equal(st_ba.value()[0][0].atom, a2.mk_binary(SYM_LE, h_ab, a2.mk_int(0)))
    # Reverse `h(a_lo, z_hi)` MUST NOT rewrite back to `h(z_hi, a_lo)` (KBO termination)!
    var st_ab = rw2.rewrite_one_step(a2, [Literal(False, a2.mk_binary(SYM_LE, h_ab, a2.mk_int(0)))], List[Int32](), NO_PROOF).get[0]().value.copy()
    assert_false(Bool(st_ab))

    # 3. In-clause `mk_neq_convs`: `~(a = 1) | 2 <= a` -> `~(a = 1) | 2 <= 1`.
    var a3 = TermArena()
    var s3 = a3.fresh_skolem("x")
    var f3 = a3.intern_sym("g")
    var gs3 = a3.mk_unary(f3, s3)
    var neq_l = Literal(True, a3.mk_binary(SYM_EQ, gs3, a3.mk_int(1)))
    var sib_l = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(2), gs3))
    var nstep = rewrite_neq_convs_one_step(a3, [neq_l, sib_l]).get[0]().value.copy()
    assert_true(Bool(nstep))
    assert_equal(nstep.value()[1].atom, a3.mk_binary(SYM_LE, a3.mk_int(2), a3.mk_int(1)))
    # End-to-end prover + `reconstruct_recipe` with `neq_conv`!
    var goals3: List[List[Literal]] = [
        [neq_l, sib_l],
        [Literal(False, a3.mk_binary(SYM_EQ, gs3, a3.mk_int(1)))],
    ]
    var pr3 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r3 = pr3.prove(a3, goals3, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r3.is_proved())
    var rec3 = reconstruct_recipe(a3, goals3, prove_result_proof(r3).value(), prove_result_proof_root(r3))
    assert_true(rec3.verified)

    # 4. `UnitStore` equality symmetry (`a = b` subsumes `b = a` and falsifies `~(b = a)`).
    var a4 = TermArena()
    var u1 = a4.fresh_skolem("u1")
    var u2 = a4.fresh_skolem("u2")
    var us = UnitStore()
    var empty_lbl = List[Int32]()
    us.add(a4, Literal(False, a4.mk_binary(SYM_EQ, u1, u2)), 1, empty_lbl)
    var sub_chk = us.check_literal(a4, Literal(False, a4.mk_binary(SYM_EQ, u2, u1)), empty_lbl)
    var del_chk = us.check_literal(a4, Literal(True, a4.mk_binary(SYM_EQ, u2, u1)), empty_lbl)
    assert_equal(Int(sub_chk[0]), 1)
    assert_equal(Int(del_chk[0]), 2)
    # End-to-end symmetric equality contradiction + reconstruction!
    var goals4: List[List[Literal]] = [
        [Literal(False, a4.mk_binary(SYM_EQ, u1, u2))],
        [Literal(True, a4.mk_binary(SYM_EQ, u2, u1))],
    ]
    var pr4 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r4 = pr4.prove(a4, goals4, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r4.is_proved())
    var rec4 = reconstruct_recipe(a4, goals4, prove_result_proof(r4).value(), prove_result_proof_root(r4))
    assert_true(rec4.verified)
    print("  [PASS] RewriteSet inter-reduction, unordered rules, mkNeqConvs & UnitStore symmetry verified")


def test_posthoc_minimization_and_faithful_pi_bounds() raises:
    """Item 7: Post-hoc unsat-core minimization and faithful conditional `pi` bounds."""
    # 1. Post-hoc minimization: `optimize_proof=False` does 0 minimization; `optimize_proof=True` minimizes post-hoc!
    var a1 = TermArena()
    var x = a1.fresh_skolem("x")
    var goals: List[List[Literal]] = [
        [Literal(False, a1.mk_binary(SYM_LE, a1.mk_int(0), x))],     # redundant
        [Literal(False, a1.mk_binary(SYM_LE, x, a1.mk_int(100)))],   # redundant
        [Literal(False, a1.mk_binary(SYM_LE, x, a1.mk_int(2)))],     # needed
        [Literal(True, a1.mk_binary(SYM_LE, x, a1.mk_int(5)))],      # needed (x > 5)
    ]
    var pr_noopt = Prover(ProverConfig(max_given=30, optimize_proof=False, use_preflight_refute=False))
    var r_noopt = pr_noopt.prove(a1, goals, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r_noopt.is_proved())
    assert_equal(r_noopt.rcf_stats.min_ns, 0)
    assert_equal(len(prove_result_proof(r_noopt).value().steps[Int(prove_result_proof_root(r_noopt))].parents), 4)

    var pr_opt = Prover(ProverConfig(max_given=30, optimize_proof=True, use_preflight_refute=False))
    var r_opt = pr_opt.prove(a1, goals, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r_opt.is_proved())
    assert_true(len(prove_result_proof(r_opt).value().steps[Int(prove_result_proof_root(r_opt))].parents) == 2)
    var rec = reconstruct_recipe(a1, goals, prove_result_proof(r_opt).value(), prove_result_proof_root(r_opt))
    assert_true(rec.verified)

    # 2. Sound `pi` bounds: built-in `(3.1415926, 3.1415927)` is ALWAYS intersected with user `pi` bounds!
    var a2 = TermArena()
    var pi_t = a2.mk_const(SYM_PI)
    var rcf = RCFEngine()
    var lo_bad = Literal(False, a2.mk_binary(SYM_LE, a2.mk_frac(313, 100), pi_t))  # 3.13 <= pi
    var hi_bad = Literal(False, a2.mk_binary(SYM_LE, pi_t, a2.mk_frac(314, 100)))  # pi <= 3.14 (contradicts pi!)
    assert_equal(rcf.check_sat(a2, [[lo_bad], [hi_bad]]), RCF_UNSAT)
    var lo_ok = Literal(False, a2.mk_binary(SYM_LE, a2.mk_frac(314, 100), pi_t))   # 3.14 <= pi
    var hi_ok = Literal(False, a2.mk_binary(SYM_LE, pi_t, a2.mk_frac(315, 100)))   # pi <= 3.15
    assert_equal(rcf.check_sat(a2, [[lo_ok], [hi_ok]]), RCF_SAT)

    # Without any explicit `pi` inequality, fallback `(3.1415926, 3.1415927)` IS injected:
    var sx = a2.fresh_skolem("x")
    var x_le_pi = Literal(False, a2.mk_binary(SYM_LE, sx, pi_t))
    var four_le_x = Literal(False, a2.mk_binary(SYM_LE, a2.mk_int(4), sx))
    assert_equal(rcf.check_sat(a2, [[x_le_pi], [four_le_x]]), RCF_UNSAT)
    print("  [PASS] Post-hoc unsat-core minimization & faithful conditional pi bounds verified")


def test_inplace_maxalg_1001_retry() raises:
    """Item 1.6: In-place `maxalg = 1001` retry recovers a proof when initial `max_alg_clause_syms` is too small."""
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var y = a.fresh_skolem("y")
    # Build a ground algebraic contradiction whose clauses have symbol count > 6 so initial `max_alg_clause_syms=4` skips them,
    # while `rerun_high_max_alg=True` retries in-place with `maxalg = 1001` and proves it!
    var xpy = a.mk_binary(SYM_ADD, x, y)
    var x2 = a.mk_binary(SYM_POW, x, a.mk_int(2))
    var y2 = a.mk_binary(SYM_POW, y, a.mk_int(2))
    var sum_sq = a.mk_binary(SYM_ADD, x2, y2)
    var c1: List[Literal] = [Literal(False, a.mk_binary(SYM_LE, a.mk_binary(SYM_ADD, sum_sq, a.mk_int(1)), a.mk_int(0)))]
    var c2: List[Literal] = [Literal(False, a.mk_binary(SYM_LE, xpy, a.mk_int(10)))]
    var goals: List[List[Literal]] = [c1^, c2^]
    var pr = Prover(
        ProverConfig(
            max_given=50,
            max_alg_clause_syms=4,
            rerun_high_max_alg=True,
            use_preflight_refute=False,
        )
    )
    var res = pr.prove(a, goals, use_auto_axioms=False).get[0]().value.copy()
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a, goals, prove_result_proof(res).value(), prove_result_proof_root(res))
    assert_true(rec.verified)
    print("  [PASS] In-place maxalg=1001 retry + proof reconstruction verified")


def test_round2_right_collapse_proof_and_reconstruct() raises:
    """Round-2 #6: Explicit 2-parent `right_collapse` proof node connects both left & right
    refutations into the extracted proof cone and passes `reconstruct_recipe`.
    """
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var l1 = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_EXP, x), a.mk_int(0)))
    var r1 = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_EXP, a.mk_binary(SYM_ADD, x, a.mk_int(1))), a.mk_int(0)))

    var proof = MTProof()
    var p_root = proof.record(INF_ASSUME, [l1, r1], List[ProofId](), "goal_0")
    var p_left_emp = proof.record(INF_DECISION, List[Literal](), [p_root], "left_emp")
    var p_right_emp = proof.record(INF_DECISION, List[Literal](), [p_root], "right_emp")

    var ss = SplitStack(max_depth=10)
    var s1 = ss.push_split(l1, [r1], [l1, r1], List[Int32](), p_root, 1.0, True)
    var bt1 = ss.handle_empty_clause(s1[1], p_left_emp, proof)
    assert_false(bt1.globally_proved)
    assert_equal(bt1.merged_empty_pid, p_left_emp)

    var bt2 = ss.handle_empty_clause(bt1.new_labels, p_right_emp, proof)
    assert_true(bt2.globally_proved)
    assert_true(bt2.merged_empty_pid != p_right_emp)
    ref merge_step = proof.steps[Int(bt2.merged_empty_pid)]
    assert_equal(merge_step.rule, INF_CASE_SPLIT)
    assert_equal(merge_step.note, "right_collapse")
    assert_equal(len(merge_step.conclusion), 0)
    assert_equal(len(merge_step.parents), 2)
    assert_equal(merge_step.parents[0], p_left_emp)
    assert_equal(merge_step.parents[1], p_right_emp)

    # End-to-end prover split proof reconstruction with `right_collapse`:
    var a2 = TermArena()
    var parsed = parse_tptp_conjecture(
        a2,
        "fof(split_rc, conjecture, ! [X] : ((X <= -1 | 1 <= X) => exp(abs(X)) >= 2)).",
    )
    var pr = Prover(ProverConfig(max_given=200, use_preflight_refute=False))
    var res = pr.prove(a2, parsed[1]).get[0]().value.copy()
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a2, parsed[1], prove_result_proof(res).value(), prove_result_proof_root(res))
    assert_true(rec.verified)
    print("  [PASS] Round-2 #6: Explicit right_collapse proof node & reconstruct_recipe verified")


def test_round2_prover_faithful_preset_weight_and_refl() raises:
    """Round-2 #4, #7, #9, #13: `ProverConfig.max_weight`, `ProverConfig.faithful()`,
    post-substitution maximality in `collect_reflexivity_resolve`, and `outside_limit_hit` recovery.
    """
    # 1. Default max_weight = 2000.0 wired into WaitingQueue + `ProverConfig.faithful()` preset:
    var cfg_def = ProverConfig()
    assert_equal(cfg_def.max_weight, DEFAULT_MAX_WEIGHT)
    var pr_def = Prover(cfg_def)
    assert_equal(pr_def.waiting.max_weight, DEFAULT_MAX_WEIGHT)

    var cfg_f = ProverConfig.faithful(max_given=200)
    assert_false(cfg_f.quick_alg_simp)
    assert_false(cfg_f.use_quotient_zero_split)
    assert_false(cfg_f.use_sturm_deduce)
    assert_false(cfg_f.use_preflight_refute)
    assert_true(cfg_f.faithful_nonground_arith)
    assert_false(cfg_f.skip_piecewise_eq_split)
    assert_equal(cfg_f.max_weight, DEFAULT_MAX_WEIGHT)

    var a = TermArena()
    var p = parse_tptp_conjecture(a, "fof(exp_f, conjecture, ! [X] : (exp(X) >= 1 + X)).")
    var pr_f = Prover(cfg_f)
    var res_f = pr_f.prove(a, p[1]).get[0]().value.copy()
    assert_true(res_f.is_proved())
    var rec_f = reconstruct_recipe(a, p[1], prove_result_proof(res_f).value(), prove_result_proof_root(res_f))
    assert_true(rec_f.verified)

    # 2. Post-substitution maximality in `collect_reflexivity_resolve`:
    #    Clause: `~(X = sin(Y)) | sin(X) <= 0`. Pre-subst, `X` and `sin(Y)` are KBO-incomparable
    #    with `sin(X) <= 0` so both literals are maximal; after unifying `X -> sin(Y)`,
    #    `sin(sin(Y)) <= 0` strictly KBO-dominates `~(sin(Y) = sin(Y))`, so refl_resolve MUST NOT fire!
    var a2 = TermArena()
    var vX = a2.mk_var_named("X")
    var vY = a2.mk_var_named("Y")
    var sin_y = a2.mk_unary(SYM_SIN, vY)
    var sin_x = a2.mk_unary(SYM_SIN, vX)
    var neq_lit = Literal(True, a2.mk_binary(SYM_EQ, vX, sin_y))
    var sin_lit = Literal(False, a2.mk_binary(SYM_LE, sin_x, a2.mk_int(0)))
    var pr2 = Prover(ProverConfig(use_preflight_refute=False))
    var cl2 = Clause(0, [neq_lit, sin_lit], List[Int32](), True, 1.0, ProofId(0), "refl_test")
    var refl_out = List[_DerivedClause]()
    assert_true(collect_reflexivity_resolve(a2, cl2, pr2.ground_only, refl_out).is_ok())
    assert_equal(len(refl_out), 0)

    # 3. Verify `outside_limit_hit` skips `unforced_backtrack` and preserves `waiting.max_weight`:
    var pr3 = Prover(ProverConfig(max_given=10, use_preflight_refute=False))
    var x = a2.fresh_skolem("x")
    var s_l1 = Literal(False, a2.mk_binary(SYM_LE, a2.mk_unary(SYM_SIN, x), a2.mk_int(0)))
    var s_r1 = Literal(False, a2.mk_binary(SYM_LE, a2.mk_unary(SYM_EXP, x), a2.mk_int(1)))
    _ = pr3.splits.push_split(s_l1, [s_r1], [s_l1, s_r1], List[Int32](), ProofId(0), 1.0, True)
    var last_unk = 0
    var out_sos = 200
    var rec_hit = pr3._try_waiting_empty_recovery(a2, True, last_unk, out_sos).get[0]().value.copy()
    # `outside_limit_hit=True` skips `unforced_backtrack`, proceeds to `maxalg=1001` retry (resetting stack),
    # and MUST preserve `waiting.max_weight == DEFAULT_MAX_WEIGHT` (NOT zeroing it)!
    assert_equal(pr3.splits.total_unforced_backtracks, 0)
    assert_equal(pr3.waiting.max_weight, DEFAULT_MAX_WEIGHT)
    _ = rec_hit^
    print("  [PASS] Round-2 #4, #7, #9, #13: Faithful preset, max_weight, outside_limit_hit recovery verified")


def test_round3_nonground_rcf_eq_net_factor_only_shortest_label_and_abs() raises:
    """Round-3 #2, #3, #4, #6, #7-abs faithfulness verification.

    - #2: Non-ground RCF algebraic literal deletion, subsumption, and reconstruct_recipe support
    - #3: Equality literals skipped from binary resolution LiteralNet (`Active.sml:893, 1042`)
    - #4: Simplified popped given clause re-queues via `Active.factorOnly` (`Resolution.sml:411-431`)
    - #6: `_admit_step_derived` picks shortest-label empty clause across a batch (`Waiting.sml:241-266`)
    - #7: `_is_special_split_lit` excludes `abs` alone (`Active.sml:323-331`)
    """
    # 1. Item #2: Non-ground RCF literal deletion + algebraic subsumption + `reconstruct_recipe`!
    var a1 = TermArena()
    var rcf = RCFEngine()
    var empty_alg = List[List[Literal]]()
    var vX = a1.mk_var_named("X")
    var x2_p1 = a1.mk_binary(SYM_ADD, a1.mk_binary(SYM_POW, vX, a1.mk_int(2)), a1.mk_int(1))
    var false_ng = Literal(False, a1.mk_binary(SYM_LE, x2_p1, a1.mk_int(0)))  # X^2 + 1 <= 0 (always false!)
    var true_ng = Literal(False, a1.mk_binary(SYM_LE, a1.mk_int(0), a1.mk_binary(SYM_POW, vX, a1.mk_int(2))))  # 0 <= X^2 (always true!)
    var sin_x = Literal(False, a1.mk_binary(SYM_LE, a1.mk_unary(SYM_SIN, vX), a1.mk_int(0)))
    var ng_lits: List[Literal] = [false_ng, sin_x]
    # With `ground_only=True`: unchanged. With `ground_only=False`: `X^2 + 1 <= 0` deleted!
    var del_g = rcf.algebraic_literal_deletion_ex(a1, ng_lits, empty_alg, ground_only=True)
    assert_equal(len(del_g[0]), 2)
    var del_ng = rcf.algebraic_literal_deletion_ex(a1, ng_lits, empty_alg, ground_only=False)
    assert_equal(len(del_ng[0]), 1)
    assert_true(del_ng[0][0] == sin_x)
    # Algebraic subsumption of `0 <= X^2 | sin(X) <= 0` under `ground_only=False`:
    assert_false(rcf.algebraic_subsumption(a1, [true_ng, sin_x], empty_alg, ground_only=True))
    assert_true(rcf.algebraic_subsumption(a1, [true_ng, sin_x], empty_alg, ground_only=False))
    # Verify `reconstruct_recipe` accepts non-ground `alg_lit_del` step!
    var ng_simp = simplify_clause_arith(a1, [false_ng]).get[0]().value.copy().value().copy()
    var proof_ng = MTProof()
    var p_g0 = proof_ng.record(INF_ASSUME, ng_simp.copy(), List[ProofId](), "goal_0")
    var p_emp = proof_ng.record(INF_DECISION, List[Literal](), [p_g0], "alg_lit_del")
    var rec_ng = reconstruct_recipe(a1, [[false_ng]], proof_ng, p_emp)
    assert_true(rec_ng.verified, rec_ng.failure_reason)

    # 2. Item #3: `LiteralNet` skips `SYM_EQ` literals for binary resolution!
    var a2 = TermArena()
    var sx = a2.fresh_skolem("x")
    var sy = a2.fresh_skolem("y")
    var eq_lit = Literal(False, a2.mk_binary(SYM_EQ, sx, sy))
    var neq_lit = Literal(True, a2.mk_binary(SYM_EQ, sx, sy))
    var le_lit = Literal(False, a2.mk_binary(SYM_LE, sx, sy))
    var net = LiteralNet()
    var cl_net = Clause(0, [eq_lit, le_lit], List[Int32](), True, 1.0, ProofId(0), "net_cl")
    var cl_q_eq = Clause(1, [neq_lit], List[Int32](), True, 1.0, ProofId(1), "q_eq")
    var cl_q_le = Clause(2, [le_lit.negate()], List[Int32](), True, 1.0, ProofId(2), "q_le")
    assert_true(net.insert_clause(a2, 0, cl_net).is_ok())
    var cl_net_same_bucket = Clause(3, [le_lit], List[Int32](), True, 1.0, ProofId(3), "net_cl_same")
    assert_true(net.insert_clause(a2, 1, cl_net_same_bucket).is_ok())
    var eq_hits = net.query_complementary(a2, cl_q_eq).get[0]().value.copy()
    var le_hits = net.query_complementary(a2, cl_q_le).get[0]().value.copy()
    assert_equal(len(eq_hits), 0)
    assert_equal(len(le_hits), 2)
    assert_true(0 in le_hits)
    assert_true(1 in le_hits)

    # 3. Item #4: When a popped given clause simplifies (`_process_popped_algebraic`),
    #    it re-enqueues into `waiting` via `Active.factorOnly` instead of activating immediately!
    var a3 = TermArena()
    var s3 = a3.fresh_skolem("x")
    var p3_sym = a3.intern_sym("p3")
    var pr3 = Prover(ProverConfig(use_preflight_refute=False))
    var lit_p3 = Literal(False, a3.mk_unary(p3_sym, s3))
    var lit_not_p3 = Literal(True, a3.mk_unary(p3_sym, s3))
    var lit_sin3 = Literal(False, a3.mk_binary(SYM_LE, a3.mk_unary(SYM_SIN, s3), a3.mk_int(0)))
    var pid_u3 = pr3.proof.record(INF_ASSUME, [lit_not_p3], List[ProofId](), "unit_0")
    pr3.units.add(a3, lit_not_p3, pid_u3, List[Int32]())
    var pid3 = pr3.proof.record(INF_ASSUME, [lit_p3, lit_sin3], List[ProofId](), "goal_0")
    var given3 = Clause(0, [lit_p3, lit_sin3], List[Int32](), True, 1.0, pid3, "goal_0")
    var pop_res = pr3._process_popped_algebraic(a3, given3).get[0]().value.copy()
    assert_false(pop_res[0])              # did NOT proceed straight to activation!
    assert_false(Bool(pop_res[1]))        # not empty/globally proved
    assert_false(pr3.waiting.is_empty())  # simplified clause re-queued in `waiting`!

    # 4. Item #6: `_admit_step_derived` picks shortest-label empty clause across a batch!
    var a4 = TermArena()
    var s4 = a4.fresh_skolem("x")
    var pr4 = Prover(ProverConfig(use_preflight_refute=False))
    var p_l1 = Literal(False, a4.mk_binary(SYM_LE, a4.mk_unary(SYM_SIN, s4), a4.mk_int(0)))
    var p_r1 = Literal(False, a4.mk_binary(SYM_LE, a4.mk_unary(SYM_EXP, s4), a4.mk_int(1)))
    var p_l2 = Literal(False, a4.mk_binary(SYM_LE, a4.mk_unary(SYM_SIN, a4.mk_binary(SYM_ADD, s4, a4.mk_int(1))), a4.mk_int(0)))
    var p_r2 = Literal(False, a4.mk_binary(SYM_LE, a4.mk_unary(SYM_EXP, a4.mk_binary(SYM_ADD, s4, a4.mk_int(1))), a4.mk_int(1)))
    var pid_p1 = pr4.proof.record(INF_ASSUME, [p_l1, p_r1], List[ProofId](), "s1")
    var pid_p2 = pr4.proof.record(INF_ASSUME, [p_l2, p_r2], List[ProofId](), "s2")
    var sp1 = pr4.splits.push_split(p_l1, [p_r1], [p_l1, p_r1], List[Int32](), pid_p1, 1.0, True)
    var sp2 = pr4.splits.push_split(p_l2, [p_r2], [p_l2, p_r2], List[Int32](), pid_p2, 1.0, True)
    # Batch has longer-label empty clause [1, 3] FIRST, shorter-label empty clause [1] SECOND!
    var batch = List[_DerivedClause]()
    batch.append(_DerivedClause(List[Literal](), [sp1[0], sp2[0]], True, INF_DECISION, [pid_p2], "e_long"))
    batch.append(_DerivedClause(List[Literal](), [sp1[0]], True, INF_DECISION, [pid_p1], "e_short"))
    var adm = pr4._admit_step_derived(a4, batch, 1.0, [sp1[0], sp2[0]]).get[0]().value.copy()
    assert_false(Bool(adm))
    # Picking shorter `[1]` MUST backjump directly past frame 3 to right frame 2 (depth 1)!
    assert_equal(pr4.splits.depth(), 1)
    assert_equal(Int(pr4.splits.frames[0].level), 2)

    # 5. Item #7-abs: `_is_special_split_lit` excludes `abs` alone (`Active.sml:323-331`)!
    var a5 = TermArena()
    var s5 = a5.fresh_skolem("x")
    var abs_lit = Literal(False, a5.mk_binary(SYM_LE, a5.mk_unary(SYM_ABS, s5), a5.mk_int(1)))
    var exp_lit = Literal(False, a5.mk_binary(SYM_LE, a5.mk_unary(SYM_EXP, s5), a5.mk_int(1)))
    assert_false(pr4._is_special_split_lit(a5, abs_lit))
    assert_true(pr4._is_special_split_lit(a5, exp_lit))
    print("  [PASS] Round-3 #2, #3, #4, #6, #7-abs: Non-ground RCF, eq-net, factorOnly, shortest-label empty, abs split verified")


def test_round4_expand_abbrev_eq_symmetry_and_popped_active_simplify() raises:
    """Round-4 #1 (prover + reconstruct_recipe), #2 (eq symmetry in subsumption & factoring),
    and #3 (popped-given cross-level unit deletion + forward syntactic subsumption).
    """
    # 1. Item #1 end-to-end: `~(X = sin(a)) | exp(a) <= 0` where `~(X = sin(a))` is eliminated
    #    by `expandAbbrevs` (`INF_REFL` "expand_abbrev"), leading to proof + `reconstruct_recipe`!
    var a1 = TermArena()
    var sa = a1.fresh_skolem("a")
    var vX = a1.mk_var_named("X")
    var sin_a = a1.mk_unary(SYM_SIN, sa)
    var exp_a = a1.mk_unary(SYM_EXP, sa)
    var c_abbrev: List[Literal] = [
        Literal(True, a1.mk_binary(SYM_EQ, vX, sin_a)),
        Literal(False, a1.mk_binary(SYM_LE, exp_a, a1.mk_int(0))),
    ]
    var pr1 = Prover(ProverConfig(max_given=50, use_preflight_refute=False))
    var r1 = pr1.prove(a1, [c_abbrev.copy()], use_auto_axioms=False).get[0]().value.copy()
    assert_true(r1.is_proved())
    var rec1 = reconstruct_recipe(a1, [c_abbrev.copy()], prove_result_proof(r1).value(), prove_result_proof_root(r1))
    assert_true(rec1.verified, rec1.failure_reason)

    # 2. Item #2a (`Subsume.sml:28-35`): `clause_subsumes` handles equality symmetry!
    var a2 = TermArena()
    var sa2 = a2.fresh_skolem("a")
    var sb2 = a2.fresh_skolem("b")
    var p_sym = a2.intern_sym("p2")
    var cl_small = Clause(0, [Literal(False, a2.mk_binary(SYM_EQ, sa2, sb2))])
    var cl_big = Clause(1, [
        Literal(False, a2.mk_binary(SYM_EQ, sb2, sa2)),
        Literal(False, a2.mk_unary(p_sym, sa2)),
    ])
    assert_true(clause_subsumes(a2, cl_small, cl_big))
    # Regression guard: shared `VarId` in `match_term` (`p(X) | q(X)` MUST NOT subsume `p(X) | q(sin(X))`)!
    var vX2 = a2.mk_var_named("X2")
    var q_sym = a2.intern_sym("q2")
    var cl_s_ng = Clause(2, [
        Literal(False, a2.mk_unary(p_sym, vX2)),
        Literal(False, a2.mk_unary(q_sym, vX2)),
    ])
    var cl_t_ng = Clause(3, [
        Literal(False, a2.mk_unary(p_sym, vX2)),
        Literal(False, a2.mk_unary(q_sym, a2.mk_unary(SYM_SIN, vX2))),
    ])
    assert_false(clause_subsumes(a2, cl_s_ng, cl_t_ng))

    # 3. Item #2b (`Rule.sml:695-705`): `_eager_factor_clause` factors symmetric equalities
    #    `f(X) = g(Y) | g(Y) = f(b)` via swapped `SYM_EQ` orientation and verifies in `reconstruct_recipe`!
    var a3 = TermArena()
    var f_sym = a3.intern_sym("f3")
    var g_sym = a3.intern_sym("g3")
    var ca3 = a3.fresh_skolem("a")
    var cb3 = a3.fresh_skolem("b")
    var vX3 = a3.mk_var_named("X")
    var vY3 = a3.mk_var_named("Y")
    var l_eq1 = Literal(False, a3.mk_binary(SYM_EQ, a3.mk_unary(f_sym, vX3), a3.mk_unary(g_sym, vY3)))
    var l_eq2 = Literal(False, a3.mk_binary(SYM_EQ, a3.mk_unary(g_sym, vY3), a3.mk_unary(f_sym, cb3)))
    var l_neq = Literal(True, a3.mk_binary(SYM_EQ, a3.mk_unary(f_sym, cb3), a3.mk_unary(g_sym, ca3)))
    var goals3: List[List[Literal]] = [[l_eq1, l_eq2], [l_neq]]
    var pr3 = Prover(ProverConfig.faithful(max_given=30))
    var r3 = pr3.prove(a3, goals3, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r3.is_proved())
    var rec3 = reconstruct_recipe(a3, goals3, prove_result_proof(r3).value(), prove_result_proof_root(r3))
    assert_true(rec3.verified, rec3.failure_reason)

    # 4. Item #3a (`Active.sml:790-817`): `_process_popped_algebraic` drops a popped clause
    #    subsumed by an active clause added AFTER the popped clause was enqueued!
    var a4 = TermArena()
    var sx4 = a4.fresh_skolem("x")
    var sy4 = a4.fresh_skolem("y")
    var pr4 = Prover(ProverConfig(use_preflight_refute=False))
    var p4 = a4.intern_sym("p4")
    var q4 = a4.intern_sym("q4")
    var lp4 = Literal(False, a4.mk_unary(p4, sx4))
    var lq4 = Literal(False, a4.mk_unary(q4, sy4))
    var pid_act = pr4.proof.record(INF_ASSUME, [lp4], List[ProofId](), "act_0")
    pr4.active.append(Clause(0, [lp4], List[Int32](), True, 1.0, pid_act, "act_0"))
    var pid_pop = pr4.proof.record(INF_ASSUME, [lp4, lq4], List[ProofId](), "pop_0")
    var popped4 = Clause(1, [lp4, lq4], List[Int32](), True, 1.0, pid_pop, "pop_0")
    var pop_r4 = pr4._process_popped_algebraic(a4, popped4).get[0]().value.copy()
    assert_false(pop_r4[0])  # subsumed and dropped!
    assert_false(Bool(pop_r4[1]))

    # 5. Item #3b (`SplitStack.sml:647-698`): stale root clauses are not tainted by branch-local
    #    units; branch-tagged popped clauses still get cross-level reduction and restoration.
    var a5 = TermArena()
    var sx5 = a5.fresh_skolem("x")
    var pr5 = Prover(ProverConfig(use_preflight_refute=False))
    var p5 = a5.intern_sym("p5")
    var q5 = a5.intern_sym("q5")
    var lp5 = Literal(False, a5.mk_unary(p5, sx5))
    var lnp5 = Literal(True, a5.mk_unary(p5, sx5))
    var lq5 = Literal(False, a5.mk_unary(q5, sx5))
    var pid_sp = pr5.proof.record(INF_ASSUME, [lnp5, lq5], List[ProofId](), "sp_0")
    var sp = pr5.splits.push_split(lnp5, [lq5], [lnp5, lq5], List[Int32](), pid_sp, 1.0, True)
    var pid_du = pr5.proof.record(INF_CASE_SPLIT, [lnp5], [pid_sp], "split_left")
    pr5.units.add(a5, lnp5, pid_du, [sp[0]])

    var pid_root5 = pr5.proof.record(INF_ASSUME, [lp5, lq5], List[ProofId](), "root5")
    var root5 = Clause(0, [lp5, lq5], List[Int32](), True, 1.0, pid_root5, "root5")
    var root_r5 = pr5._process_popped_algebraic(a5, root5).get[0]().value.copy()
    assert_true(root_r5[0])
    assert_equal(len(root5.lits), 2)
    assert_equal(len(root5.labels), 0)
    assert_equal(len(pr5.splits.deleted_clauses), 0)

    var pid_g5 = pr5.proof.record(INF_ASSUME, [lp5, lq5], List[ProofId](), "g5")
    var branch_tag = Int32(99)
    var g5 = Clause(0, [lp5, lq5], [branch_tag], True, 1.0, pid_g5, "g5")
    var pop_r5 = pr5._process_popped_algebraic(a5, g5).get[0]().value.copy()
    assert_false(pop_r5[0])
    assert_equal(len(g5.lits), 1)
    assert_true(g5.lits[0] == lq5)
    assert_true(labels_contains(g5.labels, sp[0]))
    assert_true(labels_contains(g5.labels, branch_tag))
    assert_true(len(pr5.splits.deleted_clauses) >= 1)
    print("  [PASS] Round-4 #1, #2, #3: expandAbbrevs + reconstruct, eq-sym subsume/factor, popped unit/subsumption policy verified")


def test_round5_univ_poly_pow_and_split_left_phase_a_hygiene() raises:
    """Round-5 #2 (`is_univ_poly_clause` pure-poly `SYM_POW`) and #3 (`_prepare_split_left_direct`
    Phase-A subset-label `alg_clauses` zero-tainting + hygienic `seen_labels`).
    """
    # 1. Item #2 (`Poly.sml:400`): `is_univ_poly_clause` rejects negative, fractional, and symbolic exponents!
    var a1 = TermArena()
    var rcf = RCFEngine()
    var vX = a1.mk_var_named("X")
    var z = a1.mk_int(0)
    assert_true(rcf.is_univ_poly_clause(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_POW, vX, a1.mk_int(2)), z))]))
    assert_false(rcf.is_univ_poly_clause(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_POW, vX, a1.mk_int(-2)), z))]))
    assert_false(rcf.is_univ_poly_clause(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_POW, vX, a1.mk_frac(1, 2)), z))]))
    assert_false(rcf.is_univ_poly_clause(a1, [Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_POW, a1.mk_int(2), vX), z))]))

    # 2. Item #3: `_prepare_split_left_direct` uses Phase-A subset-label `alg_clauses` first so an
    #    unrelated active split level `[1]` does NOT taint `left_labels = [3]` when level-0 suffices!
    var a2 = TermArena()
    var sx = a2.fresh_skolem("x")
    var sy = a2.fresh_skolem("y")
    var pr = Prover(ProverConfig(use_preflight_refute=False))
    var l_pos = Literal(False, a2.mk_binary(SYM_LE, a2.mk_int(1), sx))      # 1 <= x (level 0)
    var l_unrel = Literal(False, a2.mk_binary(SYM_LE, sy, a2.mk_int(5)))    # y <= 5 (level [1])
    var l_bad = Literal(False, a2.mk_binary(SYM_LE, sx, a2.mk_int(0)))      # x <= 0 (contradicts level 0!)
    var p0 = pr.proof.record(INF_ASSUME, [l_pos], List[ProofId](), "g0")
    pr.alg_clauses.append([l_pos])
    pr.alg_proof_ids.append(p0)
    pr.alg_labels.append(List[Int32]())
    var p1 = pr.proof.record(INF_ASSUME, [l_unrel], List[ProofId](), "g1")
    pr.alg_clauses.append([l_unrel])
    pr.alg_proof_ids.append(p1)
    pr.alg_labels.append([Int32(1)])
    var p_par = pr.proof.record(INF_ASSUME, [l_bad, l_unrel], List[ProofId](), "par")
    var prep = pr._prepare_split_left_direct(a2, l_bad, [Int32(3)], True, 1.0, p_par).get[0]().value.copy()
    assert_equal(Int(prep[0]), 0)
    var emp = prep[2].value().copy()
    # Must carry ONLY `[3]`, NOT tainted with `[1, 3]`!
    assert_equal(len(emp[1]), 1)
    assert_equal(Int(emp[1][0]), 3)
    print("  [PASS] Round-5 #2 & #3: Pure-poly pow check & split-left Phase-A zero-tainting verified")


def test_round6_horner_dominance_tptp_and_pow_pos() raises:
    """Verify Round-6 fixes #1..#5 (Horner dominance, CNF vars, TPTP parser, pow>0, tie-break)."""
    # 1. Horner dominance: `tanh(x)` > `sinh(x)` > `cosh(x)` -> LHS must be `tanh(x) * (...)`, NOT `sinh(x) * (...)`.
    var a1 = TermArena()
    var sx = a1.fresh_skolem("x")
    var th = a1.mk_unary(SYM_TANH, sx)
    var sh = a1.mk_unary(SYM_SINH, sx)
    var ch = a1.mk_unary(SYM_COSH, sx)
    var one = a1.mk_int(1)
    var two = a1.mk_int(2)
    var lhs_expr = a1.mk_binary(
        SYM_MUL,
        a1.mk_binary(SYM_MUL, a1.mk_binary(SYM_SUB, one, a1.mk_binary(SYM_POW, th, two)), sh),
        ch,
    )
    var lit_orig = Literal(True, a1.mk_binary(SYM_LE, lhs_expr, one))
    var simp_res = simplify_literal_arith(a1, lit_orig, ground_only=True).get[0]().value.copy()
    var simp_lhs = a1.arg(simp_res[1].atom, 0)
    assert_true(a1.is_app(simp_lhs) and a1.nodes[Int(simp_lhs)].sym == SYM_MUL)
    assert_equal(Int(a1.arg(simp_lhs, 0)), Int(th))

    # 2. TPTP `cnf(..., negated_conjecture, X <= 0)` keeps `X` as non-ground `KIND_VAR`!
    var a2 = TermArena()
    var p_cnf = parse_tptp_conjecture(a2, "cnf(g_cnf, negated_conjecture, ( X <= 0 )).")
    assert_equal(p_cnf[0], "g_cnf")
    assert_equal(len(p_cnf[1]), 1)
    assert_false(a2.is_ground(p_cnf[1][0][0].atom))

    # 3a & 3b. General predicates (`p(X)`), 0-ary propositions, unparenthesized `! [X] : A => B`,
    #          and single-quoted escapes `'a\'b\\c'`!
    var a3 = TermArena()
    var p_pred = parse_tptp_conjecture(
        a3,
        "fof('p\\'taut\\\\1', conjecture, ! [X] : p(X) => p(X)).",
    )
    assert_equal(p_pred[0], "p'taut\\1")
    var pr3 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r3 = pr3.prove(a3, p_pred[1], use_auto_axioms=False).get[0]().value.copy()
    assert_true(r3.is_proved())

    var a3b = TermArena()
    var p_int = parse_tptp_conjecture(a3b, "fof(int_ok, conjecture, $int(2)).")
    var pr3b = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr3b.prove(a3b, p_int[1], use_auto_axioms=False).get[0]().value.copy().is_proved())

    var a3c = TermArena()
    var p_unparen = parse_tptp_conjecture(
        a3c,
        "fof(unparen_q, conjecture, ! [X] : 0 < X => 0 <= X).",
    )
    var pr3c = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr3c.prove(a3c, p_unparen[1], use_auto_axioms=False).get[0]().value.copy().is_proved())

    # 4. `Thm.isOrderTaut` (`Thm.sml:149`): `pow(x, y) > 0`!
    var a4 = TermArena()
    var sx4 = a4.fresh_skolem("x")
    var sy4 = a4.fresh_skolem("y")
    var pow_sym = a4.intern_sym("pow")
    var pow_xy = a4.mk_binary(pow_sym, sx4, sy4)
    var z4 = a4.mk_int(0)
    assert_true(is_arith_tautology(a4, [Literal(False, a4.mk_binary(SYM_LE, z4, pow_xy))]))
    assert_true(is_arith_tautology(a4, [Literal(True, a4.mk_binary(SYM_LE, pow_xy, z4))]))

    # 5. Deterministic `Term.compare` tie-breaking on KBO-incomparable `sin(X)` vs `cos(Y)`:
    #    alphabetically `"sin" > "cos"`, so `kbo_or_term_gt(sin(X), cos(Y))` is True regardless of TermId order!
    var a5 = TermArena()
    var vX5 = a5.mk_var_named("X")
    var vY5 = a5.mk_var_named("Y")
    var sin_x = a5.mk_unary(SYM_SIN, vX5)  # allocated FIRST (smaller TermId)
    var cos_y = a5.mk_unary(SYM_COS, vY5)  # allocated SECOND (larger TermId)
    assert_equal(term_compare(a5, sin_x, cos_y), 1)
    assert_true(kbo_or_term_gt(a5, sin_x, cos_y).get[0]().value.copy())
    assert_false(kbo_or_term_gt(a5, cos_y, sin_x).get[0]().value.copy())
    print("  [PASS] Round-6 #1-#5: Horner dominance, CNF vars, TPTP preds/quant/quotes, pow>0, Term.compare tie-break verified")


def test_round7_cad_soundness_smt2_and_reconstruct() raises:
    """Verify Round-7 fixes for 1D CAD open-sector soundness, SMT-LIB2 parser semantics, and MT-G6 verifier."""
    # 1 & 2. 1D CAD soundness on open intervals touching or strictly inside an isolating interval!
    var budget = Budget(1_000_000)
    var qq_c: List[QQ] = [QQ(Rational(-2)), QQ(Rational(0)), QQ(Rational(1))]
    var f_sq2 = DensePoly[QQ].from_coefficients(Int64(0), NoContext(), qq_c^, budget)
    var iso = isolate_real_roots(f_sq2, budget)
    var ilo = iso.intervals[1].low.value
    var ihi = iso.intervals[1].high.value
    # Construct `a` strictly inside `(ilo, sqrt(2))` very close to `sqrt(2)` so fast probes miss it!
    var lo_b = ilo
    var hi_b = ihi
    for _ in range(10):
        var m = (lo_b + hi_b) / Rational(2)
        if m * m < Rational(2):
            lo_b = m
        else:
            hi_b = m

    # 2 - x^2 > 0 is SAT on `(lo_b, ihi)` (at `(lo_b + sqrt(2))/2`), so MUST NOT be UNSAT!
    var coeffs_2mx2: List[Rational] = [Rational(2), Rational(0), Rational(-1)]
    assert_false(
        check_univar_poly_unsat_on_box(
            coeffs_2mx2, SYM_LE, True, True, lo_b, True, True, ihi, True
        )
    )
    # Constant polynomial on an empty box MUST be UNSAT (`True`)!
    var coeffs_const: List[Rational] = [Rational(0)]
    assert_true(
        check_univar_poly_unsat_on_box(
            coeffs_const, SYM_LE, False, True, Rational(2), False, True, Rational(1), False
        )
    )
    assert_true(
        check_univar_poly_unsat_on_box(
            coeffs_const, SYM_LE, False, True, Rational(1), True, True, Rational(1), True
        )
    )

    # `decide_univariate_rcf` MUST return `CAD_SAT` on all open sectors touching `[ilo, ihi]`,
    # including even-multiplicity `(x^2 - 2)^2 > 0`!
    var ac = TermArena()
    var x_sym = ac.intern_sym("x", is_skolem=True)
    var xt = ac.mk_const(x_sym)
    var x2 = ac.mk_binary(SYM_MUL, xt, xt)
    var two = ac.mk_int(2)
    var zero = ac.mk_int(0)
    var p_x2m2 = ac.mk_binary(SYM_SUB, x2, two)
    var q_2mx2 = ac.mk_binary(SYM_SUB, two, x2)
    var p_even = ac.mk_binary(SYM_MUL, p_x2m2, p_x2m2)
    var cl_gt: List[List[Literal]] = [[Literal(True, ac.mk_binary(SYM_LE, p_x2m2, zero))]]
    var cl_lt: List[List[Literal]] = [[Literal(True, ac.mk_binary(SYM_LE, q_2mx2, zero))]]
    var cl_ev: List[List[Literal]] = [[Literal(True, ac.mk_binary(SYM_LE, p_even, zero))]]
    assert_equal(decide_univariate_rcf(ac, cl_gt, x_sym, True, ilo, True, True, ihi, True)[0], CAD_SAT)
    assert_equal(decide_univariate_rcf(ac, cl_lt, x_sym, True, ilo, True, True, ihi, True)[0], CAD_SAT)
    assert_equal(decide_univariate_rcf(ac, cl_lt, x_sym, True, lo_b, True, True, ihi, True)[0], CAD_SAT)
    assert_equal(decide_univariate_rcf(ac, cl_ev, x_sym, True, ilo, True, True, ihi, True)[0], CAD_SAT)
    # Meanwhile `(x^2 - 2)^2 < 0` on `(ilo, ihi)` is genuinely UNSAT!
    var cl_ev_unsat: List[List[Literal]] = [[Literal(True, ac.mk_binary(SYM_LE, zero, p_even))]]
    assert_equal(decide_univariate_rcf(ac, cl_ev_unsat, x_sym, True, ilo, True, True, ihi, True)[0], CAD_UNSAT)

    # 3a. SMT-LIB2 Boolean `distinct` with >= 3 args is always UNSAT (`FM_FALSE`)!
    var as1 = TermArena()
    var smt_d3 = parse_smt2_conjecture(as1, "(assert (distinct true true true))")
    var pr_s1 = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr_s1.prove(as1, smt_d3.goal_clauses, use_auto_axioms=False).get[0]().value.copy().is_proved())

    # 3b. SMT-LIB2 `:chainable` Boolean `=` with >= 3 args (`(= false false true)` is UNSAT!)
    #     and MetiTarski `<=>` alias!
    var as2 = TermArena()
    var smt_eq3 = parse_smt2_conjecture(as2, "(assert (= false false true))")
    var pr_s2 = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr_s2.prove(as2, smt_eq3.goal_clauses, use_auto_axioms=False).get[0]().value.copy().is_proved())

    var as2b = TermArena()
    var smt_iff = parse_smt2_conjecture(
        as2b,
        "(declare-fun x () Real)(assert (not (<=> (< 0 x) (> x 0))))",
    )
    var pr_s2b = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr_s2b.prove(as2b, smt_iff.goal_clauses, use_auto_axioms=False).get[0]().value.copy().is_proved())

    # 3c & 3d. SMT-LIB2 `:chainable` Real comparisons `(< 0 x 2)` and `:left-assoc` `(/ 12 3 2)`!
    var as3 = TermArena()
    var smt_ch = parse_smt2_conjecture(
        as3,
        "(declare-fun x () Real)(assert (< 0 x 2))(assert (>= x (/ 12 3 2)))",
    )
    var pr_s3 = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    assert_true(pr_s3.prove(as3, smt_ch.goal_clauses, use_auto_axioms=False).get[0]().value.copy().is_proved())

    # 3e. `declare-fun` on builtin `sin`/`pi` must NOT taint them as Skolem symbols!
    var as4 = TermArena()
    _ = parse_smt2_conjecture(
        as4,
        "(declare-fun x () Real)(declare-fun pi () Real)(declare-fun sin (Real) Real)(assert (<= (sin x) pi))",
    )
    assert_false(as4.is_skolem_sym(SYM_SIN))
    assert_false(as4.is_skolem_sym(SYM_PI))
    assert_true(as4.is_skolem_sym(as4.intern_sym("x")))

    # 4. `reconstruct_recipe` (`MT-G6`) accepts `INF_SPLIT ("equals_split")` with `skip_piecewise=False`
    #    and `ground_only=True` non-ground `INF_RESOLVE` steps!
    var ar = TermArena()
    var sx = ar.fresh_skolem("x")
    var abs_x = ar.mk_unary(SYM_ABS, sx)
    var neg_one = ar.mk_int(-1)
    var g_eq: List[Literal] = [Literal(False, ar.mk_binary(SYM_EQ, abs_x, neg_one))]
    var g_gt: List[Literal] = [Literal(True, ar.mk_binary(SYM_LE, abs_x, neg_one))]
    var goals: List[List[Literal]] = [g_eq.copy(), g_gt.copy()]
    var pr_r = MTProof()
    var p0 = pr_r.record(INF_ASSUME, g_eq, List[ProofId](), "goal_0")
    var p1 = pr_r.record(INF_ASSUME, g_gt, List[ProofId](), "goal_1")
    var split_le: List[Literal] = [Literal(False, ar.mk_binary(SYM_LE, abs_x, neg_one))]
    var p2 = pr_r.record(INF_SPLIT, split_le, [p0], "equals_split")
    var p3 = pr_r.record(INF_RESOLVE, List[Literal](), [p2, p1], "res")
    var rec = reconstruct_recipe(ar, goals, pr_r, p3)
    assert_true(rec.verified)
    print("  [PASS] Round-7 #1-#4: 1D CAD open-sector soundness, SMT-LIB2 parser, and MT-G6 verifier verified")


def test_round8_term_rewrite_clause_prover_rcf_and_refute() raises:
    """Verify Round-8 soundness & bug fixes across term, clause, rewrite, prover, rcf, univar_cad, and refute."""
    from std.collections import Dict
    from metitarski.term import SymId

    # 1. `apply_match_subst`: single-pass simultaneous substitution avoids capture & swap cycles!
    var a1 = TermArena()
    var f_sym = a1.intern_sym("f_cap")
    var vX = a1.mk_var_named("X")
    var vY = a1.mk_var_named("Y")
    var one = a1.mk_int(1)
    var rw1 = RewriteSet()
    var lhs1 = a1.mk_binary(f_sym, vX, vY)
    # Rule: f_cap(X, Y) = X  applied to  f_cap(Y, 1)  MUST yield Y (NOT 1!).
    assert_true(rw1.add_unit_eq(a1, Literal(False, a1.mk_binary(SYM_EQ, lhs1, vX)), ProofId(1), List[Int32]()).get[0]().value.copy())
    var tgt1 = a1.mk_binary(f_sym, vY, one)
    var res1 = rw1.rewrite_one_step(a1, [Literal(False, a1.mk_binary(SYM_LE, tgt1, one))], List[Int32](), NO_PROOF).get[0]().value.copy()
    assert_true(Bool(res1))
    assert_equal(res1.value()[0][0].atom, a1.mk_binary(SYM_LE, vY, one))

    # Swap rule: g_swap(X, Y) = X - Y applied to g_swap(Y, X) MUST yield Y - X (NOT X - X!).
    var g_sym = a1.intern_sym("g_swap")
    var rw2 = RewriteSet()
    var g_xy = a1.mk_binary(g_sym, vX, vY)
    var xmy = a1.mk_binary(SYM_SUB, vX, vY)
    assert_true(rw2.add_unit_eq(a1, Literal(False, a1.mk_binary(SYM_EQ, g_xy, xmy)), ProofId(2), List[Int32]()).get[0]().value.copy())
    var g_yx = a1.mk_binary(g_sym, vY, vX)
    var res2 = rw2.rewrite_one_step(a1, [Literal(False, a1.mk_binary(SYM_LE, g_yx, one))], List[Int32](), NO_PROOF).get[0]().value.copy()
    assert_true(Bool(res2))
    assert_equal(res2.value()[0][0].atom, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_SUB, vY, vX), one))

    # 2. `UnitStore.check_literal` `skip_pid` avoids self-match hiding opposite-sign unit!
    var us = UnitStore()
    var p_sym = a1.intern_sym("p_u")
    var sa = a1.fresh_skolem("a")
    var pa = Literal(False, a1.mk_unary(p_sym, sa))
    us.add(a1, pa, ProofId(10), List[Int32]())
    us.add(a1, pa.negate(), ProofId(11), List[Int32]())
    var chk_skip = us.check_literal(a1, pa, List[Int32](), skip_pid=ProofId(10))
    assert_equal(Int(chk_skip[0]), 2)
    assert_equal(Int(chk_skip[1]), 11)

    # 3. `TermNode.size` saturation cap & `collect_special_syms` arity check!
    var dag = a1.mk_int(1)
    for _ in range(34):
        dag = a1.mk_binary(SYM_ADD, dag, dag)
    assert_equal(Int(a1.nodes[Int(dag)].size), 1_000_000_000)
    var spec_map = Dict[SymId, Bool]()
    var exp_const = a1.mk_const(SYM_EXP)  # 0-ary `exp` is NOT special!
    a1.collect_special_syms(exp_const, spec_map)
    assert_false(SYM_EXP in spec_map)
    a1.collect_special_syms(a1.mk_unary(SYM_EXP, sa), spec_map)
    assert_true(SYM_EXP in spec_map)

    # 4. `MTProof.extract_cone` cycle detection terminates cleanly on cyclic DAGs!
    var cyc = MTProof()
    var cp0 = cyc.record(INF_ASSUME, List[Literal](), [ProofId(1)], "c0")
    var cp1 = cyc.record(INF_ASSUME, List[Literal](), [cp0], "c1")
    var cone_cyc = cyc.extract_cone(cp1)
    assert_equal(len(cone_cyc), 2)

    # 5. Inter-reduction ground contradiction `a = 1 & a = 0` -> `1 = 0` proved & reconstructed!
    var a5 = TermArena()
    var s5 = a5.fresh_skolem("a")
    var g5: List[List[Literal]] = [
        [Literal(False, a5.mk_binary(SYM_EQ, s5, a5.mk_int(1)))],
        [Literal(False, a5.mk_binary(SYM_EQ, s5, a5.mk_int(0)))],
    ]
    var pr5 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r5 = pr5.prove(a5, g5, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r5.is_proved())
    assert_true(reconstruct_recipe(a5, g5, prove_result_proof(r5).value(), prove_result_proof_root(r5)).verified)

    # 11. `preflight_refute` MUST be skipped whenever `extra_axioms` is non-empty!
    var a11 = TermArena()
    var x11 = a11.fresh_skolem("x")
    var g11: List[List[Literal]] = [[Literal(True, a11.mk_binary(SYM_LE, x11, a11.mk_int(0)))]]
    var ax11: List[AxiomDef] = [AxiomDef("x_nonpos", [Literal(False, a11.mk_binary(SYM_LE, x11, a11.mk_int(0)))])]
    var pr11 = Prover(ProverConfig(max_given=30, use_preflight_refute=True))
    var r11 = pr11.prove(a11, g11, use_auto_axioms=False, extra_axioms=ax11).get[0]().value.copy()
    assert_true(r11.is_proved())

    # 13. `check_univ_clause_false` with `SYM_PI` MUST NOT treat `c_pi` existentially!
    var a13 = TermArena()
    var vx13 = a13.mk_var_named("X")
    var pi13 = a13.mk_const(SYM_PI)
    var rcf13 = RCFEngine()
    # Negation of `exists X. (0 <= X & pi <= 3.14159261)` is `~(0 <= X) | ~(pi <= 3.14159261)`:
    # mathematically TRUE for real pi (3.14159265...), so `check_univ_clause_false` MUST return False!
    var ucl_bad: List[Literal] = [
        Literal(True, a13.mk_binary(SYM_LE, a13.mk_int(0), vx13)),
        Literal(True, a13.mk_binary(SYM_LE, pi13, a13.mk_frac(314159261, 100000000))),
    ]
    assert_false(rcf13.check_univ_clause_false(a13, ucl_bad, List[List[Literal]]()))
    # Negation of `exists X. (0 <= X & pi <= 3.2)` IS false (pi < 3.2), so MUST return True!
    var ucl_ok: List[Literal] = [
        Literal(True, a13.mk_binary(SYM_LE, a13.mk_int(0), vx13)),
        Literal(True, a13.mk_binary(SYM_LE, pi13, a13.mk_frac(32, 10))),
    ]
    assert_true(rcf13.check_univ_clause_false(a13, ucl_ok, List[List[Literal]]()))

    # 14 & 16. Zero-var `None` returns `RCF_UNKNOWN` (not UNSAT!), `Int` overflow safe,
    #          and clause `[1/0 <= 0, 0 <= 1]` evaluates to `RCF_SAT`!
    var a14 = TermArena()
    var rcf14 = RCFEngine()
    var big_pow = a14.mk_binary(SYM_POW, a14.mk_int(2), a14.mk_int(4097))
    assert_equal(rcf14.check_sat(a14, [[Literal(False, a14.mk_binary(SYM_LE, big_pow, a14.mk_int(0)))]]), RCF_UNKNOWN)
    var huge_exp = a14.mk_rat(Rational(Integer("1000000000000000000000000000000"), Integer(1)))
    var huge_pow = a14.mk_binary(SYM_POW, a14.mk_int(2), huge_exp)
    assert_equal(rcf14.check_sat(a14, [[Literal(False, a14.mk_binary(SYM_LE, huge_pow, a14.mk_int(0)))]]), RCF_UNKNOWN)
    var div0 = a14.mk_binary(SYM_DIV, a14.mk_int(1), a14.mk_int(0))
    var cl_div0_sat: List[Literal] = [
        Literal(False, a14.mk_binary(SYM_LE, div0, a14.mk_int(0))),
        Literal(False, a14.mk_binary(SYM_LE, a14.mk_int(0), a14.mk_int(1))),
    ]
    assert_equal(rcf14.check_sat(a14, [cl_div0_sat^]), RCF_SAT)
    # `check_univ_clauses_false` safely rejects non-`<=`/`=` predicate atoms:
    var bad_p = a14.intern_sym("pred_bad")
    assert_false(
        rcf14.check_univ_clauses_false(
            a14,
            [[Literal(False, a14.mk_unary(bad_p, a14.mk_var_named("X")))],
             [Literal(False, a14.mk_unary(bad_p, a14.mk_var_named("Y")))]],
            List[List[Literal]](),
        )
    )

    # 17. `_compact_rat_in_iv` stays strictly inside tight `pi` box & avoids Int64 overflow for `|mf| >= 2^43`;
    #     and rational poly root touching irrational isolating interval in `decide_univariate_rcf`!
    var pi_mid = _compact_rat_in_iv(3.14159261, 3.14159269)
    assert_true(Bool(pi_mid))
    assert_true(pi_mid.value() >= Rational(314159261, 100000000))
    assert_true(pi_mid.value() <= Rational(314159269, 100000000))
    var big_mid = _compact_rat_in_iv(1.0e14, 1.0e14 + 1.0)
    assert_true(Bool(big_mid))
    assert_true(big_mid.value() >= Rational(Integer("100000000000000"), Integer(1)))
    assert_true(big_mid.value() <= Rational(Integer("100000000000001"), Integer(1)))

    var budget = Budget(1_000_000)
    var qq_sq2: List[QQ] = [QQ(Rational(-2)), QQ(Rational(0)), QQ(Rational(1))]
    var iso2 = isolate_real_roots(DensePoly[QQ].from_coefficients(Int64(0), NoContext(), qq_sq2^, budget), budget)
    var ilo2 = iso2.intervals[1].low.value
    var ihi2 = iso2.intervals[1].high.value
    var a17 = TermArena()
    var x17_s = a17.intern_sym("x", is_skolem=True)
    var x17 = a17.mk_const(x17_s)
    var x2m2 = a17.mk_binary(SYM_SUB, a17.mk_binary(SYM_MUL, x17, x17), a17.mk_int(2))
    var xm_ihi = a17.mk_binary(SYM_SUB, x17, a17.mk_rat(ihi2))
    # Rational polynomial root `x - ihi2 = 0` touching irrational `sqrt(2)` isolating interval!
    var c17: List[List[Literal]] = [
        [Literal(True, a17.mk_binary(SYM_LE, x2m2, a17.mk_int(0)))],   # x^2 - 2 > 0
        [Literal(True, a17.mk_binary(SYM_LE, a17.mk_int(0), xm_ihi))], # x - ihi2 < 0
    ]
    assert_equal(decide_univariate_rcf(a17, c17, x17_s, True, ilo2, True, False, Rational(0), False)[0], CAD_SAT)

    # 18. `refute.mojo` outward-rounded interval arithmetic blocks cancellation, `pi` phase amplification,
    #     and non-integer exponent snapping while still refuting genuine false conjectures!
    var a18 = TermArena()
    var x18 = a18.fresh_skolem("x")
    var big16 = a18.mk_rat(Rational(Integer("10000000000000000"), Integer(1)))
    # Negated conjecture `(x + 1e16) - 1e16 > x` (true conjecture is `(x+1e16)-1e16 <= x`): MUST return None!
    var cancel_t = a18.mk_binary(SYM_SUB, a18.mk_binary(SYM_ADD, x18, big16), big16)
    assert_false(Bool(preflight_refute(a18, [[Literal(True, a18.mk_binary(SYM_LE, cancel_t, x18))]])))
    # Phase amplification: `sin(1e10 * pi) > 0` (mathematically 0!): MUST return None!
    var big10 = a18.mk_rat(Rational(Integer("10000000000"), Integer(1)))
    var sin_10pi = a18.mk_unary(SYM_SIN, a18.mk_binary(SYM_MUL, big10, a18.mk_const(SYM_PI)))
    assert_false(Bool(preflight_refute(a18, [[Literal(True, a18.mk_binary(SYM_LE, sin_10pi, a18.mk_int(0)))]])))
    # Non-integer exponent near 1: `(-2)^(1 + 1e-13) < 0` MUST NOT snap exponent to 1!
    var near1 = a18.mk_rat(Rational(Integer("10000000000001"), Integer("10000000000000")))
    var pow_neg = a18.mk_binary(SYM_POW, a18.mk_int(-2), near1)
    assert_false(Bool(preflight_refute(a18, [[Literal(True, a18.mk_binary(SYM_LE, a18.mk_int(0), pow_neg))]])))
    # Genuine false conjecture `exp(x) <= 0` (negated: `exp(x) > 0`) IS still refuted!
    assert_true(Bool(preflight_refute(a18, [[Literal(True, a18.mk_binary(SYM_LE, a18.mk_unary(SYM_EXP, x18), a18.mk_int(0)))]])))

    print("  [PASS] Round-8 #1-#18: match_subst, UnitStore skip_pid, cycle cone, prover, RCF/pi, CAD, interval refute verified")


def test_round9_pow_flags_dag_labels_rw_reduce_and_rcf() raises:
    """Verify Round-9 fixes across term, clause, split_stack, waiting, rewrite, prover, rcf, and univar_cad."""
    from std.collections import Dict
    from std.math import isnan
    from metitarski.term import SymId

    # 1. `term.mojo`: `SYM_POW` flags (`1..4096` pure poly, `0` -> `has_div`, `|er| > 4096` -> `has_spec`)!
    var a1 = TermArena()
    var sx = a1.fresh_skolem("x")
    var p1 = a1.mk_binary(SYM_POW, sx, a1.mk_int(1))
    var p4096 = a1.mk_binary(SYM_POW, sx, a1.mk_int(4096))
    var p0 = a1.mk_binary(SYM_POW, sx, a1.mk_int(0))
    var z0 = a1.mk_binary(SYM_POW, a1.mk_int(0), a1.mk_int(0))
    var p4097 = a1.mk_binary(SYM_POW, sx, a1.mk_int(4097))
    var pm4097 = a1.mk_binary(SYM_POW, sx, a1.mk_int(-4097))
    assert_true(a1.is_pure_poly_term(p1))
    assert_true(a1.is_pure_poly_term(p4096))
    assert_true(a1.has_div(p0))
    assert_false(a1.is_pure_poly_term(p0))
    assert_true(a1.has_div(z0))
    assert_true(a1.has_special(p4097))
    assert_true(a1.has_special(pm4097))

    # 2. `term.mojo`: memoized `has_skolem_const` / `collect_ground_syms` & capped `collect_nonvar_paths`!
    var dag = sx
    for _ in range(32):
        dag = a1.mk_binary(SYM_ADD, dag, dag)
    assert_true(a1.has_skolem_const(dag))
    var gsyms = Dict[SymId, Bool]()
    a1.collect_ground_syms(dag, gsyms)
    assert_equal(len(gsyms), 1)
    var paths = a1.collect_nonvar_paths(a1.mk_binary(SYM_LE, dag, a1.mk_int(0)), max_paths=32)
    assert_equal(len(paths), 32)

    # 3. `clause.mojo`: deterministic `removeSym` regardless of input literal order!
    var sy = a1.fresh_skolem("y")
    var eq_xy = Literal(False, a1.mk_binary(SYM_EQ, sx, sy))
    var eq_yx = Literal(False, a1.mk_binary(SYM_EQ, sy, sx))
    var r_ab = simplify_clause_eq_rules(a1, [eq_xy, eq_yx])
    var r_ba = simplify_clause_eq_rules(a1, [eq_yx, eq_xy])
    assert_false(r_ab[1])
    assert_false(r_ba[1])
    assert_equal(len(r_ab[0]), 1)
    assert_equal(len(r_ba[0]), 1)
    assert_equal(r_ab[0][0].atom, r_ba[0][0].atom)

    # 4. `split_stack.mojo` + `waiting.mojo`: `empty_labels_better` compares max label first!
    var lbl_13: List[Int32] = [Int32(1), Int32(3)]
    var lbl_5: List[Int32] = [Int32(5)]
    var lbl_3: List[Int32] = [Int32(3)]
    assert_true(empty_labels_better(lbl_13, lbl_5))
    assert_false(empty_labels_better(lbl_5, lbl_13))
    assert_true(empty_labels_better(lbl_3, lbl_13))
    var wq = WaitingQueue()
    wq.push(a1, Clause(1, List[Literal](), lbl_13.copy(), True, 1.0, ProofId(1), "e13"))
    wq.push(a1, Clause(2, List[Literal](), lbl_5.copy(), True, 1.0, ProofId(2), "e5"))
    var popped_e = wq.pop()
    assert_true(Bool(popped_e))
    assert_equal(len(popped_e.value().labels), 2)
    assert_equal(Int(popped_e.value().labels[1]), 3)

    # 5. `rewrite.mojo`: whole-atom `rw_reduce` & pre-record simplification (`b = 1 & b = 0 -> []`)!
    var a5 = TermArena()
    var sb = a5.fresh_skolem("b")
    var pr5 = MTProof()
    var l_b1: List[Literal] = [Literal(False, a5.mk_binary(SYM_EQ, sb, a5.mk_int(1)))]
    var l_b0: List[Literal] = [Literal(False, a5.mk_binary(SYM_EQ, sb, a5.mk_int(0)))]
    var pid_b1 = pr5.record(INF_ASSUME, l_b1, List[ProofId](), "g0")
    var pid_b0 = pr5.record(INF_ASSUME, l_b0, List[ProofId](), "g1")
    var rw5 = RewriteSet()
    assert_true(rw5.add_unit_eq(a5, l_b1[0], pid_b1, List[Int32]()).get[0]().value.copy())
    assert_true(rw5.add_unit_eq(a5, l_b0[0], pid_b0, List[Int32]()).get[0]().value.copy())
    var red5 = rw5.reduce_rules_with_labels(a5, pr5, ground_only=True).get[0]().value.copy()
    assert_equal(len(red5), 1)
    assert_equal(len(pr5.steps[Int(red5[0][0])].conclusion), 0)
    var rec5 = reconstruct_recipe(a5, [l_b1^, l_b0^], pr5, red5[0][0])
    assert_true(rec5.verified)

    # 6. `prover.mojo`: `unit_del` proof parents are `[target_pid, unit_pid]` and pass `reconstruct_recipe`!
    var a6 = TermArena()
    var sym_p6 = a6.intern_sym("p_ud")
    var sym_q6 = a6.intern_sym("q_ud")
    var vx6 = a6.mk_var_named("X")
    var sa6 = a6.fresh_skolem("a")
    var g6: List[List[Literal]] = [
        [Literal(False, a6.mk_unary(sym_p6, vx6))],
        [Literal(True, a6.mk_unary(sym_p6, sa6)), Literal(False, a6.mk_unary(sym_q6, sa6))],
        [Literal(True, a6.mk_unary(sym_q6, sa6))],
    ]
    var pr6 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r6 = pr6.prove(a6, g6, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r6.is_proved())
    var cone6 = prove_result_proof(r6).value().extract_cone(prove_result_proof_root(r6))
    var saw_ud = False
    for ci in range(len(cone6)):
        if cone6[ci].note == "unit_del":
            saw_ud = True
            # First parent (`p0`) is the target clause; second parent (`p1`) is the unit!
            var p1_lits = prove_result_proof(r6).value().steps[Int(cone6[ci].parents[1])].conclusion.copy()
            assert_equal(len(p1_lits), 1)
    assert_true(saw_ud)
    assert_true(reconstruct_recipe(a6, g6, prove_result_proof(r6).value(), prove_result_proof_root(r6)).verified)

    # 7. `rewrite.mojo`: `UnitStore._insert_one` deduplicates alpha-variant units `[p(X)]` vs `[p(Y)]`!
    var a7 = TermArena()
    var sym_p7 = a7.intern_sym("p_var")
    var us7 = UnitStore()
    us7.add(a7, Literal(False, a7.mk_unary(sym_p7, a7.mk_var_named("X"))), ProofId(1), List[Int32]())
    us7.add(a7, Literal(False, a7.mk_unary(sym_p7, a7.mk_var_named("Y"))), ProofId(2), List[Int32]())
    assert_equal(len(us7.entries), 1)

    # 10. `rcf.mojo`: `0^0` and `x^0` return `RCF_UNKNOWN` (NEVER evaluate `0^0 = 1` or `x^0 = 1`)!
    var a10 = TermArena()
    var rcf10 = RCFEngine()
    var sx10 = a10.fresh_skolem("x")
    var z0_10 = a10.mk_binary(SYM_POW, a10.mk_int(0), a10.mk_int(0))
    var x0_10 = a10.mk_binary(SYM_POW, sx10, a10.mk_int(0))
    assert_equal(rcf10.check_sat(a10, [[Literal(False, a10.mk_binary(SYM_LE, z0_10, a10.mk_int(0)))]]), RCF_UNKNOWN)
    assert_equal(rcf10.check_sat(a10, [[Literal(False, a10.mk_binary(SYM_LE, x0_10, a10.mk_int(0)))]]), RCF_UNKNOWN)

    # 11. `rcf.mojo`: `_eliminate_linear_eqs` occurs-check prevents false `RCF_SAT` on `x = x^4098 + 1`!
    var a11 = TermArena()
    var rcf11 = RCFEngine()
    var sx11 = a11.fresh_skolem("x")
    var rhs11 = a11.mk_binary(SYM_ADD, a11.mk_binary(SYM_POW, sx11, a11.mk_int(4098)), a11.mk_int(1))
    var ver11 = rcf11.check_sat(a11, [[Literal(False, a11.mk_binary(SYM_EQ, sx11, rhs11))]])
    assert_true(ver11 != RCF_SAT)

    # 12c. `univar_cad.mojo`: `_f64_iv_mul` propagates `0.0 * inf = NaN` instead of silently dropping NaN!
    var inf_v = Float64(1.0) / Float64(0.0)
    var mul_nan = _f64_iv_mul((0.0, 1.0), (1.0, inf_v))
    assert_true(isnan(mul_nan[0]) and isnan(mul_nan[1]))

    print("  [PASS] Round-9 #1-#12: pow flags, DAG caps, removeSym, empty_labels_better, rw_reduce, unit_del, 0^0, occurs-check verified")


def test_round10_rcf_provenance_cad_nan_waiting_and_prover() raises:
    """Verify Round-10 Track B fixes across rcf, univar_cad, waiting, and prover."""
    from std.math import isnan
    from metitarski.term import SymId, TermId

    # 1. `rcf.mojo`: exact Z3 SMT provenance (`last_unsat_used_smt`) across native, Z3,
    #    exact cache hits, subset-core hits, native-core preference, open-clause-first sub-query,
    #    and `check_sat_with_vars`!
    var a1 = TermArena()
    var sx = a1.fresh_skolem("x")
    var sy = a1.fresh_skolem("y")
    var sz = a1.fresh_skolem("z")
    var sw = a1.fresh_skolem("w")
    var zero = a1.mk_int(0)
    var one = a1.mk_int(1)
    var ten = a1.mk_int(10)
    var hun = a1.mk_int(100)

    # Native ICP UNSAT: `w <= 0 & 1 <= w`
    var nat_cls: List[List[Literal]] = [
        [Literal(False, a1.mk_binary(SYM_LE, sw, zero))],
        [Literal(False, a1.mk_binary(SYM_LE, one, sw))],
    ]
    var rcf1 = RCFEngine()
    assert_equal(rcf1.check_sat(a1, nat_cls), RCF_UNSAT)
    assert_false(rcf1.last_unsat_used_smt)
    # Exact cache hit on native UNSAT keeps `last_unsat_used_smt == False`:
    assert_equal(rcf1.check_sat(a1, nat_cls), RCF_UNSAT)
    assert_false(rcf1.last_unsat_used_smt)

    # Purely-open unbounded 3-var nonlinear UNSAT (requires Z3): `x*y > 0 & y*z > 0 & z*x < 0`
    var open3: List[List[Literal]] = [
        [Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, sx, sy), zero))],
        [Literal(True, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_MUL, sy, sz), zero))],
        [Literal(True, a1.mk_binary(SYM_LE, zero, a1.mk_binary(SYM_MUL, sz, sx)))],
    ]
    assert_equal(rcf1.check_sat(a1, open3), RCF_UNSAT)
    assert_true(rcf1.last_unsat_used_smt)
    # Exact cache hit on Z3 UNSAT preserves `last_unsat_used_smt == True`:
    assert_equal(rcf1.check_sat(a1, open3), RCF_UNSAT)
    assert_true(rcf1.last_unsat_used_smt)
    # Subset-core hit on Z3 UNSAT preserves `last_unsat_used_smt == True`:
    var open3_sup = open3.copy()
    open3_sup.append([Literal(False, a1.mk_binary(SYM_LE, a1.mk_binary(SYM_ADD, sx, sy), hun))])
    assert_equal(rcf1.check_sat(a1, open3_sup), RCF_UNSAT)
    assert_true(rcf1.last_unsat_used_smt)
    # When BOTH native core (`nat_cls`) and SMT core (`open3`) match `_has_subset_unsat`,
    # prefer native core (`last_unsat_used_smt == False`):
    var both_sup = open3.copy()
    both_sup.append(nat_cls[0].copy())
    both_sup.append(nat_cls[1].copy())
    assert_equal(rcf1.check_sat(a1, both_sup), RCF_UNSAT)
    assert_false(rcf1.last_unsat_used_smt)

    # Fresh RCFEngine: open-clause-first sub-query (`open3 + [x <= 10]`) propagates `sub_smt == True`
    # into BOTH parent query cache/core AND `open3` cache/core!
    var rcf2 = RCFEngine()
    var open3_plus_closed = open3.copy()
    open3_plus_closed.append([Literal(False, a1.mk_binary(SYM_LE, sx, ten))])
    assert_equal(rcf2.check_sat(a1, open3_plus_closed), RCF_UNSAT)
    assert_true(rcf2.last_unsat_used_smt)
    # Subsequent cache hits on both parent and `open3` STILL report `last_unsat_used_smt == True`:
    assert_equal(rcf2.check_sat(a1, open3_plus_closed), RCF_UNSAT)
    assert_true(rcf2.last_unsat_used_smt)
    assert_equal(rcf2.check_sat(a1, open3), RCF_UNSAT)
    assert_true(rcf2.last_unsat_used_smt)

    # `check_sat_with_vars`: preserves provenance when delegating to `check_sat`, and sets `True` on direct Z3 UNSAT!
    var vx = a1.mk_var_named("X")
    var var_unsat: List[List[Literal]] = [
        [Literal(False, a1.mk_binary(SYM_LE, vx, zero))],
        [Literal(False, a1.mk_binary(SYM_LE, one, vx))],
    ]
    assert_equal(rcf1.check_sat_with_vars(a1, var_unsat), RCF_UNSAT)
    assert_true(rcf1.last_unsat_used_smt)
    assert_equal(rcf1.check_sat_with_vars(a1, nat_cls), RCF_UNSAT)
    assert_false(rcf1.last_unsat_used_smt)
    assert_equal(rcf1.check_sat_with_vars(a1, open3), RCF_UNSAT)
    assert_true(rcf1.last_unsat_used_smt)

    # 2. `univar_cad.mojo`: `_f64_iv_pow` `exp == 2` propagates NaN, and `bap_multivar_icp` rejects NaN/inf boxes!
    var nan_v = Float64(0.0) / Float64(0.0)
    var sq_nan = _f64_iv_pow((nan_v, 1.0), 2)
    assert_true(isnan(sq_nan[0]) and isnan(sq_nan[1]))
    var sq_nan2 = _f64_iv_pow((-1.0, nan_v), 2)
    assert_true(isnan(sq_nan2[0]) and isnan(sq_nan2[1]))

    var a2 = TermArena()
    var bx_sym = a2.intern_sym("bx", is_skolem=True)
    var bx_tid = a2.mk_const(bx_sym)
    var bap_cls: List[List[Literal]] = [
        [Literal(False, a2.mk_binary(SYM_LE, a2.mk_binary(SYM_MUL, bx_tid, bx_tid), a2.mk_int(-1)))],
    ]
    var huge_lo = Rational(Integer(10) ** 309, Integer(1))
    var huge_hi = Rational(Integer(10) ** 309 + Integer(1), Integer(1))
    var sym_list2: List[SymId] = [bx_sym]
    var sym_tids2: List[TermId] = [bx_tid]
    var init_lo2: List[Rational] = [huge_lo]
    var init_hi2: List[Rational] = [huge_hi]
    var bap_res = bap_multivar_icp(a2, bap_cls, sym_list2, sym_tids2, init_lo2, init_hi2, True)
    assert_equal(bap_res[0], CAD_UNKNOWN)

    # 3. `waiting.mojo`: aggregated DAG traversal preserves exponential occurrence multiplicities!
    var a3 = TermArena()
    var vx3 = a3.mk_var_named("X")
    var dag3 = vx3
    for _ in range(32):
        dag3 = a3.mk_binary(SYM_ADD, dag3, dag3)
    var c_dag = Clause(1, [Literal(False, a3.mk_binary(SYM_LE, dag3, a3.mk_int(0)))])
    var w_dag = clause_priority_weight(a3, c_dag)
    assert_true(w_dag > 1.0e6)

    # 4. `prover.mojo`: `prep[0] == 1` pops orphan `SplitFrame` so no ghost frame lingers on `splits.frames`!
    var a4 = TermArena()
    var p4 = a4.intern_sym("pred_p4")
    var q4 = a4.intern_sym("pred_q4")
    var sa4 = a4.fresh_skolem("a")
    var sb4 = a4.fresh_skolem("b")
    # `p4(a)` activates before `p4(a) | q4(b)` (smaller weight); when `p4(a) | q4(b)` attempts
    # to split on `p4(a)`, `_prepare_split_left_direct` returns `prep[0] == 1` (subsumed by active `p4(a)`),
    # and the orphan frame MUST be popped immediately (zero ghost frames, zero unforced backtracks)!
    var g4: List[List[Literal]] = [
        [Literal(False, a4.mk_unary(p4, sa4))],
        [Literal(False, a4.mk_unary(p4, sa4)), Literal(False, a4.mk_unary(q4, sb4))],
    ]
    var pr4 = Prover(ProverConfig(max_given=20, use_preflight_refute=False))
    var r4 = pr4.prove(a4, g4, use_auto_axioms=False).get[0]().value.copy()
    assert_equal(prove_result_status(r4), STATUS_EXHAUSTED)
    assert_false(Bool(prove_result_proof(r4)))
    assert_equal(pr4.splits.depth(), 0)
    assert_equal(pr4.splits.total_unforced_backtracks, 0)

    # 5. `prover.mojo`: `_eager_factor_clause` passes single-pass `out^` so `reconstruct_recipe` verifies!
    var a5 = TermArena()
    var p5 = a5.intern_sym("pred_p5")
    var vx5 = a5.mk_var_named("X")
    var vy5 = a5.mk_var_named("Y")
    var sa5 = a5.fresh_skolem("a")
    var g5: List[List[Literal]] = [
        [Literal(False, a5.mk_unary(p5, a5.mk_binary(SYM_ADD, vx5, a5.mk_int(0)))),
         Literal(False, a5.mk_unary(p5, sa5))],
        [Literal(True, a5.mk_unary(p5, vy5))],
    ]
    var pr5 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r5 = pr5.prove(a5, g5, use_auto_axioms=False).get[0]().value.copy()
    assert_true(r5.is_proved())
    assert_true(reconstruct_recipe(a5, g5, prove_result_proof(r5).value(), prove_result_proof_root(r5)).verified)

    print("  [PASS] Round-10 #1-#6: RCF Z3 provenance, CAD NaN/inf guards, waiting DAG memo, orphan split pop, eager factor verified")


def test_round11_pow_div_skolem_waiting_split_and_equals_backdemod() raises:
    """Verify Round-11 Track B fixes #1-#5 across term, waiting, and prover."""
    # 1. `term.mojo`: `SYM_POW` sets `has_div` whenever exponent could be <= 0 or non-integer!
    var a1 = TermArena()
    var sx1 = a1.fresh_skolem("x")
    var z0 = a1.mk_int(0)
    var m1 = a1.mk_int(-1)
    var pow_comp = a1.mk_binary(SYM_POW, z0, a1.mk_binary(SYM_SUB, a1.mk_int(1), a1.mk_int(1)))  # 0^(1-1)
    var pow_neg5000 = a1.mk_binary(SYM_POW, z0, a1.mk_int(-5000))                                # 0^(-5000)
    var pow_sym = a1.mk_binary(SYM_POW, z0, sx1)                                                 # 0^x
    var pow_frac = a1.mk_binary(SYM_POW, m1, a1.mk_frac(1, 2))                                   # (-1)^(1/2)
    var pow_pos5000 = a1.mk_binary(SYM_POW, sx1, a1.mk_int(5000))                                # x^5000
    var pow_nat = a1.mk_binary(SYM_POW, sx1, a1.mk_int(3))                                       # x^3
    assert_true(a1.has_div(pow_comp) and a1.has_special(pow_comp))
    assert_true(a1.has_div(pow_neg5000) and a1.has_special(pow_neg5000))
    assert_true(a1.has_div(pow_sym) and a1.has_special(pow_sym))
    assert_true(a1.has_div(pow_frac) and a1.has_special(pow_frac))
    assert_false(a1.has_div(pow_pos5000))
    assert_true(a1.has_special(pow_pos5000))
    assert_true(a1.is_pure_poly_term(pow_nat))

    # 2. `term.mojo`: `fresh_skolem_fn` skips pre-existing colliding user symbol names!
    var a2 = TermArena()
    var u0 = a2.intern_sym("sko_x_0")
    var u1 = a2.intern_sym("sko_x_1")
    var f_sko = a2.fresh_skolem_fn("x")
    assert_true(f_sko != u0 and f_sko != u1)
    assert_equal(a2.sym_names[Int(f_sko)], "sko_x_2")

    # 3. `waiting.mojo`: `empty_clauses` retains all distinct-label empty clauses and pops best first!
    var wq = WaitingQueue()
    wq.push(a1, Clause(1, List[Literal](), [Int32(3), Int32(5)], True, 1.0, ProofId(1), "e35"))
    wq.push(a1, Clause(2, List[Literal](), [Int32(1)], True, 1.0, ProofId(2), "e1"))
    wq.push_front(Clause(3, List[Literal](), [Int32(2)], True, 1.0, ProofId(3), "e2"))
    # Duplicate exact label `[1]` is deduplicated:
    wq.push(a1, Clause(4, List[Literal](), [Int32(1)], True, 1.0, ProofId(4), "e1_dup"))
    assert_equal(wq.size(), 3)
    var p1 = wq.pop()
    assert_true(Bool(p1) and len(p1.value().labels) == 1 and Int(p1.value().labels[0]) == 1)
    var p2 = wq.pop()
    assert_true(Bool(p2) and len(p2.value().labels) == 1 and Int(p2.value().labels[0]) == 2)
    var p3 = wq.pop()
    assert_true(Bool(p3) and len(p3.value().labels) == 2 and Int(p3.value().labels[1]) == 5)
    assert_true(wq.is_empty())

    # 4. `prover.mojo`: `_prepare_split_left_direct` returns outer blocking labels (excluding `new_lvl`)
    #    on cross-level unit subsumption AND cross-level active subsumption so backtracking restores `G`!
    var a4 = TermArena()
    var sym_p4 = a4.intern_sym("p_r11")
    var sym_q4 = a4.intern_sym("q_r11")
    var sym_r4 = a4.intern_sym("r_r11")
    var sa4 = a4.fresh_skolem("a")
    var sb4 = a4.fresh_skolem("b")
    var lit_p = Literal(False, a4.mk_unary(sym_p4, sa4))
    var lit_q = Literal(False, a4.mk_unary(sym_q4, sb4))
    var lit_r = Literal(False, a4.mk_unary(sym_r4, sa4))

    # 4a. Cross-level unit subsumption (`check_literal_cross_level`):
    var pr4a = Prover(ProverConfig(use_preflight_refute=False))
    var pid_outer = pr4a.proof.record(INF_ASSUME, [lit_r, lit_p], List[ProofId](), "outer")
    var outer_s = pr4a.splits.push_split(lit_r, [lit_p], [lit_r, lit_p], List[Int32](), pid_outer, 1.0, True)
    assert_equal(Int(outer_s[0]), 1)
    var pid_u1 = pr4a.proof.record(INF_ASSUME, [lit_p], List[ProofId](), "u1")
    pr4a.units.add(a4, lit_p, pid_u1, [Int32(1)])
    var pid_g = pr4a.proof.record(INF_ASSUME, [lit_p, lit_q], List[ProofId](), "g_par")
    var inner_s = pr4a.splits.push_split(lit_p, [lit_q], [lit_p, lit_q], List[Int32](), pid_g, 1.0, True)
    assert_equal(Int(inner_s[0]), 3)
    var prep4a = pr4a._prepare_split_left_direct(a4, lit_p, inner_s[1].copy(), True, 1.0, pid_g, inner_s[0]).get[0]().value.copy()
    assert_equal(Int(prep4a[0]), 1)
    assert_equal(len(prep4a[3]), 1)
    assert_equal(Int(prep4a[3][0]), 1)
    assert_equal(len(pr4a.splits.deleted_clauses), 0)
    # Simulate caller popping orphan frame `3` and saving `G` under `prep4a[3]`:
    var orphan4a = pr4a.splits.frames.pop()
    pr4a.splits.deleted[orphan4a.level] = True
    pr4a.splits.save_deleted_clause(
        prep4a[3],
        RestoredClause(
            orphan4a.parent_lits.copy(),
            orphan4a.parent_labels.copy(),
            orphan4a.parent_proof_id,
            orphan4a.parent_distance,
            orphan4a.parent_is_sos,
        ),
    )
    var bt4a = pr4a.splits.handle_empty_clause([Int32(1)], ProofId(99))
    var found_g4a = False
    for ri in range(len(bt4a.restored_parents)):
        if len(bt4a.restored_parents[ri].lits) == 2 and len(bt4a.restored_parents[ri].labels) == 0:
            found_g4a = True
    assert_true(found_g4a)

    # 4b. Cross-level active-clause subsumption (`found_cross_sub`):
    var pr4b = Prover(ProverConfig(use_preflight_refute=False))
    var pid_outer_b = pr4b.proof.record(INF_ASSUME, [lit_r, lit_p], List[ProofId](), "outer_b")
    _ = pr4b.splits.push_split(lit_r, [lit_p], [lit_r, lit_p], List[Int32](), pid_outer_b, 1.0, True)
    var pid_act1 = pr4b.proof.record(INF_ASSUME, [lit_p], List[ProofId](), "act1")
    pr4b.active.append(Clause(10, [lit_p], [Int32(1)], True, 1.0, pid_act1, "act1"))
    var pid_gb = pr4b.proof.record(INF_ASSUME, [lit_p, lit_q], List[ProofId](), "gb")
    var inner_sb = pr4b.splits.push_split(lit_p, [lit_q], [lit_p, lit_q], List[Int32](), pid_gb, 1.0, True)
    var prep4b = pr4b._prepare_split_left_direct(a4, lit_p, inner_sb[1].copy(), True, 1.0, pid_gb, inner_sb[0]).get[0]().value.copy()
    assert_equal(Int(prep4b[0]), 1)
    assert_equal(len(prep4b[3]), 1)
    assert_equal(Int(prep4b[3][0]), 1)
    assert_equal(len(pr4b.splits.deleted_clauses), 0)

    # 5. `prover.mojo`: `_register_unit_rewrite_and_back_demod` skips active `equals_split` clauses!
    var a5 = TermArena()
    var sx5 = a5.fresh_skolem("x")
    var sc5 = a5.fresh_skolem("c")
    var sd5 = a5.fresh_skolem("d")
    var exp_x = a5.mk_unary(SYM_EXP, sx5)
    var lit_eq_ec = Literal(False, a5.mk_binary(SYM_EQ, exp_x, sc5))
    var lit_le_ec = Literal(False, a5.mk_binary(SYM_LE, exp_x, sc5))
    var lit_le_ed = Literal(False, a5.mk_binary(SYM_LE, exp_x, sd5))
    var pr5 = Prover(ProverConfig(use_preflight_refute=False))
    var p_eq5 = pr5.proof.record(INF_ASSUME, [lit_eq_ec], List[ProofId](), "eq_ec")
    var p_es5 = pr5.proof.record(INF_SPLIT, [lit_le_ec], [p_eq5], "equals_split")
    var p_norm5 = pr5.proof.record(INF_ASSUME, [lit_le_ed], List[ProofId](), "goal")
    pr5.active.append(Clause(1, [lit_le_ec], List[Int32](), True, 1.0, p_es5, "equals_split"))
    pr5.active.append(Clause(2, [lit_le_ed], List[Int32](), True, 1.0, p_norm5, "goal"))
    _ = pr5._register_unit_rewrite_and_back_demod(a5, lit_eq_ec, p_eq5, List[Int32]())
    # `equals_split` clause MUST remain intact in `active`, while normal `goal` clause was extracted!
    assert_equal(len(pr5.active), 1)
    assert_equal(pr5.active[0].origin_name, "equals_split")
    assert_true(pr5.active[0].lits[0] == lit_le_ec)

    print("  [PASS] Round-11 #1-#5: SYM_POW has_div, Skolem collision, WaitingQueue empty_clauses, split-left parent restore, equals_split back-demod verified")


def test_round12_dag_memo_origin_restore_and_existential_univ() raises:
    """Verify Round-12 Track B fixes #1-#3 across rewrite, split_stack, and prover."""
    # 1. `rewrite.mojo:_term_contains_sym` & `prover.mojo:_has_non_abs_special`:
    #    35-level hash-consed diamond DAG runs in O(V+E) instead of O(2^35)!
    var a1 = TermArena()
    var sx1 = a1.fresh_skolem("x")
    # `x^5000` sets `FLAG_HAS_SPECIAL` while `is_special_sym(SYM_POW, 2) == False`,
    # forcing `_has_non_abs_special` to traverse the entire DAG without short-circuiting!
    var dag_no_spec = a1.mk_binary(SYM_POW, sx1, a1.mk_int(5000))
    for _ in range(35):
        dag_no_spec = a1.mk_binary(SYM_ADD, dag_no_spec, dag_no_spec)
    var pr1 = Prover(ProverConfig(use_preflight_refute=False))
    assert_false(_term_contains_sym(a1, dag_no_spec, SYM_EXP))
    assert_false(pr1._has_non_abs_special(a1, dag_no_spec))

    var dag_with_exp = a1.mk_unary(SYM_EXP, sx1)
    for _ in range(35):
        dag_with_exp = a1.mk_binary(SYM_ADD, dag_with_exp, dag_with_exp)
    assert_true(_term_contains_sym(a1, dag_with_exp, SYM_EXP))
    assert_true(pr1._has_non_abs_special(a1, dag_with_exp))

    # 2. `split_stack.mojo` + `prover.mojo`: `origin_name` ("equals_split") survives `SplitFrame`,
    #    `RestoredClause`, `collect_level0_restored`, `_restore_clauses_list`, and popped demod!
    var a2 = TermArena()
    var sx2 = a2.fresh_skolem("x")
    var sc2 = a2.fresh_skolem("c")
    var sy2 = a2.fresh_skolem("y")
    var exp_x2 = a2.mk_unary(SYM_EXP, sx2)
    var lit_eq2 = Literal(False, a2.mk_binary(SYM_EQ, exp_x2, sc2))
    var lit_le2 = Literal(False, a2.mk_binary(SYM_LE, exp_x2, sc2))
    var lit_other2 = Literal(False, a2.mk_binary(SYM_LE, sy2, a2.mk_int(0)))

    var pr2 = Prover(ProverConfig(use_preflight_refute=False))
    var pid_eq2 = pr2.proof.record(INF_ASSUME, [lit_eq2], List[ProofId](), "eq2")
    _ = pr2.rewrites.add_unit_eq(a2, lit_eq2, pid_eq2, List[Int32]()).get[0]().value.copy()
    var pid_es2 = pr2.proof.record(INF_SPLIT, [lit_le2, lit_other2], [pid_eq2], "equals_split")
    var s2 = pr2.splits.push_split(
        lit_le2, [lit_other2], [lit_le2, lit_other2], List[Int32](), pid_es2, 1.0, True, "equals_split"
    )
    assert_equal(Int(s2[0]), 1)
    var pid_es2_unit = pr2.proof.record(INF_SPLIT, [lit_le2], [pid_eq2], "equals_split")
    pr2.splits.save_deleted_clause(
        [Int32(1)],
        RestoredClause([lit_le2], List[Int32](), pid_es2_unit, 1.0, True, "equals_split"),
    )
    pr2.splits.save_deleted_clause(
        [Int32(1)],
        RestoredClause([lit_other2], List[Int32](), ProofId(99), 1.0, True),
    )
    # `collect_level0_restored` preserves `"equals_split"` on both frame parent and deleted clause:
    var lvl0_2 = pr2.splits.collect_level0_restored()
    var saw_parent_es = False
    var saw_del_es = False
    for i in range(len(lvl0_2)):
        if lvl0_2[i].origin_name == "equals_split":
            if len(lvl0_2[i].lits) == 2:
                saw_parent_es = True
            elif len(lvl0_2[i].lits) == 1:
                saw_del_es = True
    assert_true(saw_parent_es and saw_del_es)

    # Unforced backtrack restores clauses into `waiting` preserving `"equals_split"` (and fallback `"restored"`):
    var ubt2 = pr2.splits.unforced_backtrack()
    assert_true(ubt2.did_backtrack)
    _ = pr2._restore_clauses_list(a2, ubt2.restored_clauses).get[0]().value.copy()
    var saw_es_unit = False
    var saw_fallback_restored = False
    while not pr2.waiting.is_empty():
        var wopt = pr2.waiting.pop()
        var wcl = wopt.take()
        if wcl.proof_id == pid_es2_unit:
            assert_equal(wcl.origin_name, "equals_split")
            # Popped `equals_split` clause MUST NOT be demodulated into `c <= c` tautology!
            var pop_res = pr2._process_popped_algebraic(a2, wcl).get[0]().value.copy()
            assert_true(pop_res[0])
            assert_equal(len(wcl.lits), 1)
            assert_true(wcl.lits[0] == lit_le2)
            saw_es_unit = True
        elif wcl.proof_id == ProofId(99):
            assert_equal(wcl.origin_name, "restored")
            saw_fallback_restored = True
    assert_true(saw_es_unit and saw_fallback_restored)

    # 3. `prover.mojo`: existential (`ground_only == False`) subset-label-first univ refutation
    #    (zero tainting from split-level `alg_clauses`) + restore & popped `given.proof_id == pre_pid`!
    var a3 = TermArena()
    var vx3 = a3.mk_var_named("X")
    var ss3 = a3.fresh_skolem("s")
    var st3 = a3.fresh_skolem("t")
    var z3 = a3.mk_int(0)
    var m1_3 = a3.mk_int(-1)
    var five3 = a3.mk_int(5)

    # 3a. Single-clause univ contradiction `[X <= 0]` at level 0 while split `[1]` has `[t <= 5]`:
    var pr3a = Prover(ProverConfig(use_preflight_refute=False))
    pr3a.ground_only = False
    var lit_t5 = Literal(False, a3.mk_binary(SYM_LE, st3, five3))
    var lit_dummy = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(1), st3))
    var p_sp3 = pr3a.proof.record(INF_ASSUME, [lit_t5, lit_dummy], List[ProofId](), "sp3")
    _ = pr3a.splits.push_split(lit_t5, [lit_dummy], [lit_t5, lit_dummy], List[Int32](), p_sp3, 1.0, True)
    var p_t5 = pr3a.proof.record(INF_CASE_SPLIT, [lit_t5], [p_sp3], "split_left")
    pr3a.alg_clauses.append([lit_t5])
    pr3a.alg_proof_ids.append(p_t5)
    pr3a.alg_labels.append([Int32(1)])

    var lit_xle0 = Literal(False, a3.mk_binary(SYM_LE, vx3, z3))
    var res3a = pr3a._admit_single_clause(
        a3, [lit_xle0], List[Int32](), True, 1.0, INF_ASSUME, List[ProofId](), "goal_univ"
    ).get[0]().value.copy()
    assert_true(Bool(res3a[0]))
    # MUST carry level-0 `[]` labels (ZERO tainting from split level `[1]`)!
    assert_equal(len(res3a[0].value()[1]), 0)

    # 3b. Multi-clause univ contradiction `U1 = [0 <= s, X <= 0]` & `U2 = [s <= -1, 0 <= X]` at level 0
    #     while split `[1]` has `[t <= 5]`: MUST close with level-0 `[]` labels (ZERO tainting)!
    var pr3b = Prover(ProverConfig(use_preflight_refute=False))
    pr3b.ground_only = False
    var p_sp3b = pr3b.proof.record(INF_ASSUME, [lit_t5, lit_dummy], List[ProofId](), "sp3b")
    _ = pr3b.splits.push_split(lit_t5, [lit_dummy], [lit_t5, lit_dummy], List[Int32](), p_sp3b, 1.0, True)
    var p_t5b = pr3b.proof.record(INF_CASE_SPLIT, [lit_t5], [p_sp3b], "split_left")
    pr3b.alg_clauses.append([lit_t5])
    pr3b.alg_proof_ids.append(p_t5b)
    pr3b.alg_labels.append([Int32(1)])

    var u1_lits: List[Literal] = [
        Literal(False, a3.mk_binary(SYM_LE, z3, ss3)),
        Literal(False, a3.mk_binary(SYM_LE, vx3, z3)),
    ]
    var u2_lits: List[Literal] = [
        Literal(False, a3.mk_binary(SYM_LE, ss3, m1_3)),
        Literal(False, a3.mk_binary(SYM_LE, z3, vx3)),
    ]
    var r_u1 = pr3b._admit_single_clause(a3, u1_lits^, List[Int32](), True, 1.0, INF_ASSUME, List[ProofId](), "u1").get[0]().value.copy()
    assert_false(Bool(r_u1[0]))
    var r_u2 = pr3b._admit_single_clause(a3, u2_lits^, List[Int32](), True, 1.0, INF_ASSUME, List[ProofId](), "u2").get[0]().value.copy()
    assert_true(Bool(r_u2[0]))
    assert_equal(len(r_u2[0].value()[1]), 0)

    # 3c. `_restore_clauses_list` re-registers & refutes restored `[X <= 0]`, and `_process_popped_algebraic`
    #     refutes popped `[X <= 0]` even when `given.proof_id == pre_pid` (unmodified)!
    var pr3c = Prover(ProverConfig(use_preflight_refute=False))
    pr3c.ground_only = False
    var pid_u3c = pr3c.proof.record(INF_ASSUME, [lit_xle0], List[ProofId](), "u3c")
    var rc_list3c: List[RestoredClause] = [
        RestoredClause([lit_xle0], List[Int32](), pid_u3c, 1.0, True, "goal_u")
    ]
    var rest_emp3c = pr3c._restore_clauses_list(a3, rc_list3c).get[0]().value.copy()
    assert_true(Bool(rest_emp3c))
    assert_equal(len(rest_emp3c.value()[1]), 0)
    assert_equal(len(pr3c.univ_alg_clauses), 1)

    var pr3d = Prover(ProverConfig(use_preflight_refute=False))
    pr3d.ground_only = False
    var pid_u3d = pr3d.proof.record(INF_ASSUME, [lit_xle0], List[ProofId](), "u3d")
    var cl_pop = Clause(1, [lit_xle0], List[Int32](), True, 1.0, pid_u3d, "restored")
    var pop_r = pr3d._process_popped_algebraic(a3, cl_pop).get[0]().value.copy()
    assert_false(pop_r[0])
    assert_true(Bool(pop_r[1]))
    assert_true(pop_r[1].value().is_proved())

    print("  [PASS] Round-12 #1-#3: DAG memo (_term_contains_sym/_has_non_abs_special), origin_name restore, existential univ hygiene verified")


def test_round13_unify_match_dag_univ_provenance_restore_and_retry() raises:
    """Verify Round-13 Track B fixes #1-#4 across term, rcf, and prover."""
    from metitarski.term import Subst

    # 1. `term.mojo`: `unify` & `match_term` KIND_APP pair DAG memoization handles 31-level diamond DAGs in O(V+E)!
    var a1 = TermArena()
    var vx_id = a1.intern_var("X")
    var vx1 = a1.mk_var(vx_id)
    var sa1 = a1.fresh_skolem("a")
    var d1 = vx1
    var d2 = sa1
    for _ in range(31):
        d1 = a1.mk_binary(SYM_ADD, d1, d1)
        d2 = a1.mk_binary(SYM_ADD, d2, d2)
    var su = Subst()
    assert_true(a1.unify(d1, d2, su))
    assert_true(Bool(su.get(vx_id)))
    assert_equal(su.get(vx_id).value(), sa1)

    var sm = Subst()
    assert_true(a1.match_term(d1, d2, sm))
    assert_true(Bool(sm.get(vx_id)))
    assert_equal(sm.get(vx_id).value(), sa1)

    var d1_bad = a1.mk_binary(SYM_ADD, d1, a1.mk_int(1))
    var d2_bad = a1.mk_binary(SYM_ADD, d2, a1.mk_int(2))
    var su_bad = Subst()
    assert_false(a1.unify(d1_bad, d2_bad, su_bad))
    var sm_bad = Subst()
    assert_false(a1.match_term(d1_bad, d2_bad, sm_bad))

    # 2. `rcf.mojo`: exact `last_unsat_used_smt` provenance on `check_univ_clause_false` & `check_univ_clauses_false`!
    var a2 = TermArena()
    var vx2 = a2.mk_var_named("X")
    var ss2 = a2.fresh_skolem("s")
    var z2 = a2.mk_int(0)
    var m1_2 = a2.mk_int(-1)
    var one2 = a2.mk_int(1)
    var rcf2 = RCFEngine()

    # Pure-var Z3 SAT-of-negation path:
    assert_true(rcf2.check_univ_clause_false(a2, [Literal(False, a2.mk_binary(SYM_LE, vx2, z2))], List[List[Literal]]()))
    assert_true(rcf2.last_unsat_used_smt)
    # Valid universal clause resets `last_unsat_used_smt` to False:
    assert_false(rcf2.check_univ_clause_false(a2, [Literal(False, a2.mk_binary(SYM_LE, z2, a2.mk_binary(SYM_MUL, vx2, vx2)))], List[List[Literal]]()))
    assert_false(rcf2.last_unsat_used_smt)
    # Mixed Skolem Z3 NRA path:
    var mix_u: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, vx2, z2)),
        Literal(True, a2.mk_binary(SYM_LE, ss2, z2)),
    ]
    var mix_a: List[List[Literal]] = [[Literal(False, a2.mk_binary(SYM_LE, ss2, z2))]]
    assert_true(rcf2.check_univ_clause_false(a2, mix_u, mix_a))
    assert_true(rcf2.last_unsat_used_smt)
    # Native empty clause resets `last_unsat_used_smt` to False:
    assert_true(rcf2.check_univ_clause_false(a2, List[Literal](), List[List[Literal]]()))
    assert_false(rcf2.last_unsat_used_smt)
    # Multi-clause Z3 NRA path:
    var mu1: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, z2, ss2)),
        Literal(False, a2.mk_binary(SYM_LE, vx2, z2)),
    ]
    var mu2: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, ss2, m1_2)),
        Literal(False, a2.mk_binary(SYM_LE, z2, vx2)),
    ]
    var mu2_sat: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, ss2, one2)),
        Literal(False, a2.mk_binary(SYM_LE, z2, vx2)),
    ]
    assert_true(rcf2.check_univ_clauses_false(a2, [mu1.copy(), mu2.copy()], List[List[Literal]]()))
    assert_true(rcf2.last_unsat_used_smt)
    assert_false(rcf2.check_univ_clauses_false(a2, [mu1.copy(), mu2_sat.copy()], List[List[Literal]]()))
    assert_false(rcf2.last_unsat_used_smt)

    # 3. `prover.mojo`: `_restore_clauses_list` with `[U, A]` (non-ground `U` BEFORE ground `A`) still refutes `U` against `A`!
    var pr3 = Prover(ProverConfig(use_preflight_refute=False))
    pr3.ground_only = False
    var pid_u3 = pr3.proof.record(INF_ASSUME, mix_u, List[ProofId](), "u_first")
    var pid_a3 = pr3.proof.record(INF_ASSUME, mix_a[0], List[ProofId](), "a_second")
    var batch3: List[RestoredClause] = [
        RestoredClause(mix_u.copy(), List[Int32](), pid_u3, 1.0, True, "u_first"),
        RestoredClause(mix_a[0].copy(), List[Int32](), pid_a3, 1.0, True, "a_second"),
    ]
    var emp3 = pr3._restore_clauses_list(a2, batch3).get[0]().value.copy()
    assert_true(Bool(emp3))
    assert_equal(len(emp3.value()[1]), 0)

    # 4. `prover.mojo`: oversized `is_univ_poly_clause` sets `skipped_by_alg_or_weight = True`,
    #    and `maxalg=1001` retry in `_try_waiting_empty_recovery` refutes jointly UNSAT `univ_alg_clauses`!
    var pr4 = Prover(ProverConfig(rerun_high_max_alg=True, use_preflight_refute=False))
    pr4.eff_max_alg_syms = 5
    pr4.ground_only = False
    var s_sum = a2.mk_binary(SYM_ADD, a2.mk_binary(SYM_ADD, ss2, ss2), ss2)  # 3*s (size > 5 with atom)
    var big_u1: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, z2, s_sum)),
        Literal(False, a2.mk_binary(SYM_LE, vx2, z2)),
    ]
    var big_u2: List[Literal] = [
        Literal(False, a2.mk_binary(SYM_LE, s_sum, m1_2)),
        Literal(False, a2.mk_binary(SYM_LE, z2, vx2)),
    ]
    var r4_1 = pr4._admit_single_clause(a2, big_u1.copy(), List[Int32](), True, 1.0, INF_ASSUME, List[ProofId](), "big_u1").get[0]().value.copy()
    var r4_2 = pr4._admit_single_clause(a2, big_u2.copy(), List[Int32](), True, 1.0, INF_ASSUME, List[ProofId](), "big_u2").get[0]().value.copy()
    assert_false(Bool(r4_1[0]))
    assert_false(Bool(r4_2[0]))
    assert_true(pr4.skipped_by_alg_or_weight)
    assert_equal(len(pr4.univ_alg_clauses), 0)
    # Move them from `waiting` into `active` (simulating `waiting` emptying) and trigger `maxalg=1001` retry:
    while not pr4.waiting.is_empty():
        var wopt = pr4.waiting.pop()
        pr4.active.append(wopt.take())
    var retry_unk = 0
    var out_cnt = 0
    var rec4 = pr4._try_waiting_empty_recovery(a2, False, retry_unk, out_cnt).get[0]().value.copy()
    assert_false(rec4[0])
    assert_true(Bool(rec4[1]))
    assert_true(rec4[1].value().is_proved())

    print("  [PASS] Round-13 #1-#4: unify/match DAG memo, univ RCF provenance, [U, A] restore, maxalg=1001 univ retry verified")


def test_round14_alg_skip_flags_backdemod_noop_and_lvl0_unit_retry() raises:
    """Verify Round-14 Track B fixes #1-#3 in prover.mojo."""
    # 1. All 3 ground-algebraic `eff_max_alg_syms` gates set `skipped_by_alg_or_weight = True`:
    #    Intern `a` < `b` < `c` (both lexicographically and by SymId) so KBO orients `b -> a` and `c -> b`,
    #    making `c = b` reduce to `c = a` (`symbol_count == 3 > 2`)!
    var a1 = TermArena()
    var sa = a1.fresh_skolem("a")
    var sb = a1.fresh_skolem("b")
    var sc = a1.fresh_skolem("c")
    var one = a1.mk_int(1)
    var lit_b_a = Literal(False, a1.mk_binary(SYM_EQ, sb, sa))
    var lit_c_b = Literal(False, a1.mk_binary(SYM_EQ, sc, sb))
    var lit_b_le1 = Literal(False, a1.mk_binary(SYM_LE, sb, one))

    # 1a. `rw_reduce` gate: `c = b` reduces via `b -> a` to `c = a` (`symbol_count == 3 > 2`):
    var pr1a = Prover(ProverConfig(use_preflight_refute=False))
    pr1a.eff_max_alg_syms = 2
    var p_cb = pr1a.proof.record(INF_ASSUME, [lit_c_b], List[ProofId](), "cb")
    var p_ba = pr1a.proof.record(INF_ASSUME, [lit_b_a], List[ProofId](), "ba")
    _ = pr1a.rewrites.add_unit_eq(a1, lit_c_b, p_cb, List[Int32]()).get[0]().value.copy()
    assert_false(pr1a.skipped_by_alg_or_weight)
    _ = pr1a._register_unit_rewrite_and_back_demod(a1, lit_b_a, p_ba, List[Int32]())
    assert_true(pr1a.skipped_by_alg_or_weight)

    # 1b. Back-demodulated active clause gate: active `[b <= 1]` rewrites to `[a <= 1]` (`symbol_count == 3 > 2`):
    var pr1b = Prover(ProverConfig(use_preflight_refute=False))
    pr1b.eff_max_alg_syms = 2
    var p_bl1 = pr1b.proof.record(INF_ASSUME, [lit_b_le1], List[ProofId](), "bl1")
    var p_ba2 = pr1b.proof.record(INF_ASSUME, [lit_b_a], List[ProofId](), "ba2")
    pr1b.active.append(Clause(1, [lit_b_le1], List[Int32](), True, 1.0, p_bl1, "goal"))
    assert_false(pr1b.skipped_by_alg_or_weight)
    _ = pr1b._register_unit_rewrite_and_back_demod(a1, lit_b_a, p_ba2, List[Int32]())
    assert_true(pr1b.skipped_by_alg_or_weight)

    # 1c. Post-simplification popped clause gate: popped `[b <= 1]` demodulates to `[a <= 1]` (`symbol_count == 3 > 2`):
    var pr1c = Prover(ProverConfig(use_preflight_refute=False))
    pr1c.eff_max_alg_syms = 2
    var p_ba3 = pr1c.proof.record(INF_ASSUME, [lit_b_a], List[ProofId](), "ba3")
    _ = pr1c.rewrites.add_unit_eq(a1, lit_b_a, p_ba3, List[Int32]()).get[0]().value.copy()
    var p_bl1c = pr1c.proof.record(INF_ASSUME, [lit_b_le1], List[ProofId](), "bl1c")
    var cl1c = Clause(1, [lit_b_le1], List[Int32](), True, 1.0, p_bl1c, "goal")
    assert_false(pr1c.skipped_by_alg_or_weight)
    _ = pr1c._process_popped_algebraic(a1, cl1c).get[0]().value.copy()
    assert_true(pr1c.skipped_by_alg_or_weight)

    # 2. `_register_unit_rewrite_and_back_demod`: no-op demodulation (`ecl.proof_id == old_pid`)
    #    restores active clause intact instead of dropping it via `seen_labels`!
    var a2 = TermArena()
    var sx2 = a2.fresh_skolem("x")
    var sy2 = a2.fresh_skolem("y")
    var xy = a2.mk_binary(SYM_MUL, sx2, sy2)
    var yx = a2.mk_binary(SYM_MUL, sy2, sx2)
    var lit_comm = Literal(False, a2.mk_binary(SYM_EQ, yx, xy))
    # Simplify `x*y <= 1` into its canonical arithmetic literal first so `y*x <-> x*y` is a strict no-op:
    var simp_xy = simplify_clause_arith(a2, [Literal(False, a2.mk_binary(SYM_LE, xy, a2.mk_int(1)))]).get[0]().value.copy()
    assert_true(Bool(simp_xy))
    var canon_lits = simp_xy.take()
    var pr2 = Prover(ProverConfig(use_preflight_refute=False))
    var p_act2 = pr2.proof.record(INF_ASSUME, canon_lits, List[ProofId](), "act2")
    var act2 = Clause(1, canon_lits.copy(), List[Int32](), True, 1.0, p_act2, "goal")
    pr2.seen_labels[act2.canonical_key()] = List[Int32]()
    pr2.active.append(act2.copy())
    var p_comm = pr2.proof.record(INF_ASSUME, [lit_comm], List[ProofId](), "comm")
    _ = pr2._register_unit_rewrite_and_back_demod(a2, lit_comm, p_comm, List[Int32]())
    assert_equal(len(pr2.active), 1)
    assert_equal(pr2.active[0].proof_id, p_act2)

    # 3. `_try_waiting_empty_recovery` (`maxalg=1001` retry) preserves large level-0 units from `self.units`
    #    (such as oversized algebraic `split_learn` units from `_admit_negated_left_split`)!
    var a3 = TermArena()
    var sx3 = a3.fresh_skolem("x")
    var sy3 = a3.fresh_skolem("y")
    var big3 = a3.mk_binary(SYM_ADD, sx3, sy3)  # x + y (5 nodes with `<= 0` > eff_max=4)
    var lit_u1 = Literal(False, a3.mk_binary(SYM_LE, big3, a3.mk_int(0)))   # x + y <= 0
    var lit_u2 = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(1), big3))   # 1 <= x + y
    var pr3 = Prover(ProverConfig(rerun_high_max_alg=True, use_preflight_refute=False))
    pr3.eff_max_alg_syms = 4
    var p_par3 = pr3.proof.record(INF_ASSUME, [lit_u1.negate()], List[ProofId](), "par3")
    var p_emp3 = pr3.proof.record(INF_ASSUME, List[Literal](), List[ProofId](), "emp3")
    var r_n1 = pr3._admit_negated_left_split(a3, lit_u1, List[Int32](), [p_par3, p_emp3]).get[0]().value.copy()
    var r_n2 = pr3._admit_negated_left_split(a3, lit_u2, List[Int32](), [p_par3, p_emp3]).get[0]().value.copy()
    assert_false(Bool(r_n1))
    assert_false(Bool(r_n2))
    assert_true(pr3.skipped_by_alg_or_weight)
    assert_equal(len(pr3.alg_clauses), 0)
    assert_true(pr3.waiting.is_empty())
    assert_equal(len(pr3.active), 0)
    var retry_unk3 = 0
    var out_cnt3 = 0
    var rec3 = pr3._try_waiting_empty_recovery(a3, False, retry_unk3, out_cnt3).get[0]().value.copy()
    assert_false(rec3[0])
    assert_true(Bool(rec3[1]))
    assert_true(rec3[1].value().is_proved())

    print("  [PASS] Round-14 #1-#3: ground alg skip flags, back-demod no-op preservation, lvl0 unit maxalg=1001 retry verified")


def test_product_zero_branch_preserves_guarded_clause() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var z = a.mk_int(0)
    var ctx_lit = Literal(False, a.mk_binary(SYM_LE, x, z))
    var context_false = ctx_lit.negate()
    var special = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), z))

    var normal = Prover(ProverConfig(use_preflight_refute=False))
    normal.ground_only = True
    var normal_ctx = normal.proof.record(INF_ASSUME, [ctx_lit], List[ProofId](), "ctx")
    normal.alg_clauses.append([ctx_lit])
    normal.alg_proof_ids.append(normal_ctx)
    normal.alg_labels.append(List[Int32]())
    var normal_out = normal._admit_single_clause(
        a, [context_false, special], List[Int32](), True, 1.0, INF_SPLIT, List[ProofId](), "product_split",
    ).get[0]().value.copy()
    assert_true(Bool(normal_out[1]))
    assert_equal(len(normal_out[1].value()[0]), 1)

    var guarded = Prover(ProverConfig(use_preflight_refute=False))
    guarded.ground_only = True
    var guarded_ctx = guarded.proof.record(INF_ASSUME, [ctx_lit], List[ProofId](), "ctx")
    guarded.alg_clauses.append([ctx_lit])
    guarded.alg_proof_ids.append(guarded_ctx)
    guarded.alg_labels.append(List[Int32]())
    var guarded_out = guarded._admit_single_clause(
        a, [context_false, special], List[Int32](), True, 1.0, INF_SPLIT, List[ProofId](), "product_split_zero",
    ).get[0]().value.copy()
    assert_true(Bool(guarded_out[1]))
    assert_equal(len(guarded_out[1].value()[0]), 2)

    var splitter = Prover(ProverConfig(use_preflight_refute=False))
    splitter.ground_only = True
    var inv_x = a.mk_binary(SYM_DIV, a.mk_int(1), x)
    var product = a.mk_binary(SYM_MUL, a.mk_unary(SYM_EXP, inv_x), x)
    var product_lit = Literal(False, a.mk_binary(SYM_LE, product, a.mk_int(-1)))
    var given = Clause(0, [product_lit])
    var derived = List[_DerivedClause]()
    assert_true(splitter._collect_given_inferences(a, given, False, derived).get[0]().value.copy())
    assert_true(len(derived) >= 3)
    assert_equal(derived[0].note, "product_split")
    assert_equal(derived[1].note, "product_split")
    assert_equal(derived[2].note, "product_split_zero")

    var unguarded_lit = Literal(False, a.mk_binary(
        SYM_LE, a.mk_binary(SYM_MUL, a.mk_unary(SYM_SIN, x), x), a.mk_int(1),
    ))
    var unguarded_given = Clause(0, [unguarded_lit])
    var unguarded_derived = List[_DerivedClause]()
    assert_true(splitter._collect_given_inferences(a, unguarded_given, False, unguarded_derived).get[0]().value.copy())
    assert_true(len(unguarded_derived) >= 3)
    assert_equal(unguarded_derived[2].note, "product_split")


def test_popped_clause_skips_redundant_algebraic_deletion() raises:
    var a = TermArena()
    var x = a.fresh_skolem("x")
    var z = a.mk_int(0)
    var ctx_lit = Literal(False, a.mk_binary(SYM_LE, x, z))
    var special = Literal(False, a.mk_binary(SYM_LE, a.mk_unary(SYM_SIN, x), z))
    var prover = Prover(ProverConfig(use_preflight_refute=False))
    prover.ground_only = True
    var ctx_pid = prover.proof.record(INF_ASSUME, [ctx_lit], List[ProofId](), "ctx")
    prover.alg_clauses.append([ctx_lit])
    prover.alg_proof_ids.append(ctx_pid)
    prover.alg_labels.append(List[Int32]())
    var popped_lits: List[Literal] = [ctx_lit.negate(), special]
    var popped_pid = prover.proof.record(INF_SPLIT, popped_lits, List[ProofId](), "quotient_split")
    var popped = Clause(0, popped_lits^, List[Int32](), True, 1.0, popped_pid, "quotient_split")
    var out = prover._process_popped_algebraic(a, popped).get[0]().value.copy()
    assert_true(out[0])
    assert_false(Bool(out[1]))
    assert_equal(len(popped.lits), 2)
    assert_true(prover.waiting.is_empty())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
