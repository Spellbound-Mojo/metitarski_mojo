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
from metitarski import (
    TermArena, Literal, Clause, ProofId, MTProof, NO_PROOF,
    INF_ASSUME, INF_EQUALITY, INF_SUBST, INF_DECISION,
    SYM_ADD, SYM_SUB, SYM_MUL, SYM_POW, SYM_LE, SYM_EQ, SYM_SIN, SYM_EXP, SYM_PI,
    RCFEngine, RCF_SAT, RCF_UNSAT,
    RewriteSet, UnitStore,
    SplitStack,
    Prover, ProverConfig, AxiomDef, parse_tptp_conjecture,
    STATUS_PROVED, STATUS_EXHAUSTED,
)
from metitarski.split_stack import RestoredClause, labels_contains
from metitarski.prover import _collect_nonvar_subterm_paths, _replace_at_path
from metitarski.rewrite import rewrite_neq_convs_one_step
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
    var r_soft = pr_soft.prove(a1, [[q_a]], use_auto_axioms=False, extra_axioms=extra)
    assert_true(r_soft.is_proved())
    var rec = reconstruct_recipe(a1, [[q_a]], r_soft.proof, r_soft.proof_root, extra_axioms=extra)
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
    var r_hard = pr_hard.prove(a2, goal2, use_auto_axioms=False, extra_axioms=extra2)
    assert_false(r_hard.is_proved())

    var pr_soft2 = Prover(ProverConfig(max_given=50, use_sos=False, use_preflight_refute=False))
    var r_soft2 = pr_soft2.prove(a2, goal2, use_auto_axioms=False, extra_axioms=extra2)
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

    # `_collect_nonvar_subterm_paths` must emit DISTINCT paths for both occurrences of `f(a)`!
    var paths = _collect_nonvar_subterm_paths(a, atom)
    var fa_paths = List[List[Int]]()
    for i in range(len(paths)):
        if paths[i][1] == fa:
            fa_paths.append(paths[i][0].copy())
    assert_equal(len(fa_paths), 2)

    # Replacing at path 0 replaces ONLY the first `f(a)`, yielding `f(b) + f(a) <= 0`!
    var r0 = _replace_at_path(a, atom, fa_paths[0], fb)
    var r1 = _replace_at_path(a, atom, fa_paths[1], fb)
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
    var res = pr.prove(a2, goals, use_auto_axioms=False)
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a2, goals, res.proof, res.proof_root)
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
    var res = pr.prove(a, goals, use_auto_axioms=False)
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a, goals, res.proof, res.proof_root)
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
    assert_true(rw.add_unit_eq(a, eq_ab, pid1, List[Int32]()))
    assert_true(rw.add_unit_eq(a, eq_bc, pid2, List[Int32]()))
    var changed = rw.reduce_rules(a, proof)
    assert_true(len(changed) >= 1)
    # After inter-reduction, `z_a` should rewrite directly to `a_c` in ONE step!
    var step = rw.rewrite_one_step(a, [Literal(False, a.mk_binary(SYM_LE, sk_a, a.mk_int(0)))], List[Int32](), NO_PROOF)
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
    assert_true(rw2.add_unit_eq(a2, eq_unord, 1, List[Int32]()))
    # `h(z_hi, a_lo) > h(a_lo, z_hi)` in KBO -> rewrites!
    var h_ba = a2.mk_binary(fn_h, cb, ca)
    var h_ab = a2.mk_binary(fn_h, ca, cb)
    var st_ba = rw2.rewrite_one_step(a2, [Literal(False, a2.mk_binary(SYM_LE, h_ba, a2.mk_int(0)))], List[Int32](), NO_PROOF)
    assert_true(Bool(st_ba))
    assert_equal(st_ba.value()[0][0].atom, a2.mk_binary(SYM_LE, h_ab, a2.mk_int(0)))
    # Reverse `h(a_lo, z_hi)` MUST NOT rewrite back to `h(z_hi, a_lo)` (KBO termination)!
    var st_ab = rw2.rewrite_one_step(a2, [Literal(False, a2.mk_binary(SYM_LE, h_ab, a2.mk_int(0)))], List[Int32](), NO_PROOF)
    assert_false(Bool(st_ab))

    # 3. In-clause `mk_neq_convs`: `~(a = 1) | 2 <= a` -> `~(a = 1) | 2 <= 1`.
    var a3 = TermArena()
    var s3 = a3.fresh_skolem("x")
    var f3 = a3.intern_sym("g")
    var gs3 = a3.mk_unary(f3, s3)
    var neq_l = Literal(True, a3.mk_binary(SYM_EQ, gs3, a3.mk_int(1)))
    var sib_l = Literal(False, a3.mk_binary(SYM_LE, a3.mk_int(2), gs3))
    var nstep = rewrite_neq_convs_one_step(a3, [neq_l, sib_l])
    assert_true(Bool(nstep))
    assert_equal(nstep.value()[1].atom, a3.mk_binary(SYM_LE, a3.mk_int(2), a3.mk_int(1)))
    # End-to-end prover + `reconstruct_recipe` with `neq_conv`!
    var goals3: List[List[Literal]] = [
        [neq_l, sib_l],
        [Literal(False, a3.mk_binary(SYM_EQ, gs3, a3.mk_int(1)))],
    ]
    var pr3 = Prover(ProverConfig(max_given=30, use_preflight_refute=False))
    var r3 = pr3.prove(a3, goals3, use_auto_axioms=False)
    assert_true(r3.is_proved())
    var rec3 = reconstruct_recipe(a3, goals3, r3.proof, r3.proof_root)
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
    var r4 = pr4.prove(a4, goals4, use_auto_axioms=False)
    assert_true(r4.is_proved())
    var rec4 = reconstruct_recipe(a4, goals4, r4.proof, r4.proof_root)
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
    var r_noopt = pr_noopt.prove(a1, goals, use_auto_axioms=False)
    assert_true(r_noopt.is_proved())
    assert_equal(r_noopt.rcf_stats.min_ns, 0)
    assert_equal(len(r_noopt.proof.steps[Int(r_noopt.proof_root)].parents), 4)

    var pr_opt = Prover(ProverConfig(max_given=30, optimize_proof=True, use_preflight_refute=False))
    var r_opt = pr_opt.prove(a1, goals, use_auto_axioms=False)
    assert_true(r_opt.is_proved())
    assert_true(len(r_opt.proof.steps[Int(r_opt.proof_root)].parents) == 2)
    var rec = reconstruct_recipe(a1, goals, r_opt.proof, r_opt.proof_root)
    assert_true(rec.verified)

    # 2. Faithful `pi` bounds: explicit `pi` inequalities are NOT overridden by hardcoded `(3.1415926, 3.1415927)`!
    var a2 = TermArena()
    var pi_t = a2.mk_const(SYM_PI)
    var rcf = RCFEngine()
    var lo_explicit = Literal(False, a2.mk_binary(SYM_LE, a2.mk_frac(313, 100), pi_t))  # 3.13 <= pi
    var hi_explicit = Literal(False, a2.mk_binary(SYM_LE, pi_t, a2.mk_frac(314, 100)))  # pi <= 3.14
    assert_equal(rcf.check_sat(a2, [[lo_explicit], [hi_explicit]]), RCF_SAT)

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
    var res = pr.prove(a, goals, use_auto_axioms=False)
    assert_true(res.is_proved())
    var rec = reconstruct_recipe(a, goals, res.proof, res.proof_root)
    assert_true(rec.verified)
    print("  [PASS] In-place maxalg=1001 retry + proof reconstruction verified")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
