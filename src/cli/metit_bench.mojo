"""CLI benchmark runner for MetiTarski 2.4 `.tptp` problem files (faithful axiom-include mode)."""

from std.sys import argv
from std.time import perf_counter_ns
from fp.adt import Choice
from fp.data import Result
from metitarski import (
    TermArena, Prover, ProverConfig, ProveResult, ProveOutcome, ProofLimit,
    KBOFailure, kbo_error_message,
    prove_staged, parse_tptp_file,
    prove_result_status, prove_result_proof_root, prove_result_proof,
    STATUS_PROVED, STATUS_EXHAUSTED, STATUS_COUNTEREXAMPLE,
)
from metitarski.clause import Literal, ProofId, MTProof
from metitarski.axioms import AxiomDef
from metitarski.rcf import RCFStats
from metitarski.tptp import format_tstp_proof, parse_smt2_file, ParsedProblem


def _prove_one_goal(
    mut arena: TermArena,
    goal_clauses: List[List[Literal]],
    axioms: List[AxiomDef],
    use_explicit: Bool,
    tlimit_ms: Int,
    rem_ms: Int,
    trace: Bool,
) raises -> Result[ProveResult, KBOFailure]:
    if use_explicit:
        var t_start = perf_counter_ns()
        var prover = Prover(
            ProverConfig(
                max_given=1_000_000,
                max_clauses=200_000,
                max_alg_clause_syms=100,
                rcf_rlimit=400_000,
                rcf_tlimit_ms=tlimit_ms,
                time_limit_ms=rem_ms,
                max_split_depth=100,
                use_splitting=True,
                use_preflight_refute=True,
                optimize_proof=True,
                trace=trace,
            )
        )
        var res = prover.prove(
            arena,
            goal_clauses,
            use_auto_axioms=False,
            extra_axioms=axioms,
        )
        # MetiTarski 2.4 `Resolution.sml:272`: if exhausted with `maxalg=100`, rerun with `maxalg=1000`!
        if res.is_ok() and prove_result_status(res.get[0]().value) == STATUS_EXHAUSTED:
            var elapsed_ms = Int(Float64(perf_counter_ns() - t_start) / 1.0e6)
            var rem2_ms = rem_ms - elapsed_ms
            if rem2_ms > 200:
                var prover2 = Prover(
                    ProverConfig(
                        max_given=1_000_000,
                        max_clauses=200_000,
                        max_alg_clause_syms=1000,
                        rcf_rlimit=400_000,
                        rcf_tlimit_ms=tlimit_ms,
                        time_limit_ms=rem2_ms,
                        max_split_depth=100,
                        use_splitting=True,
                        use_preflight_refute=False,
                        optimize_proof=True,
                    )
                )
                res = prover2.prove(
                    arena,
                    goal_clauses,
                    use_auto_axioms=False,
                    extra_axioms=axioms,
                )
        return res^
    return prove_staged(arena, goal_clauses, 200, 1000, tlimit_ms, rem_ms)


def main() raises:
    var args = argv()
    if len(args) < 2:
        print("Usage: metit_bench [--time SEC] [--tlimit MS] [--tptp-root DIR] [--auto-axioms] [--parse-only] [--tstp] [--stats] [--trace] <file1.tptp|file1.smt2> ...")
        return

    var time_ms = 10_000
    var tlimit_ms = 500
    var tptp_root = String("")
    var force_auto = False
    var parse_only = False
    var show_stats = False
    var show_tstp = False
    var trace = False
    var files = List[String]()
    var i = 1
    while i < len(args):
        var a = String(args[i])
        if a == "--time" and i + 1 < len(args):
            time_ms = Int(Float64(String(args[i + 1])) * 1000.0)
            i += 2
        elif a == "--tlimit" and i + 1 < len(args):
            tlimit_ms = Int(String(args[i + 1]))
            i += 2
        elif a == "--tptp-root" and i + 1 < len(args):
            tptp_root = String(args[i + 1])
            i += 2
        elif a == "--auto-axioms":
            force_auto = True
            i += 1
        elif a == "--parse-only":
            parse_only = True
            i += 1
        elif a == "--stats":
            show_stats = True
            i += 1
        elif a == "--tstp":
            show_tstp = True
            i += 1
        elif a == "--trace":
            trace = True
            i += 1
        else:
            files.append(a)
            i += 1

    var proved = 0
    var counterex = 0
    var exhausted = 0
    var limited = 0
    var errors = 0
    var total_ms: Float64 = 0.0

    for fi in range(len(files)):
        var path = files[fi]
        var t0 = perf_counter_ns()
        try:
            var arena = TermArena()
            var parsed: ParsedProblem
            if path.endswith(".smt2"):
                parsed = parse_smt2_file(arena, path, tptp_root)
            else:
                parsed = parse_tptp_file(arena, path, tptp_root)
            for wi in range(len(parsed.warnings)):
                print("  ", parsed.warnings[wi])
            if parse_only:
                var dt_ms = Float64(perf_counter_ns() - t0) / 1.0e6
                print(
                    "PARSED   |", parsed.name,
                    "| goals:", len(parsed.goal_clauses),
                    "| axioms:", len(parsed.axioms),
                    "| ms:", Int(dt_ms),
                )
                continue

            var res: ProveResult
            var subgoal_proofs = List[Tuple[MTProof, ProofId]]()
            var use_explicit = parsed.has_explicit_axioms and not force_auto
            if len(parsed.subgoal_clauses) > 1:
                # Faithful MetiTarski 2.4 `Tptp.sml:1601`: solve each split subgoal
                # independently; conjecture is proved iff ALL subgoals are proved.
                var agg_given = 0
                var agg_gen = 0
                var agg_splits = 0
                var agg_bt = 0
                var agg_stats = RCFStats()
                var last_outcome: Choice[ProveOutcome] = ProofLimit()
                for si in range(len(parsed.subgoal_clauses)):
                    var elapsed_ms = Int(Float64(perf_counter_ns() - t0) / 1.0e6)
                    var rem_ms = time_ms - elapsed_ms
                    if rem_ms <= 0:
                        last_outcome = ProofLimit()
                        break
                    var sres_result = _prove_one_goal(
                        arena,
                        parsed.subgoal_clauses[si],
                        parsed.axioms,
                        use_explicit,
                        tlimit_ms,
                        rem_ms,
                        trace,
                    )
                    if sres_result.is_err():
                        raise Error(kbo_error_message(sres_result.get[1]().value))
                    var sres = sres_result.get[0]().value.copy()
                    agg_given += sres.given_steps
                    agg_gen += sres.clauses_generated
                    agg_splits += sres.total_splits
                    agg_bt += sres.total_backtracks
                    agg_stats.queries += sres.rcf_stats.queries
                    agg_stats.model_hits += sres.rcf_stats.model_hits
                    agg_stats.cache_hits += sres.rcf_stats.cache_hits
                    agg_stats.icp_unsats += sres.rcf_stats.icp_unsats
                    agg_stats.sturm_unsats += sres.rcf_stats.sturm_unsats
                    agg_stats.smt_calls += sres.rcf_stats.smt_calls
                    agg_stats.smt_unsats += sres.rcf_stats.smt_unsats
                    agg_stats.smt_sats += sres.rcf_stats.smt_sats
                    agg_stats.smt_unknowns += sres.rcf_stats.smt_unknowns
                    agg_stats.cad_ns += sres.rcf_stats.cad_ns
                    agg_stats.smt_ns += sres.rcf_stats.smt_ns
                    agg_stats.min_ns += sres.rcf_stats.min_ns
                    last_outcome = sres.outcome.copy()
                    var current_proof = prove_result_proof(sres)
                    if sres.is_proved():
                        subgoal_proofs.append((current_proof.value().copy(), prove_result_proof_root(sres)))
                    else:
                        break
                res = ProveResult(
                    last_outcome^,
                    agg_given,
                    agg_gen,
                    agg_splits,
                    agg_bt,
                    agg_stats,
                )
            else:
                var res_result = _prove_one_goal(
                    arena,
                    parsed.goal_clauses,
                    parsed.axioms,
                    use_explicit,
                    tlimit_ms,
                    time_ms,
                    trace,
                )
                if res_result.is_err():
                    raise Error(kbo_error_message(res_result.get[1]().value))
                res = res_result.get[0]().value.copy()
                if res.is_proved():
                    var proved = prove_result_proof(res)
                    subgoal_proofs.append((proved.value().copy(), prove_result_proof_root(res)))
            var dt_ms = Float64(perf_counter_ns() - t0) / 1.0e6
            total_ms += dt_ms
            var tag: String
            if prove_result_status(res) == STATUS_PROVED:
                proved += 1
                tag = "PROVED   "
            elif prove_result_status(res) == STATUS_COUNTEREXAMPLE:
                counterex += 1
                tag = "COUNTEREX"
            elif prove_result_status(res) == STATUS_EXHAUSTED:
                exhausted += 1
                tag = "EXHAUSTED"
            else:
                limited += 1
                tag = "LIMIT    "
            var cone_len = 0
            if res.is_proved():
                for spi in range(len(subgoal_proofs)):
                    cone_len += len(subgoal_proofs[spi][0].extract_cone(subgoal_proofs[spi][1]))
            print(
                tag, "|", parsed.name,
                "| ms:", Int(dt_ms),
                "| given:", res.given_steps,
                "| splits:", res.total_splits,
                "| proof:", cone_len,
                "| smt:", res.rcf_stats.smt_calls,
                "| sturm:", res.rcf_stats.sturm_unsats,
                "| ax:", len(parsed.axioms),
            )
            if show_tstp and res.is_proved():
                if len(subgoal_proofs) == 1:
                    print(format_tstp_proof(arena, parsed.name, subgoal_proofs[0][0], subgoal_proofs[0][1]))
                else:
                    for spi in range(len(subgoal_proofs)):
                        print(
                            format_tstp_proof(
                                arena,
                                String(parsed.name, "_subgoal_", spi),
                                subgoal_proofs[spi][0],
                                subgoal_proofs[spi][1],
                            )
                        )
            if show_stats:
                print(
                    "  STATS | gen:", res.clauses_generated,
                    "| bt:", res.total_backtracks,
                    "| q:", res.rcf_stats.queries,
                    "| mhit:", res.rcf_stats.model_hits,
                    "| chit:", res.rcf_stats.cache_hits,
                    "| icp:", res.rcf_stats.icp_unsats,
                    "| smt_u/s/unk:", res.rcf_stats.smt_unsats, "/", res.rcf_stats.smt_sats, "/", res.rcf_stats.smt_unknowns,
                    "| cad_ms:", res.rcf_stats.cad_ns // 1_000_000,
                    "| smt_ms:", res.rcf_stats.smt_ns // 1_000_000,
                    "| min_ms:", res.rcf_stats.min_ns // 1_000_000,
                )
        except e:
            errors += 1
            print("ERROR    |", path, "|", String(e))

    print("------------------------------------------------------------")
    print(
        "Summary:", len(files), "problems | PROVED:", proved,
        "| COUNTEREX:", counterex,
        "| EXHAUSTED:", exhausted, "| LIMIT:", limited, "| ERROR:", errors,
        "| total_ms:", Int(total_ms),
    )
