"""CLI benchmark runner for MetiTarski 2.4 `.tptp` problem files (faithful axiom-include mode)."""

from std.sys import argv
from std.time import perf_counter_ns
from metitarski import (
    TermArena, Prover, ProverConfig, ProveResult, prove_staged, parse_tptp_file,
    STATUS_PROVED, STATUS_EXHAUSTED, STATUS_LIMIT, STATUS_COUNTEREXAMPLE,
)
from metitarski.tptp import format_tstp_proof, parse_smt2_file, ParsedProblem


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
                parsed = parse_smt2_file(arena, path)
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
            if parsed.has_explicit_axioms and not force_auto:
                var prover = Prover(
                    ProverConfig(
                        max_given=1_000_000,
                        max_clauses=200_000,
                        max_alg_clause_syms=100,
                        rcf_rlimit=400_000,
                        rcf_tlimit_ms=tlimit_ms,
                        time_limit_ms=time_ms,
                        max_split_depth=100,
                        use_splitting=True,
                        use_preflight_refute=True,
                        optimize_proof=True,
                        trace=trace,
                    )
                )
                res = prover.prove(
                    arena,
                    parsed.goal_clauses,
                    use_auto_axioms=False,
                    extra_axioms=parsed.axioms,
                )
                # MetiTarski 2.4 `Resolution.sml:272`: if exhausted with `maxalg=100`, rerun with `maxalg=1000`!
                if res.status == STATUS_EXHAUSTED:
                    var elapsed_ms = Int(Float64(perf_counter_ns() - t0) / 1.0e6)
                    var rem_ms = time_ms - elapsed_ms
                    if rem_ms > 200:
                        var prover2 = Prover(
                            ProverConfig(
                                max_given=1_000_000,
                                max_clauses=200_000,
                                max_alg_clause_syms=1000,
                                rcf_rlimit=400_000,
                                rcf_tlimit_ms=tlimit_ms,
                                time_limit_ms=rem_ms,
                                max_split_depth=100,
                                use_splitting=True,
                                use_preflight_refute=False,
                                optimize_proof=True,
                            )
                        )
                        res = prover2.prove(
                            arena,
                            parsed.goal_clauses,
                            use_auto_axioms=False,
                            extra_axioms=parsed.axioms,
                        )
            else:
                res = prove_staged(arena, parsed.goal_clauses, 200, 1000, tlimit_ms, time_ms)
            var dt_ms = Float64(perf_counter_ns() - t0) / 1.0e6
            total_ms += dt_ms
            var tag: String
            if res.status == STATUS_PROVED:
                proved += 1
                tag = "PROVED   "
            elif res.status == STATUS_COUNTEREXAMPLE:
                counterex += 1
                tag = "COUNTEREX"
            elif res.status == STATUS_EXHAUSTED:
                exhausted += 1
                tag = "EXHAUSTED"
            else:
                limited += 1
                tag = "LIMIT    "
            var cone_len = len(res.proof.extract_cone(res.proof_root)) if res.is_proved() else 0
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
                print(format_tstp_proof(arena, parsed.name, res.proof, res.proof_root))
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
