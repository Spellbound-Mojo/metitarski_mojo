#!/usr/bin/env python3
"""Parallel benchmark runner for MetiTarski 2.4 `.tptp` problem suites using `-O3` `build/metit_bench`."""

import argparse
import concurrent.futures
import glob
import os
import subprocess
import sys
import time
from collections import defaultdict


def run_one(args_tuple):
    bench_bin, path, time_s, timeout_s, tlimit, extra_flags = args_tuple
    t0 = time.perf_counter()
    try:
        cmd = [bench_bin, "--time", str(time_s), "--tlimit", str(tlimit)] + extra_flags + [path]
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        dt = (time.perf_counter() - t0) * 1000.0
        for line in proc.stdout.splitlines():
            for status in ("PROVED", "COUNTEREX", "EXHAUSTED", "LIMIT", "ERROR", "PARSED"):
                if line.startswith(status):
                    return (path, status, dt, line)
        return (path, "CRASH", dt, proc.stderr.strip()[:200])
    except subprocess.TimeoutExpired:
        dt = (time.perf_counter() - t0) * 1000.0
        return (path, "TIMEOUT", dt, f"TIMEOUT > {timeout_s}s")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("problems_dir", help="Directory containing .tptp problem files")
    ap.add_argument("--bin", default="build/metit_bench", help="Path to compiled metit_bench binary")
    ap.add_argument("--time", type=float, default=10.0, help="Per-problem prover wall budget (seconds)")
    ap.add_argument("--timeout", type=float, default=0.0, help="Hard process kill timeout (defaults to time + 2.0s)")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--limit", type=int, default=0, help="Optional cap on number of problems (0 = all)")
    ap.add_argument("--tlimit", type=int, default=500, help="Per-query Z3 timeout (ms)")
    ap.add_argument("--auto-axioms", action="store_true", help="Ignore TPTP includes and use built-in auto axioms")
    ap.add_argument("--parse-only", action="store_true", help="Only parse all .tptp files + includes")
    ap.add_argument("--dump-failures", default="", help="Optional path to save non-PROVED lines")
    args = ap.parse_args()

    timeout_s = args.timeout if args.timeout > 0 else (args.time + 2.5)
    extra_flags = []
    if args.auto_axioms:
        extra_flags.append("--auto-axioms")
    if args.parse_only:
        extra_flags.append("--parse-only")

    files = sorted(
        p for p in glob.glob(os.path.join(args.problems_dir, "*.tptp"))
        if not os.path.basename(p).startswith("._")
    )
    if args.limit > 0:
        files = files[: args.limit]
    if not files:
        print("No .tptp files found in", args.problems_dir, file=sys.stderr)
        sys.exit(1)

    t_start = time.perf_counter()
    counts = defaultdict(int)
    by_family = defaultdict(lambda: defaultdict(int))
    proved_times = []
    failures = []

    jobs = [(args.bin, p, args.time, timeout_s, args.tlimit, extra_flags) for p in files]
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for path, status, dt_ms, line in ex.map(run_one, jobs):
            counts[status] += 1
            fam = os.path.basename(path).split("-")[0]
            by_family[fam][status] += 1
            if status == "PROVED":
                proved_times.append(dt_ms)
            elif status != "PARSED":
                failures.append((status, os.path.basename(path), line))

    wall = time.perf_counter() - t_start
    total = len(files)
    proved = counts["PROVED"]
    pct = 100.0 * proved / total if total else 0.0
    print(f"=== MetiTarski Mojo Faithful Benchmark ({total} problems, time={args.time}s, workers={args.workers}) ===")
    if args.parse_only:
        print(f"PARSED: {counts['PARSED']}/{total} | ERROR: {counts['ERROR']} | CRASH: {counts['CRASH']} | wall={wall:.1f}s")
    else:
        print(
            f"PROVED: {proved}/{total} ({pct:.1f}%) | "
            f"EXHAUSTED: {counts['EXHAUSTED']} | LIMIT: {counts['LIMIT']} | "
            f"TIMEOUT: {counts['TIMEOUT']} | COUNTEREX: {counts['COUNTEREX']} | "
            f"ERROR: {counts['ERROR']} | CRASH: {counts['CRASH']}"
        )
        if proved_times:
            proved_times.sort()
            med = proved_times[len(proved_times) // 2]
            p90 = proved_times[int(0.9 * (len(proved_times) - 1))]
            print(f"Proved latency: median={med:.1f} ms | p90={p90:.1f} ms | total_wall={wall:.1f} s")
        print("\nFamilies (>= 5 problems):")
        for fam in sorted(by_family.keys()):
            fc = by_family[fam]
            ft = sum(fc.values())
            if ft >= 5:
                fp = fc["PROVED"]
                print(
                    f"  {fam:16s}: {fp:3d}/{ft:3d} ({100.0*fp/ft:5.1f}%)  "
                    f"[EXH={fc['EXHAUSTED']} LIM={fc['LIMIT']} TO={fc['TIMEOUT']} ERR={fc['ERROR']}]"
                )

    if args.dump_failures:
        with open(args.dump_failures, "w") as out:
            for st, bn, ln in failures:
                out.write(f"{st:9s} | {bn:45s} | {ln}\n")
        print(f"\nSaved {len(failures)} non-proved lines to {args.dump_failures}")


if __name__ == "__main__":
    main()
