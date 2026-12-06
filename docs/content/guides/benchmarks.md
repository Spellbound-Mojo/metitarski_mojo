# Benchmarks

We evaluate MetiTarski Mojo on the standard **885-problem**
[MetiTarski 2.4](https://www.cl.cam.ac.uk/~lp15/papers/Arith/) TPTP benchmark
suite using a 10-second per-problem timeout and a 1,000 ms per-query Z3 limit:

```sh
pixi run build-bench
pixi run python3 tests/benchmarks/run_tptp_suite.py \
  /path/to/metit-2.4/tptp/Problems \
  --time 10.0 --tlimit 1000 --workers 8
```

## Post-refactoring regression result

At commit `a082c6a`, the full suite completed with a **15-second** per-problem
wall-clock limit, a 1,000 ms per-query Z3 limit, and eight workers:

| Outcome | Problems |
|---|---:|
| **PROVED** | **664 / 885 (75.0%)** |
| EXHAUSTED | 40 |
| LIMIT | 181 |
| ERROR / CRASH / TIMEOUT | 0 |

All 885 problem statuses exactly matched the previous 15-second baseline
(`664` proved, `40` exhausted, `181` limited). Total eight-worker wall time was
435.4 seconds.

## Summary results

| Metric | MetiTarski Mojo | Original MetiTarski 2.4 (Poly/ML + Z3 5.3.3) |
|---|---:|---:|
| Problems proved (`885` total) | **663 / 885 (`74.9%`)** | 520 / 885 (`58.8%`) |
| Coverage of Original's 520 proofs | **513 / 520 (`98.7%`)** | 520 / 520 (`100%`) |
| TPTP and `.ax` files parsed | **885 / 885 (`100%`)** | 885 / 885 (`100%`) |
| Crashes or hard hangs | **0** | 0 |

## Notes on the comparison

- All 885 problems and 51 `.ax` axiom files parse without errors, including
  `include('Axioms/...')`, interval membership (`t : (= a, b =)`), leading-dot
  decimals, and universal/existential quantifiers.
- A few problems in the benchmark suite rely on totalizing division by zero
  (`x / 0 = 0`) or crossing an interior pole. MetiTarski Mojo intentionally
  refuses to prove unguarded goals with interior poles or undefined divisions;
  see [Soundness & verification](../start/soundness.md) for details.
- For CLI runner flags (`--time`, `--tlimit`, `--workers`, `--parse-only`), see
  [TPTP & CLI runner](tptp-and-cli.md).
