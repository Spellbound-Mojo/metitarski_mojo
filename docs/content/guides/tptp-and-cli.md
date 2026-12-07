# TPTP dialect & CLI runner

MetiTarski Mojo includes an iterative parser for the MetiTarski 2.4 TPTP
dialect (`src/metitarski/tptp.mojo`) and an `-O3` command-line runner
(`src/cli/metit_bench.mojo`) for running individual `.tptp` files or full
benchmark directories.

## Supported TPTP syntax

The parser handles all 885 problems and 51 `.ax` axiom files from the
MetiTarski 2.4 distribution:

| Feature | Example | Behavior |
|---|---|---|
| Comments | `% line comment`, `/* block */` | Ignored |
| Axiom includes | `include('Axioms/exp-upper.ax').` | Loaded recursively and deduplicated relative to `--tptp-root` |
| Formulas & clauses | `fof(name, conjecture, F).`, `cnf(name, axiom, C).` | Supports `conjecture`, `negated_conjecture`, and `axiom` roles |
| Quantifiers | `! [X, Y] : F`, `? [X] : F`, `! [Y] : ? [X] : F` | Polarity-aware Skolem constants vs. universally quantified variables |
| Connectives | `~`, `&`, `\|`, `=>`, `<=>` | Converted iteratively to CNF clauses |
| Comparisons | `<=`, `<`, `>=`, `>`, `=`, `!=` | Normalized to canonical `<=` and `=` literals |
| Intervals | `X : (= a, b =)`, `X : ( a, b )`, `X : (= a, b )`, `X : ( a, b =)` | Expanded into exact `<=` / `<` bounds |
| `lgen` schema | `lgen(R, A, B)` | Expanded into paired `<=` (`R=0`) and `<` (`R=1`) axiom clauses |
| Exact numbers | `3.15`, `.22`, `1e-5`, `2.5e+2` | Parsed losslessly into exact `apn_mojo.Rational` constants |
| Precedence | `-X^2` | Parsed as `-(X^2)`, matching MetiTarski 2.4 |

## Loading TPTP files from Mojo

Use `parse_tptp_conjecture` for in-memory strings or `parse_tptp_file` for
`.tptp` files with `include('Axioms/...')`:

```mojo
from metitarski import TermArena, Prover, ProverConfig, parse_tptp_file

var arena = TermArena()
var parsed = parse_tptp_file(arena, "/path/to/metit-2.4/tptp/Problems/exp-problem-1.tptp")
var prover = Prover(ProverConfig(max_given=100_000, time_limit_ms=10_000))
var res = prover.prove(
    arena,
    parsed.goal_clauses,
    use_auto_axioms=not parsed.has_explicit_axioms,
    extra_axioms=parsed.axioms,
).get[0]().value.copy()
```

When `tptp_root` is omitted, `parse_tptp_file` uses the parent of the problem
directory (`<tptp_root>/Problems/<file>.tptp -> <tptp_root>`), matching the
standard MetiTarski layout.

For untrusted in-memory input, `parse_tptp_conjecture_checked` returns
`TPTPParseResult` instead of raising. `TPTPUnexpectedCharacter`,
`TPTPUnterminatedComment`, and `TPTPUnterminatedString` carry a
`TPTPSourceLocation` with a byte offset and one-based line/column. Use
`tptp_error_location` and `tptp_error_message` to inspect an error. Other grammar
failures currently use `TPTPParserFailure`; their location migration is a later
step. The original `parse_tptp_conjecture` remains the raising compatibility API.

## Running `build/metit_bench`

Build the `-O3` CLI binary once:

```sh
pixi run build-bench
```

Run it on one or more `.tptp` files:

```sh
./build/metit_bench [--time SEC] [--tlimit MS] [--tptp-root DIR] [--auto-axioms] [--parse-only] <file1.tptp> ...
```

| Flag | Default | Meaning |
|---|---|---|
| `--time SEC` | `10.0` | Per-problem wall-clock budget in seconds |
| `--tlimit MS` | `500` | Per-query Z3 timeout in milliseconds |
| `--tptp-root DIR` | auto (`../..`) | Root directory containing `Axioms/*.ax` |
| `--auto-axioms` | off | Ignore included `.ax` files and use built-in auto-included axioms |
| `--parse-only` | off | Parse files and includes without running the prover |

In `include('Axioms/...')` mode, `metit_bench` starts with
`max_alg_clause_syms=100` and automatically retries with
`max_alg_clause_syms=1000` if the first pass exhausts with time left.

## Running a directory of problems in parallel

```sh
pixi run python3 tests/benchmarks/run_tptp_suite.py \
  /path/to/metit-2.4/tptp/Problems \
  --time 10.0 --tlimit 1000 --workers 8
```

Useful flags:

- `--bin PATH` — path to the `metit_bench` binary (default `build/metit_bench`)
- `--workers N` — worker process pool size
- `--limit N` — run only the first `N` problems
- `--dump-failures FILE` — save non-`PROVED` lines to a file
- `--parse-only` — check parsing across the directory without proving
