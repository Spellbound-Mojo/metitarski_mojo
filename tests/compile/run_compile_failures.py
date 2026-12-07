#!/usr/bin/env python3
"""Verify that invalid closed-outcome access and unchecked construction do not compile."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile


CASES = {
    "prove_result_status.mojo": "result.status",
    "prove_result_proof.mojo": "result.proof",
    "engine_outcome_recipe.mojo": "outcome.recipe",
    "prover_accepts_validation_result.mojo": "validate_prover_config",
    "solver_accepts_validation_result.mojo": "validate_prover_config",
}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mojo", default="mojo", help="Mojo compiler executable")
    parser.add_argument(
        "--z3-src",
        type=Path,
        default=Path(__file__).resolve().parents[2].parent / "z3_mojo" / "src",
        help="Path to the z3_mojo source package directory",
    )
    args = parser.parse_args()

    fixture_dir = Path(__file__).resolve().parent
    project_root = fixture_dir.parents[1]
    failures = []
    with tempfile.TemporaryDirectory(prefix="metitarski-compile-fail-") as output_dir:
        for filename, expected_source in CASES.items():
            fixture = fixture_dir / filename
            output = Path(output_dir) / filename.removesuffix(".mojo")
            command = [
                args.mojo,
                "build",
                "-I",
                str(project_root / "src"),
                "-I",
                str(project_root / "third_party" / "fp_mojo" / "src"),
                "-I",
                str(args.z3_src),
                str(fixture),
                "-o",
                str(output),
            ]
            try:
                completed = subprocess.run(
                    command,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
            except subprocess.TimeoutExpired:
                failures.append(filename)
                print(f"FAIL {filename}: compiler exceeded 120 seconds")
                continue

            diagnostics = completed.stdout + completed.stderr
            has_compiler_error = "error:" in diagnostics
            has_expected_source = re.search(re.escape(expected_source), diagnostics) is not None
            if completed.returncode == 0 or not has_compiler_error or not has_expected_source:
                failures.append(filename)
                print(f"FAIL {filename}")
                print(diagnostics.rstrip())
                if completed.returncode == 0:
                    print("The invalid fixture compiled successfully.")
                elif not has_expected_source:
                    print(f"Diagnostics did not identify {expected_source!r}.")
            else:
                print(f"PASS {filename}: rejected at {expected_source}")

    print(f"\nCompile-fail summary: {len(CASES) - len(failures)}/{len(CASES)} passed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
