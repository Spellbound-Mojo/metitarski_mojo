"""Compile and run every Mojo example in docs/examples/."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = ROOT / "docs" / "examples"


def main():
    examples = sorted(EXAMPLES_DIR.glob("*.mojo"))
    if not examples:
        sys.exit(f"No .mojo examples found in {EXAMPLES_DIR}")
    for path in examples:
        rel = path.relative_to(ROOT)
        print(f"==> Running {rel}", flush=True)
        subprocess.run(
            ["mojo", "run", "-I", "src", "-I", "third_party/fp_mojo/src", "-I", "../z3_mojo/src", str(rel)],
            cwd=ROOT,
            check=True,
        )
    print(f"All {len(examples)} documentation examples passed.")


if __name__ == "__main__":
    main()
