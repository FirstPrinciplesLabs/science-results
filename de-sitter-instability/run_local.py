"""Run unchanged Theo exports locally, with separate artifact directories."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SCRIPTS = {
    "level2": "level2-clock/code/relational_clock_tail_verification.py",
    "level3": "level3-fluid/code/kelvin_threshold_numerical_verification.py",
    "level4": "level4-bounce/code/frw_numerical_check.py",
    "bubble": "level5-two-universes/step1-composite-bubble/code/spectral_bubble_python_check_v3.py",
    "mixed": "level5-two-universes/step2-mixed-response/code/mixed_de_sitter_response_b_v3.py",
    "ward": "level5-two-universes/step2-mixed-response/code/ward_consistent_bubble_audit.py",
    "contact": "level5-two-universes/step2-mixed-response/code/hadamard_weyl_contact_derivation.py",
    "determinant": "level5-two-universes/step3-determinant/code/constrained_de_sitter_determinant_v2.py",
    "modes": "level5-two-universes/step4-mode-search/code/complex_de_sitter_mode_search_v3.py",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["all", *SCRIPTS])
    parser.add_argument("--output-dir", type=Path, default=ROOT / "runs")
    args = parser.parse_args()
    output_root = args.output_dir.resolve()
    env = os.environ.copy()
    shim = str(ROOT / "local_shims")
    env["PYTHONPATH"] = shim + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["MPLBACKEND"] = "Agg"
    targets = SCRIPTS if args.target == "all" else [args.target]
    for target in targets:
        run_dir = output_root / target
        # Refuse reuse so stale artifacts cannot be mistaken for new results.
        run_dir.mkdir(parents=True, exist_ok=False)
        env["MPLCONFIGDIR"] = str(run_dir / "matplotlib-cache")
        print(f"Running {target}; output: {run_dir}", flush=True)
        with (run_dir / "console.txt").open("w", encoding="utf-8") as log:
            result = subprocess.run(
                [sys.executable, "-B", str(ROOT / SCRIPTS[target])],
                cwd=run_dir, env=env, stdout=log, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            print(f"Failed ({result.returncode}); see {run_dir / 'console.txt'}", file=sys.stderr)
            return result.returncode
        print(f"Finished {target} (exit code 0).", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
