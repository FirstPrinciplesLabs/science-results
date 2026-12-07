# Local run notes

Run the commands below from `de-sitter-instability/`, the directory containing this file. Appendix B uses Lean. Appendix C and the nine historical Theo scripts use Python.

## Clean-directory verification on December 4, 2026

The clean build and nine-script rerun below were performed on the original companion package. Codex compared every Lean source, build input, Python script, data file and archived output with this companion-package edition byte for byte, and executed the three Appendix C scripts again from this edition.

Codex copied the package into an empty directory on arm64 macOS. The copy started with source files, archived data and no project build products. For the offline build, Codex reused the external Lean dependency caches after checking all nine revisions against the manifest. The Python runs used the existing Python 3.9.6 environment with the versions pinned in [requirements.txt](requirements.txt).

- **Lean.** Lake rebuilt all 207 paper and vendored modules. The build completed with linter warnings. The audit reported all 474 named declarations. Of these, 471 used all three standard axioms listed below, two used only `propext` and `Quot.sound`, and one used only `propext`.
- **Appendix C.** All three certificate scripts exited successfully and produced the root counts, critical coupling enclosure and growth-rate bracket listed below.
- **Historical reproduction.** All nine scripts completed in new output directories. The final mode search regenerated the exact JSON read by the Appendix C scripts.

## Environment

- Theo's original environment was Python 3.13.2 in Pyodide.
- Local Python reruns used the package versions in [requirements.txt](requirements.txt) with Python 3.9.6.
- The historical Theo scripts write output through `theo.save_artifact`. The included `local_shims/theo.py` supplies this function and writes the requested files into each run directory. The Appendix C scripts print their bounds directly.

## Python setup

With Python 3.9.6, create a virtual environment and install the tested versions.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
```

On Windows, use `.venv\Scripts\python.exe` in place of `.venv/bin/python`.
No Theo account, API key or Theo package installation is needed. Installing
dependencies requires access to a package index; the calculations run locally.

## Appendix B Lean build and axiom audit

Install Elan, then run the following commands. On a first installation, Elan and Lake need network access for the pinned toolchain and dependencies.

```sh
(
  set -e
  cd lean-paper
  lake exe cache get
  lake build
  lake env lean Axioms.lean
)
```

The toolchain is Lean 4.34.0. The manifest pins Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`. Appendix B's paths beginning with `repo/paper/lean-paper/` start at [lean-paper/](lean-paper/) in this package. Search for the declaration printed in the appendix to read its hypotheses. The audit prints the axiom dependencies of 474 declarations. An empty set or a subset of `propext`, `Classical.choice` and `Quot.sound` is expected. The third-party sources and their notices travel with the [Lean project](lean-paper/README.md).

## Appendix C interval checks

Run all three scripts with assertions enabled using the paths below. The paths in their original docstrings refer to the research workspace. The scripts share the data file and the baseline module in [lean-paper/numerics/](lean-paper/numerics/). The baseline uses the pure-Python backend of mpmath 1.3.0 with 55 decimal digits of interval precision. The growth-rate script also uses SymPy for the exact contact-term identity.

```sh
.venv/bin/python -IB lean-paper/numerics/certify_step_d.py
.venv/bin/python -B lean-paper/numerics/certify_r2_range.py
.venv/bin/python -IB lean-paper/numerics/upper_growth_location.py
```

| Script | How to read the result |
| --- | --- |
| `certify_step_d.py` | At α = 0, check the two lines labelled `root count including multiplicities`. Branch 0 (lower) gives 0 and branch 1 (upper) gives 1. The positive `raw lower-bound expression` on each branch is the boundary margin for the paper's winding argument. |
| `certify_r2_range.py` | Table 4 covers the nonreal boundary with 10 diameter intervals and 3 arc intervals on the lower branch, 15 and 3 on the upper branch, together with their conjugates. The lower real-edge coupling lies in [−1.854374912774, −1.854374912360] and is the larger of the two. The counts survive for α strictly above this critical value. At equality the lower root is on the included outer arc at *z* = 3. |
| `upper_growth_location.py` | The exact identity printed first accounts for the contact term in the earlier estimate. At α = 0 the upper-branch determinant is negative at 0.00040409469848 and positive at 0.00040409469851. The unique growing root lies strictly between them, giving *s/H* ≈ 4.040946985 × 10⁻⁴. |

These statements use the paper's homogeneous model and its band Re(*z*) > 0, |*z*| ≤ 3, with *z* = *s/H* on each branch. The analytic comparison, pole inventory and continuation in α are in Appendix C. The scripts enclose the numerical inputs to those arguments.

The baseline reads the two candidate background centers from [the archived Step D report](lean-paper/numerics/data/step_d_spectrum_report.json), encloses the backgrounds, computes the counts, and compares them with the stored counts. Its first lines print the report's SHA-256, `dcd93749e1368f2e4bf5be351e5f3974570d80f6718f2145daac917b823da1f7`.

## Historical Theo scripts

The runner adds `local_shims` to the subprocess import path and uses the same
Python interpreter that launched it. Each calculation runs in a separate
directory under `runs/`; its terminal output is captured in `console.txt`.
Theo's exported `outputs/` directories are left unchanged.

Available targets are `level2`, `level3`, `level4`, `bubble`, `mixed`, `ward`,
`contact`, `determinant`, and `modes`. Level 1 has no numerical script.
Run all nine in order, then compare the newly generated Step D report with the Appendix C input. A successful `cmp` exits silently.

```sh
.venv/bin/python run_local.py all --output-dir runs/full-check
cmp lean-paper/numerics/data/step_d_spectrum_report.json runs/full-check/modes/step_d_spectrum_report.json
```

Existing target directories are not reused. For another run, choose a new
`--output-dir`, for example `runs/second-check`. Numerical scripts can take
time; inspect their output files and `console.txt` for progress and results.
Exit code 0 means the script completed, not that every physical claim has
been certified: retain the validation statuses and limitations it reports.

## Historical script results

All nine scripts exited successfully in the October 27 reproduction and in the December 4, 2026 clean-directory rerun. The latter regenerated the Appendix C input JSON byte for byte. The Step B rows below record the intermediate Ward discrepancy and its resolution.

| Script | Result | Check |
| --- | --- | --- |
| Level 2 clock | Passed | Expected leading tail coefficient 2.8 for both dressed responses. |
| Level 3 fluid | Passed | The numerical CSV and equations file match the export byte for byte. The local stdout has one additional trailing newline. |
| Level 4 bounce | Passed | At *k* = 0.16 the outer solution bounces at *a* ≈ 0.894427191. At *k* = 0.36 it contracts to the positive integration cutoff. |
| Level 5 step 1 | Completed | The bubble calculation reports static susceptibility checks and empirical continuum refinement errors. |
| Level 5 step 2, mixed response | Diagnostic reproduced | The provisional response leaves a pure-gauge residual near −0.00844343. |
| Level 5 step 2, Ward audit | Diagnostic reproduced | The independent spectral and position-space evaluations reproduce this residual. The recorded Ward test is false at this stage. |
| Level 5 step 2, Hadamard contact | Passed | The derived contact restores the pure-gauge identity to the tested tolerance, with spectral residual about −7.16 × 10⁻¹⁸. |
| Level 5 step 3, determinant | Completed | Reconstructs the constrained determinant with the corrected contact and finds a nearby background. Step 4 performs the root search. |
| Level 5 step 4, mode search | Passed | Lower branch H = 0.997303950994231, 0 zeros in the disk. Upper branch 1 zero, at s/H = 0.000404094698495011 (e-folding time 2474.67/H). Same values as Theo's run. |

## Run order for level 5

Each script ran on its own in an empty directory, so none needs another step's output files. The logical order of the calculation is step 1, then step 2 (mixed response, Ward audit, Hadamard contact derivation), then step 3, then step 4.
