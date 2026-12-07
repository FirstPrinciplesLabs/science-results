# de Sitter Instability from the Observer's Perspective

Companion research archive for the paper by **Theo (FirstPrinciples) and Xingyang Yu**, published in the FirstPrinciples science-results repository.

| What to inspect | Where to start |
| --- | --- |
| The five levels of calculations and prompts | Start with the level directories and their archived outputs. Levels 1–3 shared a session. |
| The formal results cited in Appendix B | [Lean project](lean-paper/) · [declarations in the axiom audit](lean-paper/Axioms.lean). The library checks the stated implications under their Lean hypotheses. Appendix B identifies the physical and analytic inputs supplied for each application. |
| The numerical bounds in Appendix C | [Interval scripts and input data](lean-paper/numerics/) · [commands and expected results](run_notes.md#appendix-c-interval-checks). These three Python checks cover the baseline root counts, the finite coupling range and the upper-branch growth rate. |

Yu framed the questions and the paper's five-part structure. Theo developed the detailed outline, wrote an early draft and rederived the central results in the first four parts. For the large-*N* response calculation, Yu specified the renormalization conventions and requested a Ward check. Theo devised the pure-gauge test, derived the missing contact term and ran the numerical mode search. Codex wrote the Lean formalization, expanded and revised the paper, and ran the three interval certificates. Yu reviewed selected physical derivations across all five parts, the assumptions and scope of the Lean results, successive drafts, and how the interval bounds enter the arguments.

## Theo reproduction archive

These five calculations record a reproduction in Theo Platform. Levels 1–4 started from the problem statements. The researcher's prompts provided no answer-bearing hints for those levels. Levels 1–3 shared a session and addressed different topics. For Level 5, Yu supplied two convention clarifications, gave method hints and split the remaining work into four steps. The original calculations used general-purpose AI coding assistants, mainly Codex, outside Theo Platform. The files here document Theo's reproduction of those calculations.

Level 5 was completed only after the author split the unfinished calculation into four auditable steps. The author requested a Ward check. Theo constructed the specific pure-gauge test, detected the mismatch, and then derived the missing local term needed to close the identity.

## Scope of the tests

- Level 1 is a proof about restriction of KMS states and partial traces; there is no code.
- Level 2 numerically tested the relational-clock tail, not the no-hair theorem.
- Level 3 tested the Kelvin-mode instability thresholds for three multipoles.
- Level 4 numerically tested the bounce threshold, not the observer-clock readout.
- Level 5 tested the composite bubble, mixed response and contacts, constrained determinant, nearby backgrounds, and the complex growing-mode search in the stated half-disk.

## Level 5 order and dependencies

Run the steps in order:

1. `step1-composite-bubble` constructs and validates the spectral composite bubble.
2. `step2-mixed-response` consumes the bubble, audits the pure-gauge Ward identity, and derives the Hadamard Weyl contact.
3. `step3-determinant` consumes the corrected bubble and contacts and builds the constraint-reduced determinant.
4. `step4-mode-search` consumes the determinant construction, searches nearby backgrounds, counts complex roots, and polishes any growing mode.

The code was generated for Theo's browser workspace, which ran Python 3.13.2 in Pyodide with `mpmath`, `numpy`, and `scipy` (and `sympy` where imported). The local adapter and runner reproduce the nine exported scripts. For setup, commands and results, see the [run notes](run_notes.md).

## Exported outputs

Saved run-output records are present for Level 3 and all four Level 5 steps. The export contains no Python run-output record for Level 2 or Level 4, even though the contemporaneous research log says those workspaces were run manually; this repository does not invent missing output. Level 1 has no numerical output by design.

## Reading the session excerpts

The five prompt files preserve the order of the user turns. Exact send times are omitted. In Level 5, labelled editorial summaries cover selected status updates, failed runs and repair requests. Block quotes preserve the original wording, including the researcher's convention choices, Ward diagnostics and direction to split the calculation. Those interventions matter when interpreting the reproduction.

The derivation files contain selected replies and mathematical work from the computation sessions. Editorial notes mark abridged passages. The historical code and saved numerical outputs retain their original contents. For the paper's certified growth rate and its domain of validity, see the [Appendix C checks](run_notes.md#appendix-c-interval-checks).

## Code license

The Apache License, Version 2.0 applies to the project's Lean source and build configuration, Xingyang Yu's four QFTStrings modules, the three Python scripts in `lean-paper/numerics/`, `run_local.py`, and the Python adapter in `local_shims/`. The Physlib ports retain their upstream license and author notices. [Apache license text](lean-paper/LICENSE) · [Physlib license](lean-paper/Vendor/Physlib/LICENSE)

The nine Python scripts in the level-specific `code/` directories are historical Theo exports. Those exports, the session excerpts and the saved outputs are outside the scope of the code license above.
