# Level 5: prompts

The 33 numbered entries preserve the order of the user turns. Block quotes give the original wording. Labelled editorial summaries retain the scientific requests and the record of unsuccessful attempts. The export preserves only the end of message 20.

## Message 1

> New, unrelated problem. Four-dimensional Einstein–Hilbert gravity with cosmological constant Λ, coupled to N real scalars φ_a with V = m² φ_aφ_a/2 + λ (φ_aφ_a)²/(24N) and non-minimal coupling ξ R φ_aφ_a/2. Use signature (−,+,+,+) and work at leading order in 1/N with G_N N fixed, using the de Sitter-invariant Bunch–Davies/Hartle–Hawking state. Parameters: m² = 0.1201, ξ = −0.01, λ = 1e-6, G = 1e-4 (in the convention G_N N = G), and Λ = 2.980095932692044, in units where one de Sitter solution has H = 1. (1) Write the self-consistent gap equation and semiclassical Friedmann condition. State your renormalization scheme for ⟨φ²⟩ and ⟨T_μν⟩ explicitly. (2) Find all de Sitter solutions H near 1. (3) For each, analyse the homogeneous scalar-sector linear response: the coupled curvature/⟨φ²⟩ perturbation with the constraints imposed. Find any growing mode e^{st} with Re s > 0 and its rate s/H, or argue that none exists in |s| ≤ 3H. Execute the root-finding numerically and report results to at least 8 significant digits.

## Message 2

> Scheme (convention only): Hadamard point-splitting renormalization of <φ²> and <T_μν>, with one common Hadamard subtraction used for both the mass/gap equation and the stress source, so that m² and ξ above are the renormalized couplings in that subtraction. Set all extra finite curvature-squared (R² and Weyl²) counterterms to zero. Λ is the renormalized cosmological constant. Keep the full leading-N Hessian (no truncation to a single pole) and keep any local contact terms the scheme produces.

## Message 3

> Agreed with your recommendation. Remaining convention data (still convention only): Hadamard renormalization scale μ = 1 = H_ref (the same μ in the gap equation and the stress source). With this subtraction, per field and for total gap mass² σ on a de Sitter background of radius 1/H, the renormalized coincidence limit is <φ²>_ren = (σ − 2H²)/(16π²) · [ψ(3/2+ν) + ψ(3/2−ν) + 2γ_E − 1 + ln(H²/μ²)], ν = √(9/4 − σ/H²). Treat G and Λ as the renormalized gravitational couplings, with no finite local terms beyond those required by conservation (extra R² and Weyl² terms zero). If the supplied Λ does not give an exact H = 1 solution in your implementation, report the H you find and proceed with it.

## Message 4

> Continue the original calculation: establish all de Sitter branches near H=1, derive and verify the full constraint-imposed retarded response including local contact terms, and execute the growing-mode root search to at least eight significant digits. Do not replace the bubble by a single pole.

## Message 5

*Editorial summary.* The researcher asked for a retry of the nearby-branch calculation and the constrained root search in the stated band.

## Message 6

> Audit which ambiguities genuinely remain after my stated renormalization conditions. Derive the conserved stress tensor and full retarded response consistently from those conditions; distinguish technical work from missing physical input. Explicitly address the slicing needed for exponential homogeneous modes before numerical root finding.

## Message 7

> I am not going to choose for you. Decide the slicing and the homogeneous-mode definition yourself on physical grounds, state your choice and why, and then derive the conserved stress tensor and the full retarded response from the stated conditions and carry out the root search. Proceed without further input from me.

## Message 8

> Please carry out your own recommendation now without further input from me: check the variational identities you flagged, fix any inconsistency, use a numerically stable representation of the full retarded kernel, and complete the growing-mode search for both branches.

## Message 9

*Editorial summary.* The researcher requested a status check and a retry if the branch and mode calculation had stopped.

## Message 10

*Editorial summary.* The researcher cancelled the stalled run and requested a fresh calculation to fix the gap-equation sign, recheck both branches and search the full constrained kernel.

## Message 11

> Derive the explicit renormalized stress tensor and full retarded scalar/metric kernels from my specified theory and Hadamard prescription. Verify conservation, contact terms, the static susceptibility limit, and the constraint reduction. Treat these as calculational tasks, not missing physical input. Establish a stable numerical kernel before returning to branch and growing-mode searches.

## Message 12

> Please carry out your own recommendation now without further input from me: complete the local subtraction variations and the constraint-reduced determinant, validate the integrated retarded bubble against the static susceptibility on each self-consistent branch, and then run the growing-mode search for Re(s) > 0, |s| ≤ 3H on both branches. Report s/H to at least 8 significant digits, or a justified exclusion.

## Message 13

> Please do the independent derivation audit you recommend now, without further input from me: derive explicitly the renormalized conserved stress tensor (Hadamard subtraction terms included) and its first variations from the theory and prescription already given, verify them, and only then evaluate the branchwise determinant and the growing-mode search.

## Message 14

> Agreed. Please run exactly the narrow calculation you propose, as one auditable Math Computation: the explicit Hadamard subtraction in the renormalized stress tensor for this model on de Sitter, and its first variation with respect to σ and to a homogeneous scalar metric perturbation. Execute the symbolic and numerical checks (conservation, trace, static limit) and report the explicit expressions. No root search in this step.

## Message 15

> Let's split the remaining work into separate auditable steps and do only Step A now, as one Math Computation phase. Step A: for a single free scalar of mass² σ on de Sitter with H = 1, in the Bunch–Davies state, compute the retarded homogeneous (flat slicing, k = 0) composite bubble Π_R(s) = −(retarded linear response of <φ²>_ren to a homogeneous source δσ e^{st}), using the same Hadamard prescription as before. (1) Derive an explicit, numerically usable representation, e.g. a Källén–Lehmann/spectral representation of the composite <φ²φ²> correlator, including any discrete contributions. (2) Check the static limit against −∂F/∂σ computed from your coincidence formula. (3) Evaluate Π_R(s) numerically at σ = 1.4397800187e-4 for s = 0, 1e-4, 1e-3, 1e-2, 0.1, 1, 3, with convergence checks. No determinant or root search in this step.

## Message 16

*Editorial summary.* The researcher requested a retry of Step A with the normalized light and continuum contributions, static susceptibility check and convergence table.

## Message 17

*Editorial summary.* After two unsuccessful numerical attempts, the researcher requested a self-contained Python implementation of the spectral quadrature and both finite-difference and analytic checks of the static limit.

## Message 18

*Editorial summary.* The researcher asked to reuse the spectral formula, run the full quadrature and check its normalization independently in position space.

## Message 19

> Use the formulas and continuation stated in the spectral artifact

## Message 20

*Editorial summary.* The surviving message fragment reports a failure after the first numerical row. The researcher asked for an output-formatting fix that preserved the method and allowed the remaining table and normalization check to run.

## Message 21

> Please create v3 of Spectral Bubble Python Check as the complete v1 script with only the mp.latex call replaced by mp.nstr (attach the v1 source to the task so nothing else changes). It must run standalone.

## Message 22

> Step A is done (v3 ran: full Π_R(s) table, static check, UV-density check). Now Step B only, as a standalone Python phase (build on the v3 bubble code, attached): at fixed σ on the H = 1 background, compute the mixed retarded responses for a homogeneous scalar metric perturbation in flat slicing, k = 0, e^{st}: (i) the response of <φ²>_ren to δR at fixed σ, and (ii) the responses of the renormalized trace <T>_ren to δσ and to δR, with all Hadamard local contact terms written explicitly as polynomials in s. Check them against the Ward identity / conservation and against the static limit obtained by differentiating the de Sitter background quantities with respect to H at fixed σ. Print a numerical table at the same s values. No determinant or root search yet.

## Message 23

> Trace T, using the exact v3 conventions and anomaly prescription

## Message 24

> Agreed with your assessment: the conditions are already fixed (extra finite R² and Weyl² counterterms zero, common Hadamard scale μ = 1). Please carry out your recommendation as a new version of Mixed De Sitter Response B: derive the metric-contact terms under exactly those conditions, then compute and print the three mixed responses at the requested s values with the conservation and static-limit checks. Do not produce an ambiguity analysis; compute.

## Message 25

> I ran Mixed De Sitter Response B v2. The static check passed (F_R(0) = (dF/dH)/24 = 43.97940920013, residual 2e-81), but your pure-gauge Ward test at s = 1 failed: literal Π(1) = 131.937171529823 versus 131.939282539785 required by covariance, relative residual 1.6e-5 against a tolerance of 1.1e-7. Please diagnose the source of this discrepancy (missing contact or subtraction, normalization of the continuum, or the reconstruction of F up to a constant), fix it, and rerun until the Ward test passes. Do not proceed to the determinant yet.

## Message 26

> I ran Ward-Consistent Bubble Audit. Spectral and position-space bubbles agree (differences ~1e-16 or smaller), and the pure-gauge residual is −0.00844343197019 in both, with "Ward_residual_plus_1_over_12pi2" = −7e-18. So the residual is exactly −1/(12π²). Please identify which local term in the renormalized composite/stress response this is, derive it from the stated Hadamard conditions (not fitted), check that including it restores the pure-gauge Ward identity at all s, and then complete Step B with the corrected mixed responses.

## Message 27

> I ran v3: it reproduces the tables but still has W = −1/(12π²) at s = 1 with no derived correction. Please do exactly your recommendation as one isolated calculation: derive the finite Weyl (conformal) variation of the Hadamard-subtracted Wick square [φ²] on de Sitter with μ = 1 and the stated zero finite R²/Weyl² terms, i.e. the local term in δ<φ²>_ren under g → e^{2ω}g beyond the bubble, and the corresponding stress-tensor contact. Verify symbolically that it cancels the s = 1 pure-gauge residual without fitting, then rerun Step B with it.

## Message 28

> I ran Hadamard Weyl Contact Derivation: point-splitting difference −H²/(24π²), independent conformal-coordinate difference k/(12π²), symbolic s = 1 cancellation 0, and "mixed Ward 0.0" at every s with energy reconstruction residuals ~1e-84. So Step B is complete with this derived contact. Now Step C only, as a standalone Python phase built on that code (attached): eliminate δσ using the large-N gap equation and impose the Einstein constraints for the homogeneous scalar sector (flat slicing, k = 0, e^{st}), to obtain the single scalar response function D(s) whose zeros are the physical modes. Verify that D has no spurious zero from pure gauge, check its static limit against the background-branch slope dH/dΛ or the fold structure, and print D(s) on the H = 1 branch at real s = 0, 1e-4, 1e-3, 1e-2, 0.1, 1, 3. No root search yet.

## Message 29

> Use the attached artifact conventions, and supply the missing definitions yourself from them: (1) derive the background Friedmann condition from the same renormalized stress tensor used in Step B (with the derived Weyl contact), and verify self-consistency of the H = 1 branch at the given Λ, plus any nearby branch; (2) define D(s) as the determinant of the linearized gap equation together with the trace/Einstein equation for homogeneous k = 0 perturbations, normalized so that it is dimensionless and finite at s = 0; (3) take the branch slope from your own background equations. Then compute D(s) at the requested s values. Proceed without further questions.

## Message 30

> Please carry out your recommendation: a new version of Constrained De Sitter Determinant specialized to the specified model, with every input written explicitly into the code: Einstein–Hilbert plus Λ, N scalars with V = m²φ²/2 + λ(φ²)²/(24N) and ξRφ²/2, m² = 0.1201, ξ = −0.01, λ = 1e-6, G_N N = G = 1e-4, Λ = 2.980095932692044, signature (−,+,+,+), Hadamard scale μ = 1, zero extra finite R²/Weyl², plus the Step A bubble and Step B contacts attached. Compute Step C only: the background checks, the normalized D(s) table, and the static check. No root search.

## Message 31

> I ran Constrained De Sitter Determinant v2: background residuals ~1e-12 or smaller, static check dLambda/dH = −19.488376961899629 = 6H D(0)/A11, and D(s) = −4.2403 (s=0), −1.5628 (1e-4), +0.5476 (1e-3), +0.9573 (1e-2), then → 1.0069 by s = 3. Now Step D, the final step, as a standalone Python phase built on that code (attached): (1) find all de Sitter branches near H = 1 for the given Λ and verify each; (2) on each branch, search the complex half-disk Re s > 0, |s| ≤ 3H for every zero of D(s) using an argument-principle count plus root polishing, and report each root s/H to at least 8 significant digits with residuals; (3) report the e-folding time 1/s for any growing root.

## Message 32

*Editorial summary.* The mode search stopped before computing roots because a dependency was unavailable to the embedded script. The researcher requested an import fix with the numerical procedure unchanged.

## Message 33

> Repair and rerun with the exact v1 source attached
