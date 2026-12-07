# Theo derivation

The excerpts follow the order of the calculation. Italicized editorial notes identify abridgments or provide context. The scripts and saved outputs are available in the corresponding step directories.

## Choice of homogeneous sector

I’ll use the **flat de Sitter slicing with spatially homogeneous $k=0$ perturbations**, and define growth by $e^{st}$ in flat-patch time. This choice directly tests whether a perturbation grows relative to the expanding background; it is patch-specific and is not the global $S^3$ zero-harmonic problem. **Constrained De Sitter Response** is now deriving the stress tensor and full retarded response under that definition, then searching the background branches and growing modes. I’ll report what is actually established, including any genuine missing input.

## Auxiliary-field sign audit

**Corrected FRW De Sitter Response** is running. The audit found a concrete sign mismatch: varying the reported auxiliary-field action gives a minus sign in the gap equation, contrary to the stated plus-sign equation. I’ve asked the new calculation to fix and verify that identity before rechecking the branches, then to construct the full constrained retarded kernel and search for growing modes. The two previously reported branches are provisional until that corrected check is complete.

## Step 1: composite bubble

The correct linearization kernel contains the full eight-gamma product and the principal-series normalization factors; these restore the expected ultraviolet continuum. I will normalize it by its light-composite residue and use it for the final Laplace integrals.

---

## Normalized bubble and numerical table

*Editorial note. The original task-routing header is omitted.*

Let
\[
\nu=\sqrt{\frac94-\sigma},\qquad
\nu_c=2\nu-\frac32,\qquad
m_c^2=\frac94-\nu_c^2,\qquad
q(s)=s(s+3).
\]
For \(\sigma=1.4397800187\times10^{-4}\),
\[
\nu\simeq1.499952006565,\qquad
\nu_c\simeq1.499904013130,\qquad
m_c^2\simeq2.87951397\times10^{-4}.
\]
Thus \(0<\nu_c<3/2\), so there is exactly one light complementary-series composite pole; higher candidates \(\nu_c-2n\) are not positive.

With the scalar propagator normalized by the supplied coincidence formula, the product decomposition is
\[
G_\nu(x,x')^2
=
B_\nu\,G_{\nu_c}(x,x')
+\int_0^\infty d\mu\;\rho_\nu(\mu)\,G_{i\mu}(x,x'),
\]
where
\[
B_\nu=
\frac{A(\nu)^2}{A(\nu_c)}
=
\frac{\Gamma(\tfrac32)\Gamma(\tfrac32-\nu)^2\Gamma(\nu)^2}
{2\pi^3\Gamma(3-2\nu)\Gamma(2\nu-\tfrac32)},
\]
\[
A(a)=\frac{\Gamma(\tfrac32-a)\Gamma(2a)}
{16\pi^2\Gamma(\tfrac12+a)},
\]
and the principal-series spectral density is
\[
\rho_\nu(\mu)=\frac{1}{8\pi^4}
\frac{
\left|\Gamma(\tfrac34+\nu+\tfrac{i\mu}{2})\right|^2
\left|\Gamma(\tfrac34-\nu+\tfrac{i\mu}{2})\right|^2
\left|\Gamma(\tfrac34+\tfrac{i\mu}{2})\right|^4
}{
\left|\Gamma(\tfrac32+i\mu)\right|^2
\left|\Gamma(i\mu)\right|^2
},\qquad \mu\geq0.
\]
It is nonnegative and has the flat-space ultraviolet normalization
\[
\rho_\nu(\mu)\sim\frac{\mu}{8\pi^2}\quad(\mu\to\infty).
\]
The discrete coefficient is equivalently fixed by the pole residue
\[
B_\nu=-2\pi i\,\underset{\mu=i\nu_c}{\operatorname{Res}}\rho_\nu(\mu).
\]

Since the mass perturbation couples as \(\frac12\delta\sigma\,\phi^2\), the factor \(2\) in
\(\langle\phi^2\phi^2\rangle_c=2G^2\) is cancelled by this source factor. Thus the formula below is for the full response under the definition in the question, \(\Pi_R=-\delta\langle\phi^2\rangle/\delta\sigma\), with no missing factor of two.

The explicitly renormalized homogeneous retarded bubble is
\[
\boxed{
\begin{aligned}
\Pi_R(s)=&\ \Pi_R(0)
+B_\nu\left[\frac{1}{q(s)+m_c^2}-\frac{1}{m_c^2}\right]\\
&+\int_0^\infty d\mu\;\rho_\nu(\mu)
\left[
\frac{1}{q(s)+\mu^2+\tfrac94}
-\frac{1}{\mu^2+\tfrac94}
\right].
\end{aligned}}
\]
The subtractions make the continuum integral convergent, since its integrand is \(O(\mu^{-3})\). They also specify the local counterterm by the supplied Hadamard renormalization convention.

Writing
\[
C(\nu)=\psi\!\left(\tfrac32+\nu\right)
+\psi\!\left(\tfrac32-\nu\right)+2\gamma_E-1,
\]
the required static normalization is
\[
\boxed{
\Pi_R(0)=-\partial_\sigma F(\sigma)
=
\frac{1}{16\pi^2}
\left[
-C(\nu)
+\frac{\sigma-2}{2\nu}
\left\{
\psi_1\!\left(\tfrac32+\nu\right)
-\psi_1\!\left(\tfrac32-\nu\right)
\right\}
\right].
}
\]
Consequently the analytic static residual is identically
\[
\Pi_R(0)+\partial_\sigma F(\sigma)=0.
\]

*Editorial summary. This attempt derived the normalization but did not execute the original-parameter quadratures. The seven numerical values, residual and convergence study were still outstanding. The subsequent Python run is archived under Step 1.*

## Step 1 implementation note

*Editorial summary. The repair changed numerical formatting from `mp.latex` to `mp.nstr`. The CSV and printed values retain their separate precision settings. This handoff supplied code. The saved numerical output comes from the subsequent run.*

## Step 2 mixed-response note

No Python execution tool is available in this response, so no new execution or stdout is claimed. Running this source computes and saves actual stdout, convergence tables, provisional responses, and explicit failure statuses. The supplied sources do not specify the exact bilocal subtraction and conserved stress operator needed to substantiate the proposed contact; the script therefore adds none and leaves the obstructed s=1 curvature response undefined. It runs with NumPy, SciPy, and mpmath, using ordinary local files when Theo is unavailable.

## Step 2 independent Ward audit note

Run directly in Theo with NumPy, SciPy and mpmath available; the arbitrary-precision separated-point checks may take several minutes. Execution is not available in this response, so no new numerical results or successful Ward pass are claimed. The script independently tests the bubble against canonical BD position space, preserves all supplied contacts and F, and explicitly reports an incompatible identity rather than forcing agreement. It provides analytic residue and normalization checks plus numerical continuum validation, not a claimed complete analytic spectral inversion.

## Step 2 Hadamard-contact derivation note

Run in Theo with NumPy, SciPy, mpmath, and SymPy. No execution tool is available in this response, so no new execution is claimed here; the source captures actual stdout when run. It explicitly distinguishes unmodified geometric Hadamard subtraction from the finite curvature redefinition required by the supplied F, and tracks the corresponding mixed source-curvature stress contact. General-s mixed reciprocity is tested, but reconstructed energy conservation is not mislabeled as an independent tensor-kernel calculation.

## Step 3 constrained-determinant note

Requires NumPy, SciPy, and mpmath. No execution tool is available in this response, so new execution output or success is not claimed; running the source prints and saves its actual results. Theo is an optional import solely for required in-browser artifact capture; ordinary Python writes the same outputs locally. The supplied spectral formulas and corrected contacts are reused without refitting, and their historical numerical outputs are checked explicitly; this is not a byte-for-byte attachment of the complete earlier scripts.

## Step 4 complex-mode-search note

The only source changes from the supplied v1 are three top-level imports immediately after import theo: import mpmath, import numpy, and import scipy. The embedded standalone source and algorithm are unchanged. No workspace execution tool is available in this response, so I could not run the script, return new actual stdout or an exact new runtime failure, or independently verify its bytes against the prior SHA-256. The supplied prior failure is not a rerun result. Running this full outer script in Theo invokes the original calculation and captures its actual output through the original adapter.
