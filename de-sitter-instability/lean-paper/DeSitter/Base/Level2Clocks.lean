import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic

namespace DeSitter.Clock
open MeasureTheory Set Filter
open scoped Topology SchwartzMap

noncomputable section

/-- Half-line transform of √(2a) exp(−ax), with Fourier phase exp(−ipx).
The squared modulus convention puts the Fourier normalization outside the integral. -/
def clockDensity (a p : ℝ) : ℝ :=
  ‖∫ x : ℝ in Ioi 0, (Real.sqrt (2*a) : ℂ) * Complex.exp ((-a - p*Complex.I) * x)‖^2 /
    (2 * Real.pi)

theorem exponential_clock_cauchy {a : ℝ} (ha : 0 < a) (p : ℝ) :
    clockDensity a p = a / (Real.pi * (p^2 + a^2)) := by
  have hz : ((-a : ℂ) - p*Complex.I).re < 0 := by simpa using ha
  unfold clockDensity
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hz, Complex.sq_norm]
  rw [map_mul, Complex.normSq_div]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.normSq_neg, map_one, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (by positivity : 0 ≤ 2*a)]
  simp [Complex.normSq_apply, ← sq]
  field_simp
  ring

theorem clock_density_mass {a : ℝ} (ha : 0 < a) : ∫ p, clockDensity a p = 1 := by
  let scale : NNReal := ⟨a, ha.le⟩
  have hn : scale ≠ 0 := fun h => ha.ne' (congrArg NNReal.toReal h)
  convert ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 hn using 1
  apply integral_congr_ae
  filter_upwards with p
  rw [exponential_clock_cauchy ha, ProbabilityTheory.cauchyPDFReal_def]
  change _ = Real.pi⁻¹ * a * ((p - 0)^2 + a^2)⁻¹
  simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

/-- On the positive half-line each protocol uses pieces exp(−bx) f(x). -/
private def weighted (b : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) := Real.exp (-b*x) * f x
private def next (b : ℝ) (f : 𝓢(ℝ, ℝ)) := SchwartzMap.derivCLM ℝ ℝ f - b • f
private def moment (b : ℝ) (f : 𝓢(ℝ, ℝ)) (wave : ℝ → ℝ) :=
  ∫ x in Ioi 0, weighted b f x * wave x

private lemma weighted_deriv (b : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    HasDerivAt (weighted b f) (weighted b (next b f) x) x := by
  convert (((hasDerivAt_id x).const_mul (-b)).exp.mul (f.hasDerivAt x)) using 1
  · rfl
  · simp [weighted, next]; ring

private lemma weighted_bound {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ))
    {wave : ℝ → ℝ} (hw : ∀ x, |wave x| ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    |weighted b f x * wave x| ≤ |f x| := by
  have he : Real.exp (-b*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [weighted, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * |f x| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (hw x) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma weighted_integrable {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ))
    {wave : ℝ → ℝ} (hc : Continuous wave) (hw : ∀ x, |wave x| ≤ 1) :
    IntegrableOn (fun x => weighted b f x * wave x) (Ioi 0) := by
  apply (f.integrable (μ := volume)).norm.integrableOn.mono'
    (Continuous.aestronglyMeasurable (by unfold weighted; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact weighted_bound hb f hw (le_of_lt hx)

/-- A half-line integration by parts, including the endpoint at zero. -/
private lemma parts {b c : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ)) {wave slope : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt wave (c * slope x) x) (hc : Continuous slope)
    (hw : ∀ x, |wave x| ≤ 1) (hs : ∀ x, |slope x| ≤ 1) :
    moment b (next b f) wave + c * moment b f slope = - (f 0 * wave 0) := by
  have hwc := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi := (weighted_integrable hb (next b f) hwc hw).add
    ((weighted_integrable hb f hc hs).const_mul c)
  have hd' (x : ℝ) : HasDerivAt (fun t => weighted b f t * wave t)
      (weighted b (next b f) x * wave x + c * (weighted b f x * slope x)) x := by
    convert (weighted_deriv b f x).mul (hd x) using 1; ring
  have hlim : Tendsto (fun x => weighted b f x * wave x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => weighted_bound hb f hw hx)
    exact tendsto_zero_iff_norm_tendsto_zero.mp (f.tendsto_cocompact.mono_left atTop_le_cocompact)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun x _ => hd' x) hi hlim
  rwa [integral_add (weighted_integrable hb (next b f) hwc hw)
    ((weighted_integrable hb f hc hs).const_mul c), integral_const_mul,
    show weighted b f 0 = f 0 by simp [weighted], zero_sub] at h

/-- Real half-line Fourier integral, with the specified damping exponent. -/
def cosinePiece (b : ℝ) (f : 𝓢(ℝ, ℝ)) (s : ℝ) :=
  moment b f (fun x => Real.cos (s*x))

private def sinePiece (b : ℝ) (f : 𝓢(ℝ, ℝ)) (s : ℝ) :=
  moment b f (fun x => Real.sin (s*x))

private lemma cosine_parts {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ)) (s : ℝ) :
    sinePiece b (next b f) s + s * cosinePiece b f s = 0 := by
  simpa [sinePiece, cosinePiece] using parts (c := s) hb f
    (fun x => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).sin)
    (wave := fun x => Real.sin (s*x)) (slope := fun x => Real.cos (s*x))
    (by fun_prop) (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_cos_le_one _)

private lemma sine_parts {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ)) (s : ℝ) :
    cosinePiece b (next b f) s - s * sinePiece b f s = -f 0 := by
  simpa [sinePiece, cosinePiece, sub_eq_add_neg] using parts (c := -s) hb f
    (fun x => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).cos)
    (wave := fun x => Real.cos (s*x)) (slope := fun x => Real.sin (s*x))
    (by fun_prop) (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _)

private lemma cosine_vanishes {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ)) :
    Tendsto (cosinePiece b f) atTop (𝓝 0) := by
  let M := ∫ x in Ioi 0, |next b f x|
  have bound (s : ℝ) : |sinePiece b (next b f) s| ≤ M := by
    change ‖∫ x in Ioi (0 : ℝ), weighted b (next b f) x * Real.sin (s*x)‖ ≤ M
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (weighted_integrable hb _ (by fun_prop)
      (fun x => Real.abs_sin_le_one (s*x))).norm ((next b f).integrable (μ := volume)).norm.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact weighted_bound hb _ (fun x => Real.abs_sin_le_one (s*x)) (le_of_lt hx)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hM : Tendsto (fun s : ℝ => M / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs => ?_) hM
  change |cosinePiece b f s| ≤ M / s
  apply (le_div_iff₀ hs).mpr
  have h := cosine_parts hb f s
  have he : cosinePiece b f s * s = -sinePiece b (next b f) s := by linarith
  simpa [abs_mul, abs_of_pos hs] using (congrArg abs he).le.trans (by simpa using bound s)

private lemma scaled_piece {b : ℝ} (hb : 0 ≤ b) (f : 𝓢(ℝ, ℝ)) :
    Tendsto (fun s => s^2 * cosinePiece b f s) atTop (𝓝 (-(next b f 0))) := by
  have identity (s : ℝ) : s^2 * cosinePiece b f s =
      -(next b f 0) - cosinePiece b (next b (next b f)) s := by
    linear_combination s * cosine_parts hb f s + sine_parts hb (next b f) s
  simp_rw [identity]
  simpa using tendsto_const_nhds (x := -(next b f 0)) |>.sub
    (cosine_vanishes hb (next b (next b f)))

private def reflected (S : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := ℝ)) S

/-- Twice the real Fourier integral split at zero. On negative frequencies the
spectrum is reflected and the operation damping exponent is zero. -/
def response (bPos bNeg : ℝ) (S : 𝓢(ℝ, ℝ)) (s : ℝ) :=
  2 * (cosinePiece bPos S s + cosinePiece bNeg (reflected S) s)

private lemma response_tail {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (S : 𝓢(ℝ, ℝ)) :
    Tendsto (fun s => s^2 * response b d S s) atTop (𝓝 (2*(b+d)*S 0)) := by
  have hr : deriv (reflected S) 0 = -deriv S 0 := by
    change deriv (fun x => S (-x)) 0 = _
    simpa [Function.comp_def] using ((S.hasDerivAt (-0)).comp 0 (hasDerivAt_neg 0)).deriv
  have h := ((scaled_piece hb S).add (scaled_piece hd (reflected S))).const_mul 2
  convert h using 1
  · funext s; unfold response; ring
  · congr 1
    change 2*(b+d)*S 0 = 2*(-(deriv S 0 - b*S 0) + -(deriv (reflected S) 0 - d*reflected S 0))
    rw [hr]
    simp [reflected]
    ring

/-- For the state protocol bPos=bNeg=a. For the operation protocol bPos=2a,
bNeg=0. Their scaled Fourier responses have the same limit in both time directions. -/
theorem dressed_tails {a : ℝ} (ha : 0 < a) (S : 𝓢(ℝ, ℝ)) :
    Tendsto (fun s => s^2 * response a a S s) (cocompact ℝ) (𝓝 (4*a*S 0)) ∧
    Tendsto (fun s => s^2 * response (2*a) 0 S s) (cocompact ℝ) (𝓝 (4*a*S 0)) := by
  have both (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
      Tendsto (fun s => s^2 * response b d S s) (cocompact ℝ) (𝓝 (2*(b+d)*S 0)) := by
    have h := response_tail hb hd S
    rw [cocompact_eq_atBot_atTop]
    apply tendsto_sup.mpr ⟨?_, h⟩
    simpa [Function.comp_def, response, cosinePiece, neg_mul, Real.cos_neg] using
      h.comp (tendsto_neg_atBot_atTop (G := ℝ))
  constructor
  · convert both a a ha.le ha.le using 2; ring
  · convert both (2*a) 0 (by positivity) le_rfl using 2; ring

#print axioms exponential_clock_cauchy
#print axioms clock_density_mass
#print axioms dressed_tails
end
end DeSitter.Clock
