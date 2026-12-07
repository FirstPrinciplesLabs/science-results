import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open MeasureTheory Set Filter Real
open scoped Topology FourierTransform
namespace DeSitter.M2
noncomputable section

def phase (t x : ℝ) : ℂ := Complex.exp ((-Complex.I * t) * x)
def halfTransform (f : ℝ → ℂ) (t : ℝ) := ∫ x in Ioi 0, phase t x * f x

@[simp] theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem phase_deriv (t x : ℝ) :
    HasDerivAt (phase t) ((-Complex.I*t)*phase t x) x := by
  unfold phase
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I*t)).cexp :
    HasDerivAt _ _ x)

theorem phase_integrable {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => phase t x * f x) μ :=
  hf.bdd_mul (show Continuous (phase t) by unfold phase; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_phase t x).le)

/-- Riemann–Lebesgue in angular frequency for any measurable integration region. -/
theorem transform_decay (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℂ) :
    Tendsto (fun t => ∫ x in s, phase t x * f x) (cocompact ℝ) (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact (s.indicator f)).comp
    (tendsto_cocompact_mul_right₀ (by positivity : (2*π)⁻¹ ≠ 0))
  apply h.congr
  intro t
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · simp only [Circle.smul_def,Real.fourierChar_apply,
      Set.indicator_of_mem hx,smul_eq_mul,phase]
    congr 2
    push_cast
    field_simp
  · simp [hx]

/-- Complex AC fundamental theorem, obtained by testing its real coordinates. -/
private theorem complexFTC {f p : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hi : IntervalIntegrable p volume 0 R)
    (hp : ∀ᵐ x : ℝ, x ∈ Ioc 0 R → HasDerivAt f (p x) x) :
    ∫ x in (0:ℝ)..R, p x = f R-f 0 := by
  have coord (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in (0:ℝ)..R, p x) = L (f R-f 0) := by
    rw [← L.intervalIntegral_comp_comm hi,map_sub]
    change _ = (L ∘ f) R - (L ∘ f) 0
    rw [← (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hp] with x hx hmem
    rw [uIoc_of_le hR] at hmem
    exact (L.hasFDerivAt.comp_hasDerivAt x (hx hmem)).deriv.symm
  exact Complex.ext (coord Complex.reCLM) (coord Complex.imCLM)

/-- Integration by parts before taking the upper endpoint to infinity. -/
theorem finite_parts {f p : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hp : ∀ᵐ x : ℝ, 0 < x → HasDerivAt f (p x) x)
    (hi : IntegrableOn f (Ioi 0)) (hpi : IntegrableOn p (Ioi 0)) (t : ℝ) :
    (∫ x in (0:ℝ)..R, phase t x*p x) - Complex.I*t*(∫ x in (0:ℝ)..R, phase t x*f x) =
      phase t R*f R - f 0 := by
  have ii {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0) volume) :
      IntervalIntegrable (fun x => phase t x*g x) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (IntegrableOn.mono_set (t := Ioi 0) (μ := volume) (phase_integrable (μ := volume.restrict (Ioi 0)) hg t) Ioc_subset_Ioi_self)
  have ac : AbsolutelyContinuousOnInterval (phase t) 0 R :=
    (show ContDiff ℝ 1 (phase t) by
      unfold phase
      exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).contDiffOn.absolutelyContinuousOnInterval
  have e := complexFTC (f := fun x => phase t x*f x) hR (ac.smul hf)
    ((ii hpi).sub ((ii hi).const_mul (Complex.I*t))) (by
      filter_upwards [hp] with x hx hm
      convert (phase_deriv t x).mul (hx hm.1) using 1
      ring)
  change (∫ x in (0:ℝ)..R, phase t x*p x-(Complex.I*t)*(phase t x*f x)) = _ at e
  rw [intervalIntegral.integral_sub (ii hpi) ((ii hi).const_mul (Complex.I*t)),
    intervalIntegral.integral_const_mul] at e
  simpa only [phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] using e

structure HalfACData (f p : ℝ → ℂ) : Prop where
  ac : ∀ R, 0 ≤ R → AbsolutelyContinuousOnInterval f 0 R
  deriv : ∀ᵐ x : ℝ, 0 < x → HasDerivAt f (p x) x
  int_f : IntegrableOn f (Ioi 0)
  int_p : IntegrableOn p (Ioi 0)
  far : Tendsto f atTop (𝓝 0)

theorem half_parts {f p : ℝ → ℂ} (h : HalfACData f p) (t : ℝ) :
    Complex.I*t*halfTransform f t = f 0+halfTransform p t := by
  have lim (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (phase_integrable hg t) tendsto_id
  have far : Tendsto (fun R => phase t R*f R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul,norm_phase,one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp h.far
  have eql := tendsto_nhds_unique_of_eventuallyEq ((lim p h.int_p).sub
    ((lim f h.int_f).const_mul (Complex.I*t))) (far.sub_const (f 0))
    ((eventually_ge_atTop (0:ℝ)).mono fun R hR => finite_parts hR (h.ac R hR) h.deriv h.int_f h.int_p t)
  change halfTransform p t - Complex.I*t*halfTransform f t = 0 - f 0 at eql
  linear_combination -eql

theorem half_trace {f p : ℝ → ℂ} (h : HalfACData f p) :
    Tendsto (fun t : ℝ => Complex.I*t*halfTransform f t) (cocompact ℝ) (𝓝 (f 0)) := by
  simp_rw [half_parts h]
  simpa [halfTransform] using (transform_decay _ measurableSet_Ioi p).const_add (f 0)

theorem zero_trace_tail {f p : ℝ → ℂ} (h : HalfACData f p) (hz : f 0=0) :
    Tendsto (fun t : ℝ => t^2*‖halfTransform f t‖^2) (cocompact ℝ) (𝓝 0) := by
  have lim := (half_trace h).norm.pow 2
  simpa [hz,norm_mul,mul_pow] using lim

#print axioms norm_phase
#print axioms phase_deriv
#print axioms phase_integrable
#print axioms transform_decay
#print axioms finite_parts
#print axioms half_parts
#print axioms half_trace
#print axioms zero_trace_tail
end
end DeSitter.M2
