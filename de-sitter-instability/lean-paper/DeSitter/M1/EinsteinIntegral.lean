import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

namespace DeSitter.M1
open MeasureTheory Set Real Complex
open scoped Topology

private noncomputable def kernel (s x : ℝ) := s * (Real.exp (-s*x)*(1-Real.cos x))

private theorem laplace_slice {s : ℝ} (hs : 0 < s) :
    IntegrableOn (kernel s) (Ioi 0) ∧ (∫ x in Ioi 0, kernel s x) = (1+s^2)⁻¹ := by
  let a : ℂ := ⟨-s,1⟩
  have ha : a.re < 0 := by dsimp [a]; linarith
  have hc (x : ℝ) : RCLike.re (Complex.exp (a*x)) = Real.exp (-s*x)*Real.cos x := by
    change (Complex.exp (a*x)).re = _
    rw [Complex.exp_re]
    simp [a]
  have hcint : IntegrableOn (fun x => Real.exp (-s*x)*Real.cos x) (Ioi 0) := by
    simpa only [← hc] using (integrableOn_exp_mul_complex_Ioi ha 0).re
  have hreal := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have form : kernel s = fun x => s*(Real.exp (-s*x) - Real.exp (-s*x)*Real.cos x) := by
    funext x; unfold kernel; ring
  rw [form]
  refine ⟨(hreal.sub hcint).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hreal hcint, integral_exp_mul_Ioi (by linarith)]
  simp_rw [← hc]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi ha 0), integral_exp_mul_complex_Ioi ha]
  simp [a, Complex.div_re, Complex.normSq_apply]
  field_simp [hs.ne',show s*s+1 ≠ 0 by positivity,show 1+s^2 ≠ 0 by positivity] <;> ring

private theorem moment_slice {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi 0, kernel s x) = (1-Real.cos x)/x^2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) zero_lt_one
    (by norm_num) hx
  have h' : (∫ s in Ioi 0, s*Real.exp (-x*s)) = (x^2)⁻¹ := by
    norm_num [Real.Gamma_add_one, Real.Gamma_one, Real.rpow_neg hx.le] at h
    simpa [neg_mul, Real.rpow_neg hx.le] using h
  calc
    _ = ∫ s in Ioi 0, (s*Real.exp (-x*s))*(1-Real.cos x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _; simp [kernel, mul_comm, mul_left_comm,mul_assoc]
    _ = _ := by rw [integral_mul_const,h']; ring

private theorem unit_cosine_integral : (∫ x : ℝ, (1-Real.cos x)/x^2) = Real.pi := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have pos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable (Function.uncurry kernel) (μ.prod μ) := by
    refine (integrable_prod_iff (by unfold Function.uncurry kernel; fun_prop)).2 ⟨?_, ?_⟩
    · filter_upwards [pos] with s hs using (laplace_slice hs).1
    · apply integrable_inv_one_add_sq.integrableOn.congr
      filter_upwards [pos] with s hs
      change (1+s^2)⁻¹ = ∫ x in Ioi 0, ‖kernel s x‖
      rw [← (laplace_slice hs).2]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (abs_of_nonneg (show 0 ≤ kernel s x by
        unfold kernel; positivity [sub_nonneg.mpr (Real.cos_le_one x)])).symm
  have h := integral_integral_swap hi
  change (∫ s in Ioi 0, ∫ x in Ioi 0, kernel s x) = ∫ x in Ioi 0, ∫ s in Ioi 0, kernel s x at h
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => (laplace_slice hs).2),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => moment_slice hx),integral_Ioi_inv_one_add_sq] at h
  have even : (fun x : ℝ => (1-Real.cos x)/x^2) = fun x : ℝ => (1-Real.cos |x|)/|x|^2 := by
    funext x; rcases le_total 0 x with hx|hx <;> simp [abs_of_nonneg, abs_of_nonpos, *]
  rw [even,integral_comp_abs (f := fun x : ℝ => (1-Real.cos x)/x^2)]
  simp at h
  linarith

theorem einstein_integral (t : ℝ) :
    (∫ w : ℝ, (1-Real.cos (w*t))/(2*Real.pi*w^2)) = |t|/2 := by
  by_cases ht : t = 0
  · simp [ht]
  have h := Measure.integral_comp_mul_left (fun x : ℝ => (1-Real.cos x)/x^2) t
  rw [unit_cosine_integral] at h
  calc
    _ = ∫ w : ℝ, (t^2/(2*Real.pi))*((1-Real.cos (t*w))/(t*w)^2) := by
      apply integral_congr_ae; apply Filter.Eventually.of_forall; intro w
      by_cases hw : w = 0
      · simp [hw]
      · dsimp only; rw [mul_comm w t]; field_simp [ht,hw,Real.pi_ne_zero]
    _ = _ := by
      rw [integral_const_mul,h]
      rw [abs_inv, smul_eq_mul, ← sq_abs t]
      field_simp [abs_ne_zero.mpr ht,Real.pi_ne_zero] <;> ring

#print axioms einstein_integral
end DeSitter.M1
