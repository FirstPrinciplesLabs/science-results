import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
open ProbabilityTheory MeasureTheory Set intervalIntegral
open scoped ProbabilityTheory
namespace DeSitter.M4

theorem free_estimator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m R T : ℝ} (hm : 0 < m) (hR : 0 < R) (hT : 0 < T)
    (X P : Ω → ℝ) (hx : MemLp X 2 μ) (hp : MemLp P 2 μ)
    (vx : variance X μ = T/(2*m)) (vp : variance P μ = m/(2*T))
    (uncorrelated : covariance X P μ = 0) :
    variance (fun ω => (2/(R*T^2))*(R-(X ω+(T/m)*P ω))) μ = 4/(m*R^2*T^3) := by
  have h := hp.const_mul (T/m)
  rw [variance_const_mul]
  change _*variance (fun ω => R-(X + fun x => T/m*P x) ω) μ = _
  rw [variance_const_sub (hx.add h).aestronglyMeasurable,
    variance_add hx h, variance_const_mul, covariance_const_mul_right, uncorrelated,vx,vp]
  field_simp; ring

private theorem triangle_bound {g : ℝ → ℝ} {t T M : ℝ} (ht : t ∈ Icc 0 T)
    (bound : ∀ u ∈ Icc 0 t, |g u| ≤ M) :
    |∫ u in (0:ℝ)..t, (t-u)*g u| ≤ T^2*M := by
  have hM := (abs_nonneg _).trans (bound 0 ⟨le_rfl,ht.1⟩)
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := T*M)
    (f := fun u => (t-u)*g u) (by
      intro u hu
      rw [uIoc_of_le ht.1] at hu
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact mul_le_mul (by linarith [hu.1,ht.2]) (bound u ⟨hu.1.le,hu.2⟩)
        (abs_nonneg _) (ht.1.trans ht.2))
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg (ht.1.trans ht.2) hM)]

theorem triangular_bias {T Kmax : ℝ} (hT : 0 < T) (hK : 0 ≤ Kmax)
    (short : Kmax*T^2 ≤ 1/2) (K c : ℝ → ℝ)
    (bound : ∀ u ∈ Icc 0 T, |K u| ≤ Kmax) (hc : ContinuousOn c (Icc 0 T))
    (hi : IntervalIntegrable K volume 0 T)
    (motion : ∀ t ∈ Icc 0 T, c t = 1-∫ u in (0:ℝ)..t, (t-u)*K u*c u) :
    |2*(1-c T)/T^2 - 2*(∫ u in (0:ℝ)..T, (T-u)*K u)/T^2| ≤ 4*Kmax^2*T^2 := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.abs
  have deviation (t : ℝ) (ht : t ∈ Icc 0 T) : |c t-1| ≤ T^2*(Kmax*|c p|) := by
    rw [motion t ht,sub_sub_cancel_left,abs_neg]
    simp_rw [mul_assoc]
    apply triangle_bound ht
    intro u hu
    have hs : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    rw [abs_mul]
    exact mul_le_mul (bound _ hs) (hmax hs) (abs_nonneg _) hK
  have hcap : |c p| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub (c p) 1
    rw [abs_one] at h
    nlinarith [deviation p hp, mul_le_mul_of_nonneg_right short (abs_nonneg (c p))]
  have main := triangle_bound (g := fun u => K u*(c u-1)) (t := T) (T := T) ⟨hT.le,le_rfl⟩
    (M := Kmax*(T^2*(Kmax*2))) (by
      intro u hu
      rw [abs_mul]
      gcongr
      · exact bound _ hu
      · exact (deviation u hu).trans (by gcongr))
  have hw := hi.continuousOn_mul (g := fun u => T-u) (by fun_prop)
  have hw' : IntervalIntegrable (fun u => (T-u)*K u) volume 0 T := by
    simpa only [mul_comm] using hw
  have hwc := hw'.mul_continuousOn (show ContinuousOn c (uIcc 0 T) by simpa [uIcc_of_le hT.le] using hc)
  have hid : (∫ u in (0:ℝ)..T, (T-u)*(K u*(c u-1))) =
      (∫ u in (0:ℝ)..T, (T-u)*K u*c u) - ∫ u in (0:ℝ)..T, (T-u)*K u := by
    rw [← intervalIntegral.integral_sub hwc hw']
    apply intervalIntegral.integral_congr
    intro u _; ring
  rw [hid] at main
  rw [motion T ⟨hT.le,le_rfl⟩]
  rw [sub_sub_cancel,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hT),
    abs_of_pos (by norm_num : 0 < (2:ℝ)),div_le_iff₀ (sq_pos_of_pos hT)]
  nlinarith

#print axioms free_estimator
#print axioms triangular_bias
end DeSitter.M4
