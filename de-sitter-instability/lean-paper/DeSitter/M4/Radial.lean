import DeSitter.M4.Square
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open scoped Interval
open Set Real MeasureTheory intervalIntegral
namespace DeSitter.M4
noncomputable section

def profileWeight (s r : ℝ) := r^2 * ((1-r^2)^(s/2) : ℝ)^2 / (1-r^2)

private def betaWeight (s x : ℝ) := sqrt x * (1-x)^(s-1)

private theorem beta_repr {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (betaWeight s) volume 0 1 ∧
    (↑(∫ x in (0:ℝ)..1, betaWeight s x) : ℂ) = Complex.betaIntegral (3/2) s := by
  let g := fun x : ℝ => (x:ℂ)^((3/2:ℂ)-1)*(1-(x:ℂ))^((s:ℂ)-1)
  have same (x : ℝ) (hx : x ∈ [[(0:ℝ),1]]) : (betaWeight s x : ℂ) = g x := by
    rw [uIcc_of_le zero_le_one] at hx
    simp only [betaWeight, sqrt_eq_rpow, Complex.ofReal_mul,Complex.ofReal_cpow hx.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2),Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_div,Complex.ofReal_ofNat,g]
    norm_num
  have hi : IntervalIntegrable g volume 0 1 :=
    Complex.betaIntegral_convergent (by norm_num) (by simpa using hs)
  constructor
  · apply IntervalIntegrable.congr (f := fun x => (g x).re)
    · intro x hx
      change (g x).re = _
      rw [← same x (uIoc_subset_uIcc hx)]
      rfl
    · exact ⟨Complex.reCLM.integrable_comp hi.1,Complex.reCLM.integrable_comp hi.2⟩
  · rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr same

theorem radial_pole_norm {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (profileWeight s) volume 0 1 ∧
    (↑(4*π * ∫ r in (0:ℝ)..1, profileWeight s r) : ℂ) =
      2*(π:ℂ)*Complex.betaIntegral (3/2) s := by
  obtain ⟨hi,hbeta⟩ := beta_repr hs
  let f := fun x => betaWeight s (x^2)*(2*x)
  have eqn (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : f r = 2*profileWeight s r := by
    have hp : 0 < 1-r^2 := by nlinarith [hr.1,hr.2,mul_pos hr.1 (sub_pos.mpr hr.2)]
    simp only [f,betaWeight,profileWeight,sqrt_sq hr.1.le]
    rw [Real.rpow_sub hp,Real.rpow_one,← Real.rpow_mul_natCast hp.le]
    norm_num
    ring_nf
  have aeEq : ∀ᵐ r : ℝ, r ∈ Ι (0:ℝ) 1 → f r = 2*profileWeight s r := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1:ℝ)] with r hn hr
    rw [uIoc_of_le zero_le_one] at hr
    exact eqn r ⟨hr.1,lt_of_le_of_ne hr.2 hn⟩
  have intf : IntervalIntegrable f volume 0 1 := by
    apply (integrable_comp_mul_deriv_iff_of_deriv_nonneg (f := fun r : ℝ => r^2)
      (f' := fun r => 2*r) (g := betaWeight s) (by fun_prop)
      (fun r _ => by simpa using hasDerivAt_pow 2 r)
      (fun r hr => by norm_num at hr; linarith [hr.1])).mpr
    simpa using hi
  have h2 := intf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr aeEq)
  constructor
  · simpa [mul_assoc] using h2.const_mul (1/2:ℝ)
  · have h := square_substitution (betaWeight s) zero_le_one
    change (∫ r in (0:ℝ)..1, f r) = _ at h
    rw [intervalIntegral.integral_congr_ae aeEq,intervalIntegral.integral_const_mul] at h
    simp only [one_pow] at h
    rw [← hbeta,← h]
    push_cast; ring

#print axioms radial_pole_norm
end
end DeSitter.M4
