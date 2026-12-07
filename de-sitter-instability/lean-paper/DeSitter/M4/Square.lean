import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
open Set MeasureTheory intervalIntegral
namespace DeSitter.M4

/-- Square substitution with open-endpoint integrable singularities allowed. -/
theorem square_substitution (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in (0:ℝ)..a, f (r^2)*(2*r)) = ∫ x in (0:ℝ)..a^2, f x := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := a) (f := fun r : ℝ => r^2)
      (f' := fun r => 2*r) (g := f) (by fun_prop)
      (fun x _ => by simpa using (hasDerivAt_pow 2 x))
      (fun x hx => by simp [ha] at hx; linarith [hx.1])
  change (∫ x in (0:ℝ)..a, f (x^2)*(2*x)) = ∫ y in ((0:ℝ)^2)..a^2, f y at h
  norm_num at h
  exact h

#print axioms square_substitution
end DeSitter.M4
