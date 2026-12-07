import DeSitter.Merge.WorldlineCheck
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# G05. The regulated scaling pullback

Sources: manuscript/xy-format.tex, lines 184–223, and observer-stability-focused/letter.tex,
lines 486–497 and 507–518. The fixed-separation Fourier test factor includes any factors
from the two insertions. The subtraction below is the total subtraction density, after
factoring out the common Jacobian. For a subtraction under the test, take it to be
the test times the counterterm. The constant Fourier normalization can enter both densities.
-/

namespace DeSitter.G05

open MeasureTheory Metric Real DeSitter.Merge
noncomputable section

abbrev Momentum (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Positive dilation preserves the integral after inserting its Jacobian. -/
theorem dilation_integral {b : ℝ} (hb : 0 < b) (f : E → ℂ) (hf : Integrable f) :
    Integrable (fun p => b ^ Module.finrank ℝ E • f (b • p)) ∧
    (∫ p, b ^ Module.finrank ℝ E • f (b • p)) = ∫ q, f q := by
  refine ⟨((integrable_comp_smul_iff volume f hb.ne').mpr hf).smul (b ^ Module.finrank ℝ E), ?_⟩
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume f b (hR := hb.le),
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_smul]

/-- The fixed comoving ball becomes a ball of radius b pMax in scaled momentum. -/
theorem comoving_cutoff {b : ℝ} (hb : 0 < b) (pMax : ℝ) (f : E → ℂ)
    (hf : IntegrableOn f (closedBall 0 (b * pMax))) :
    (∫ p in closedBall 0 pMax, b ^ Module.finrank ℝ E • f (b • p)) =
      ∫ q in closedBall 0 (b * pMax), f q := by
  classical
  let A : Set E := closedBall 0 pMax
  let B : Set E := closedBall 0 (b * pMax)
  have hm (p : E) : b • p ∈ B ↔ p ∈ A := by
    simp [A, B, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hb, hb]
  have hB : MeasurableSet B := measurableSet_closedBall
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator hB]
  calc
    _ = ∫ p, b ^ Module.finrank ℝ E • B.indicator f (b • p) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      change A.indicator _ p = b ^ Module.finrank ℝ E • B.indicator f (b • p)
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hm p).2 hp)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hm p).1 hp), smul_zero]
    _ = _ := (dilation_integral hb _ ((integrable_indicator_iff hB).mpr hf)).2

end Dilation

/-- The normalized regulated density on the physical q-axis at proper separation s. -/
def reduced {d : ℕ} (H s : ℝ) (F : Momentum d → Momentum d → Momentum d → ℂ)
    (test sub : Momentum d → ℂ) (q : Momentum d) : ℂ :=
  test q * F (exp (-H*s/2) • q) (exp (H*s/2) • q) q - sub q

/-- At fixed separation the physical test and total subtraction are common to every
midpoint. Their comoving representatives can satisfy the transport equations a.e.
Only the combined subtracted density needs to be integrable. -/
theorem regulated_stationary {d : ℕ} {H : ℝ} (hH : 0 < H) (s : ℝ)
    (F : Momentum d → Momentum d → Momentum d → ℂ)
    (test sub : Momentum d → ℂ) (testAt subAt : ℝ → Momentum d → ℂ)
    (htest : ∀ T, ∀ᵐ p, testAt T p = test (eta H T • p))
    (hsub : ∀ T, ∀ᵐ p, subAt T p = sub (eta H T • p))
    (hint : Integrable (reduced H s F test sub)) (T : ℝ) :
    let b := sqrt (eta H (T+s/2) * eta H (T-s/2))
    let D := fun p => b^d • (testAt T p *
      F (eta H (T+s/2) • p) (eta H (T-s/2) • p) (b • p) - subAt T p)
    Integrable D ∧ (∫ p, D p) = ∫ q, reduced H s F test sub q := by
  obtain ⟨hb, hp, hm⟩ := midpoint_scales hH T s
  dsimp only
  rw [hb, hp, hm]
  let b := eta H T
  have hpos : 0 < b := mul_pos (inv_pos.mpr hH) (exp_pos _)
  let f := reduced H s F test sub
  have hAE :
      (fun p => b^d • (testAt T p *
        F ((exp (-H*s/2)*b) • p) ((exp (H*s/2)*b) • p) (b • p) - subAt T p))
      =ᵐ[volume] (fun p => b^d • f (b • p)) := by
    filter_upwards [htest T, hsub T] with p h₁ h₂
    simp only [h₁, h₂, mul_smul, f, reduced, b]
  have hd := dilation_integral hpos f hint
  rw [finrank_euclideanSpace_fin] at hd
  exact ⟨hd.1.congr hAE.symm, (integral_congr_ae hAE).trans hd.2⟩

/-- Explicit loss of midpoint independence is possible. In one dimension the
completed unit density on |q| ≤ 2, truncated at |p| ≤ 1, has mass 2b for 0 < b ≤ 2. -/
theorem comoving_cutoff_example :
    let f := (closedBall (0 : ℝ) 2).indicator (fun _ => (1 : ℂ))
    Integrable f ∧ ∀ b : ℝ, 0 < b → b ≤ 2 →
      (∫ p in closedBall (0 : ℝ) 1, b • f (b * p)) = ((2 * b : ℝ) : ℂ) := by
  classical
  dsimp only
  let B := closedBall (0 : ℝ) 2
  let f := B.indicator (fun _ => (1 : ℂ))
  have hf : Integrable f := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall (0 : ℝ) 2).measure_ne_top)
  refine ⟨hf, ?_⟩
  intro b hb hb₂
  have he := comoving_cutoff hb 1 f hf.integrableOn
  simp only [Module.finrank_self, pow_one, smul_eq_mul, mul_one] at he
  calc
    _ = ∫ q in closedBall 0 b, f q := he
    _ = ∫ _ : ℝ in closedBall 0 b, (1 : ℂ) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro q hq
      exact Set.indicator_of_mem (closedBall_subset_closedBall hb₂ hq) _
    _ = _ := by simp [Real.volume_real_closedBall hb.le]

#print axioms dilation_integral
#print axioms comoving_cutoff
#print axioms regulated_stationary
#print axioms comoving_cutoff_example

end
end DeSitter.G05
