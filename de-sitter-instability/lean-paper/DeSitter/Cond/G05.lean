import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
namespace DeSitter.Cond.G05
noncomputable section

abbrev Momentum (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- At a fixed separation, the scaling two-point kernel is K(q).
Transport of the spatial factor and transport of the subtraction are
independent physical hypotheses. b is the positive midpoint scale. -/
theorem regulator_stationarity {d : ℕ} (b : ℝ → ℝ) (hb : ∀ T, 0 < b T)
    (K test sub : Momentum d → ℂ) (testAt subAt : ℝ → Momentum d → ℂ)
    (test_transport : ∀ T p, testAt T p = test (b T • p))
    (sub_transport : ∀ T p, subAt T p = sub (b T • p))
    (converges : Integrable (fun q => K q * test q - sub q)) (T pmax : ℝ) :
    let f := fun q => K q * test q - sub q
    let pull := fun p => (b T)^d • (K (b T • p) * testAt T p - subAt T p)
    Integrable pull ∧ (∫ p, pull p) = ∫ q, f q ∧
      (∫ p in {p | ‖p‖ ≤ pmax}, pull p) = ∫ q in {q | ‖q‖ ≤ b T * pmax}, f q := by
  dsimp only
  simp only [test_transport, sub_transport]
  let f := fun q => K q * test q - sub q
  have scale (g : Momentum d → ℂ) :
      (∫ p, (b T)^d • g (b T • p)) = ∫ q, g q := by
    rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume g _ (hR := (hb T).le),
      finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero d (hb T).ne'), one_smul]
  refine ⟨((integrable_comp_smul_iff volume f (hb T).ne').mpr converges).smul ((b T)^d), scale f, ?_⟩
  let S := {p : Momentum d | ‖p‖ ≤ pmax}
  let U := {q : Momentum d | ‖q‖ ≤ b T * pmax}
  have hs : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have hu : MeasurableSet U := measurableSet_le measurable_norm measurable_const
  rw [← integral_indicator hs, ← integral_indicator hu, ← scale (U.indicator f)]
  congr 1
  funext p
  have equiv : b T • p ∈ U ↔ p ∈ S := by
    simp [U, S, norm_smul, Real.norm_eq_abs, abs_of_pos (hb T), (hb T)]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem (equiv.mpr hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (equiv.mp h)), smul_zero]

#print axioms regulator_stationarity
end
end DeSitter.Cond.G05
