import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace DeSitter.Cond.C05

/-- In the clock-time representation, the diagonal readout acts on each
product-vector fiber by the translated matter observable. The matter vector
can also be a purification. The identification of the fiber action is input. -/
theorem product_average {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : ℝ → ℂ) (v : E) (A : ℝ → E → E) (acted : ℝ → E) (t : ℝ)
    (diagonal : ∀ p, acted p = g p • A (t+p) v) :
    (∫ p, ⟪g p • v, acted p⟫_ℂ) =
    ∫ p, (‖g p‖ ^ 2 : ℝ) • ⟪v, A (t+p) v⟫_ℂ := by
  congr 1
  funext p
  rw [diagonal, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [Complex.real_smul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

/-- The initial energy is nonnegative. The physical intermediate projector
tests the post-transfer energy q−ν. The last conclusion uses normalization
of the initial energy density. -/
theorem operation_weight (w : ℝ → ℝ) (_density : ∀ q ∈ Ici 0, 0 ≤ w q)
    (normalized : (∫ q in Ici 0, w q) = 1) (ν : ℝ) (post : ℝ → ℝ)
    (shift : ∀ q, post q = q - ν) :
    let weight := ∫ q in Ici 0, if 0 ≤ post q then w q else 0
    weight = ∫ q in Ici (max 0 ν), w q ∧ (ν ≤ 0 → weight = 1) := by
  dsimp only
  have identity : (fun q => if 0 ≤ post q then w q else 0) = (Ici ν).indicator w := by
    funext q
    simp [shift, indicator, sub_nonneg]
  rw [identity, setIntegral_indicator measurableSet_Ici]
  have hinter : Ici 0 ∩ Ici ν = Ici (max 0 ν) := by ext q; simp
  rw [hinter]
  exact ⟨rfl, fun h => by simpa [max_eq_left h] using normalized⟩

#print axioms product_average
#print axioms operation_weight
end DeSitter.Cond.C05
