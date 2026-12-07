import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Star.StarAlgHom

/-! B01. Restriction of a normalized positive KMS functional, with the ambient strip
witness and the intertwining of the physical flows supplied explicitly. -/
namespace Cond.B01
open Complex
open scoped ComplexOrder

/-- The usual bounded, continuous closed strip witness, holomorphic on the open strip. -/
def StripWitness (β : ℝ) (low high : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  ContinuousOn F {z | z.im ∈ Set.Icc 0 β} ∧
  DifferentiableOn ℂ F {z | z.im ∈ Set.Ioo 0 β} ∧
  (∃ C : ℝ, ∀ z : ℂ, z.im ∈ Set.Icc 0 β → ‖F z‖ ≤ C) ∧
  (∀ t : ℝ, F t = low t) ∧ (∀ t : ℝ, F ((t : ℂ) + (β : ℂ) * I) = high t)

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Assume a common-unit inclusion, intertwining, and the ambient normalized positive
functional's KMS witnesses. Every included pair retains its *same* witness. -/
theorem restrict_kms (ι : B →⋆ₐ[ℂ] A) (_hinj : Function.Injective ι)
    (φ : A →ₗ[ℂ] ℂ) (hnorm : φ 1 = 1) (hpos : ∀ a, 0 ≤ φ (star a * a))
    (α : ℝ → A → A) (αB : ℝ → B → B)
    (hflow : ∀ t b, ι (αB t b) = α t (ι b)) (β : ℝ)
    (w : A → A → ℂ → ℂ)
    (hKMS : ∀ a b, StripWitness β (fun t ↦ φ (a * α t b))
      (fun t ↦ φ (α t b * a)) (w a b)) :
    φ (ι 1) = 1 ∧ (∀ b, 0 ≤ φ (ι (star b * b))) ∧
      ∀ b c, StripWitness β (fun t ↦ φ (ι (b * αB t c)))
        (fun t ↦ φ (ι (αB t c * b))) (w (ι b) (ι c)) := by
  refine ⟨by simpa using hnorm, fun b ↦ ?_, fun b c ↦ ?_⟩
  · simpa only [map_mul, map_star] using hpos (ι b)
  · simpa only [map_mul, hflow] using hKMS (ι b) (ι c)

#print axioms restrict_kms
end Cond.B01
