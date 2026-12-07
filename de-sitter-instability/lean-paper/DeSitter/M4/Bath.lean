import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
open Complex
namespace DeSitter.M4
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- S is the invertible positive bath square root. Invertibility suffices for
the minimizing lift and follows from strict positivity in finite dimension. -/
def bathForm (K : E →L[ℂ] E) (B : E →L[ℂ] F) (S : F ≃ₗ[ℂ] F) (x : E × F) : ℝ :=
  (inner ℂ x.1 (K x.1)).re + ‖S x.2‖^2 + 2*(inner ℂ (S x.2) (B x.1)).re

def relaxedForm (K : E →L[ℂ] E) (B : E →L[ℂ] F) (x : E) : ℝ :=
  (inner ℂ x ((K - B.adjoint.comp B) x)).re

theorem bath_square (K : E →L[ℂ] E) (B : E →L[ℂ] F) (S : F ≃ₗ[ℂ] F) (x : E × F) :
    bathForm K B S x = relaxedForm K B x.1 + ‖S x.2+B x.1‖^2 := by
  simp [bathForm,relaxedForm, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    norm_add_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

  ring

theorem bath_relaxation (K : E →L[ℂ] E) (B : E →L[ℂ] F) (S : F ≃ₗ[ℂ] F) (b : E) :
    IsLeast (Set.range fun y => bathForm K B S (b,y)) (relaxedForm K B b) := by
  constructor
  · exact ⟨S.symm (-(B b)), by simp [bath_square]⟩
  · rintro _ ⟨y,rfl⟩
    change relaxedForm K B b ≤ bathForm K B S (b,y)
    rw [bath_square]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Equality of attainable negative dimensions, including multiple and zero
modes. A strictly negative test on every nonzero input forces injectivity. -/
theorem bath_negative_index (K : E →L[ℂ] E) (B : E →L[ℂ] F) (S : F ≃ₗ[ℂ] F) (n : ℕ) :
    (∃ L : (Fin n → ℂ) →ₗ[ℂ] E × F, ∀ v ≠ 0, bathForm K B S (L v) < 0) ↔
    ∃ L : (Fin n → ℂ) →ₗ[ℂ] E, ∀ v ≠ 0, relaxedForm K B (L v) < 0 := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨(LinearMap.fst ℂ E F).comp L,fun v hv => ?_⟩
    have h' := h v hv
    rw [bath_square] at h'
    change relaxedForm K B (L v).1 < 0
    linarith [sq_nonneg ‖S (L v).2+B (L v).1‖]
  · rintro ⟨L,h⟩
    refine ⟨L.prod (S.symm.toLinearMap.comp ((-B.toLinearMap).comp L)),fun v hv => ?_⟩
    simpa [bath_square] using h v hv

open scoped MatrixOrder ComplexOrder in
/-- Strict positivity of the finite bath matrix provides the invertible
square root used as the bath coordinate change in bath_relaxation. -/
theorem finite_bath_sqrt {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) ∧ CFC.sqrt A * CFC.sqrt A = A :=
  ⟨CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hA.isStrictlyPositive,
    CFC.sqrt_mul_sqrt_self A hA.isStrictlyPositive.nonneg⟩

#print axioms finite_bath_sqrt
#print axioms bath_square
#print axioms bath_relaxation
#print axioms bath_negative_index
end
end DeSitter.M4
