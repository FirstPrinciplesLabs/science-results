import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace DeSitter.Access
open Matrix
open scoped Kronecker

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

/-- Trace the B index in a product basis. -/
def traceOut (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun i j => ∑ b, ρ (i, b) (j, b)

/-- Equality for all matrices includes density operators and all local observables. -/
theorem local_expectation (ρ : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) :
    (ρ * (X ⊗ₖ (1 : Matrix B B ℂ))).trace = (traceOut ρ * X).trace := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap,
    Fintype.sum_prod_type, Matrix.one_apply, traceOut,
    Finset.sum_mul, mul_ite]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

#print axioms local_expectation
end DeSitter.Access
