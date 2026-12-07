import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Matrix Complex
namespace DeSitter.Top10
noncomputable section

def gyro (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  s^2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • !![0,3;-3,0] - 1

private theorem imaginary_if_sq_neg {s : ℂ} {a : ℝ} (ha : 0 < a) (hs : s^2 + a = 0) :
    s.re = 0 := by
  have hi := congrArg Complex.im hs
  have hr := congrArg Complex.re hs
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hi hr
  by_contra hn
  have : s.im = 0 := by rcases mul_eq_zero.mp (show s.re*s.im=0 by linarith) with h|h <;> tauto
  rw [this] at hr
  nlinarith [sq_nonneg s.re]

theorem gyroscopic_counterexample :
    (∀ u : Fin 2 → ℝ, u ≠ 0 → u ⬝ᵥ ((-(1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ u) < 0) ∧ Fintype.card (Fin 2) = 2 ∧
    (∀ s, (gyro s).det = s^4+7*s^2+1) ∧ (∀ s, (gyro s).det=0 → s.re=0) := by
  have poly (s : ℂ) : (gyro s).det = s^4+7*s^2+1 := by
    simp [gyro,Matrix.det_fin_two]
    ring
  refine ⟨?_,rfl,poly,?_⟩
  · intro u hu
    have hp := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).dotProduct_mulVec_pos hu
    rw [Matrix.neg_mulVec,Matrix.one_mulVec,dotProduct_neg,neg_lt_zero]
    simpa using hp
  · intro s hs
    rw [poly] at hs
    let a := (7+Real.sqrt 45)/2
    let b := (7-Real.sqrt 45)/2
    have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 45)
    have hab : a*b=1 := by dsimp [a,b]; nlinarith
    have hsum : a+b=7 := by dsimp [a,b]; ring
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
    have hprod : (s^2+(a:ℂ))*(s^2+(b:ℂ))=0 := by
      calc
        _ = s^4 + ((a+b:ℝ):ℂ)*s^2 + ((a*b:ℝ):ℂ) := by push_cast; ring
        _ = 0 := by simpa [hsum,hab] using hs
    exact (mul_eq_zero.mp hprod).elim (imaginary_if_sq_neg ha) (imaginary_if_sq_neg hb)

#print axioms gyroscopic_counterexample
end
end DeSitter.Top10
