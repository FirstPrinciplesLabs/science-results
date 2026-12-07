import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Pumped qubit of finite_observer_gkls_no_runaway_{cas,check}.py.
Column stacking order: 00, 10, 01, 11. Rates (up,down) = (3,1), gap 17/10. -/
noncomputable section
namespace Light.C29
open Matrix
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Vec := Fin 4 → ℂ

def L : Mat := !![-3,0,0,1; 0,-2-17/10*Complex.I,0,0; 0,0,-2+17/10*Complex.I,0; 3,0,0,-1]
def modes : Vec := ![0,-2-17/10*Complex.I,-2+17/10*Complex.I,-4]

private def R : Mat := !![1,0,0,1; 0,1,0,0; 0,0,1,0; 3,0,0,-1]
private def S : Mat := !![1/4,0,0,1/4; 0,1,0,0; 0,0,1,0; 3/4,0,0,-1/4]
private def basisChange : Matˣ where
  val := R
  inv := S
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [R,S,mul_apply,Fin.sum_univ_succ,one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [R,S,mul_apply,Fin.sum_univ_succ,one_apply]

theorem diagonalization : L = ↑basisChange * diagonal modes * ↑basisChange⁻¹ := by
  change L = R * diagonal modes * S
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [L,R,S,modes,mul_apply,Fin.sum_univ_succ,diagonal,vecHead,vecTail]

private theorem mode_re (i : Fin 4) : (modes i).re ≤ 0 := by
  fin_cases i <;> norm_num [modes, Complex.mul_re,Complex.div_re]

open scoped Matrix.Norms.Operator

/-- A time-independent bound for the matrix exponential in the row-sum operator norm. -/
theorem bounded : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • L)‖ ≤ B := by
  refine ⟨‖R‖ * 1 * ‖S‖, fun t ht => ?_⟩
  rw [diagonalization, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change ‖R * diagonal _ * S‖ ≤ _
  have hdiag : ‖diagonal (NormedSpace.exp ((t : ℂ) • modes))‖ ≤ 1 := by
    rw [linfty_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simpa using mul_nonpos_of_nonneg_of_nonpos ht (mode_re i)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))) (norm_nonneg _))

private theorem transform (x : Vec) : S *ᵥ (L *ᵥ x) = diagonal modes *ᵥ (S *ᵥ x) := by
  have h : S * L = diagonal modes * S := by
    calc
      S * L = S * (R * diagonal modes * S) := congrArg (S * ·) diagonalization
      _ = diagonal modes * S := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show S * R = 1 from basisChange.inv_val, one_mul]
  simpa only [Matrix.mulVec_mulVec] using congrArg (· *ᵥ x) h

private theorem recover {x : Vec} (h : S *ᵥ x = 0) : x = 0 := by
  have e := congrArg (fun z => R *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, show R * S = 1 from basisChange.val_inv] using e

theorem closed_left {z : ℂ} {x : Vec} (hx : x ≠ 0) (he : L *ᵥ x = z • x) : z.re ≤ 0 := by
  have h := transform x
  rw [he, Matrix.mulVec_smul] at h
  by_contra! hz
  apply hx
  apply recover
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at hi
  have hn : z ≠ modes i := fun e => (mode_re i).not_gt (e ▸ hz)
  exact (mul_eq_zero.mp (show (z - modes i) * (S *ᵥ x) i = 0 by linear_combination hi)).resolve_left (sub_ne_zero.mpr hn)

/-- No length-two Jordan chain, including at every imaginary-axis eigenvalue. -/
theorem no_jordan_chain {z : ℂ} {x y : Vec} (he : L *ᵥ x = z • x)
    (hc : L *ᵥ y = z • y + x) : x = 0 := by
  apply recover
  have h := transform x
  have g := transform y
  rw [he, Matrix.mulVec_smul] at h
  rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul] at g
  funext i
  have hi := congrFun h i
  have gi := congrFun g i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec_diagonal] at hi gi
  change (S *ᵥ x) i = 0
  by_cases e : z = modes i
  · rw [e] at gi
    linear_combination gi
  · exact (mul_eq_zero.mp (show (z - modes i) * (S *ᵥ x) i = 0 by linear_combination hi)).resolve_left (sub_ne_zero.mpr e)

#print axioms diagonalization
#print axioms bounded
#print axioms closed_left
#print axioms no_jordan_chain
end Light.C29
