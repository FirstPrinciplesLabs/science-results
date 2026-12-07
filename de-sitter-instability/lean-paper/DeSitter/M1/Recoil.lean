import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace DeSitter.M1
open Matrix
/-- Stationary Lyapunov equation for one position/velocity pair, with noise
intensity 2D in the force equation. Includes existence and uniqueness. -/
theorem recoil_covariance {m z k d : ℝ} (hm : 0 < m) (hz : 0 < z)
    (hk : 0 < k) (hd : 0 < d) (x v c : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -k/m, -z/m]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![x, c; c, v]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2*d/m^2]
    A*S + S*A.transpose + Q = 0 ↔
      x = d/(z*k) ∧ v = d/(m*z) ∧ c = 0 := by
  dsimp only
  constructor
  · intro eqn
    have h₀ := congrFun (congrFun eqn 0) 0
    have h₁ := congrFun (congrFun eqn 0) 1
    have h₂ := congrFun (congrFun eqn 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.zero_apply] at h₀ h₁ h₂
    norm_num at h₀ h₁ h₂
    have hc : c = 0 := by linarith
    subst c
    field_simp [hm.ne'] at h₁ h₂
    refine ⟨(eq_div_iff (mul_ne_zero hz.ne' hk.ne')).2 ?_,
      (eq_div_iff (mul_ne_zero hm.ne' hz.ne')).2 ?_, rfl⟩
    · linear_combination -z * h₁ - h₂ / 2
    · nlinarith
  · rintro ⟨rfl,rfl,rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.zero_apply] <;> norm_num <;>
      field_simp [hm.ne',hz.ne',hk.ne'] <;> ring

#print axioms recoil_covariance
end DeSitter.M1
