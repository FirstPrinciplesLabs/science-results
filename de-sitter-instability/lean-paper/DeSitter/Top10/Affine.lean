import DeSitter.Flagship.Main
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Filter Real Matrix
namespace DeSitter.Top10
noncomputable section

def prolate (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1/t,1/t,t^2]
def axesSq (t : ℝ) := (1/t)^2+(1/t)^2+(t^2)^2
def shapeFactor (t : ℝ) :=
  let z := √(1-1/t^6)
  if t=1 then 1 else (1/t)^2 * artanh z / z
def affineEnergy (x t : ℝ) := 1-shapeFactor t-x*(axesSq t-3)/6

/-- Normalized homogeneous-sphere energy on the determinant-one path t≥1.
The first inequality is the positive spherical quadrupole coefficient. -/
theorem affine_runaway (x : ℝ) (hx : 0 < x) (hx' : x < 2/5) :
    0 < (2/15:ℝ)-x/3 ∧ (∀ t ≥ 1, (prolate t).det = 1) ∧
    Tendsto axesSq atTop atTop ∧ Tendsto (affineEnergy x) atTop atBot := by
  have grow : Tendsto axesSq atTop atTop := by
    apply tendsto_atTop_mono (f := fun t : ℝ => t^4) _ (tendsto_pow_atTop (by decide))
    intro t
    unfold axesSq
    nlinarith [sq_nonneg (1/t)]
  refine ⟨by linarith,?_,grow,?_⟩
  · intro t ht
    simp [prolate, Matrix.det_diagonal,Fin.prod_univ_three]
    field_simp [(show t ≠ 0 by linarith)]
  · apply tendsto_atBot.mpr
    intro b
    filter_upwards [grow.eventually_gt_atTop (max 3 (3+6*(1-b)/x))] with t ht
    have hB : 0 < axesSq t-3 := by grind
    have hF : 0 ≤ shapeFactor t := by
      unfold shapeFactor
      split_ifs
      · norm_num
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (artanh_nonneg (sqrt_nonneg _))) (sqrt_nonneg _)
    have hlarge : 6*(1-b)/x < axesSq t-3 := by grind
    have hc := (div_lt_iff₀ hx).mp hlarge
    have hn := (DeSitter.Flagship.affine_negative (shapeFactor t+b) (axesSq t-3) x hB).mpr
      ((div_lt_iff₀ hB).mpr (by nlinarith))
    unfold affineEnergy
    linarith

/-- Positivity of the stated spherical second variation on every nonzero
symmetric direction, in particular on the trace-free tangent space. -/
theorem spherical_quadrupole {x : ℝ} (hx : x < 2/5) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : S.IsHermitian) (hn : S ≠ 0) : 0 < (2/15-x/3)*(S*S).trace := by
  have hnonneg := (Matrix.posSemidef_conjTranspose_mul_self S).trace_nonneg
  have hne := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := S)).not.mpr hn
  rw [hs.eq] at hnonneg hne
  exact mul_pos (by linarith) (lt_of_le_of_ne hnonneg (Ne.symm hne))

theorem homogeneous_sphere_local_mode {x : ℝ} (hx : 0 < x) (hsmall : x < 2/5) :
    0 < DeSitter.Algebra.frequencySq (2/x) 2 := by
  have hρ : (5:ℝ) < 2/x := (lt_div_iff₀ hx).mpr (by linarith)
  have h := DeSitter.Algebra.shape_threshold (2/x) 2 (by decide)
  rw [DeSitter.Algebra.threshold_values.1] at h
  rcases lt_trichotomy (DeSitter.Algebra.frequencySq (2/x) 2) 0 with hneg | heq | hpos
  · linarith [h.2.mp hneg]
  · linarith [h.1.mp heq]
  · exact hpos

#print axioms homogeneous_sphere_local_mode
#print axioms spherical_quadrupole
#print axioms affine_runaway
end
end DeSitter.Top10
