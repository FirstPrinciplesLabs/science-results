import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace DeSitter.M1
open Filter Asymptotics Matrix
open scoped Topology ComplexOrder

/-- Controlled retarded expansion in soft/stiff block coordinates. Matrix
bounds are entrywise, equivalent to any matrix norm in finite dimension. -/
theorem soft_schur {n m : Type*} [Fintype m] [DecidableEq m]
    (Γ : Matrix n n ℂ) (A : ℝ → Matrix n n ℂ) (B : ℝ → Matrix n m ℂ)
    (C : ℝ → Matrix m n ℂ) (D : ℝ → Matrix m m ℂ) (K : Matrix m m ℂ)
    (hk : K.PosDef) (hd : Tendsto D (𝓝 0) (𝓝 K))
    (ha : ∀ i j, (fun w => A w i j - (-Complex.I*w)*Γ i j) =O[𝓝 0] (fun w : ℝ => w^2))
    (hb : ∀ i j, (fun w => B w i j) =O[𝓝 0] (fun w : ℝ => w))
    (hc : ∀ i j, (fun w => C w i j) =O[𝓝 0] (fun w : ℝ => w)) (i j : n) :
    (fun w => (A w - B w*(D w)⁻¹*C w) i j - (-Complex.I*w)*Γ i j)
      =O[𝓝 0] (fun w : ℝ => w^2) := by
  classical
  have hi : Tendsto (fun w => (D w)⁻¹) (𝓝 0) (𝓝 K⁻¹) :=
    (continuousAt_matrix_inv K (by simpa [Ring.inverse_eq_inv] using
      (continuousAt_inv₀ (ne_of_gt hk.det_pos)))).tendsto.comp hd
  have bound (a b : m) : (fun w => (D w)⁻¹ a b) =O[𝓝 0] (fun _ : ℝ => (1:ℝ)) :=
    ((continuous_apply b).continuousAt.tendsto.comp
      ((continuous_apply a).continuousAt.tendsto.comp hi)).isBigO_one ℝ
  have pair (a b : m) := ((hb i a).mul (bound a b)).mul (hc b j)
  have each (a b : m) : (fun w => B w i a*(D w)⁻¹ a b*C w b j) =O[𝓝 0] (fun w : ℝ => w^2) := by
    simpa [pow_two] using pair a b
  have full := Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun b _ =>
    Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun a _ => each a b
  simpa [Matrix.mul_apply, Finset.sum_mul, sub_eq_add_neg, add_right_comm] using (ha i j).sub full

#print axioms soft_schur
end DeSitter.M1
