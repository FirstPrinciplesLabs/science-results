import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace DeSitter.S2

open Filter Asymptotics
open scoped Topology

/-- F11. The expanding root of the reduced gap equation is unique. -/
theorem unique_scaling_gap {ell V : ℝ} (c : ℝ) (hell : 0 < ell) (hV : 0 < V) :
    ∃! y : ℝ, 0 < y ∧ y^2-c*y = ell/(6*V) := by
  let b := ell/(6*V)
  have hb : 0 < b := div_pos hell (by positivity)
  let d := Real.sqrt (c^2+4*b)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : d^2 = c^2 + 4*b := Real.sq_sqrt (by positivity)
  have hlarge : |c| < d := by nlinarith [sq_abs c, abs_nonneg c]
  let y := (c+d)/2
  have hy : 0 < y := by dsimp [y]; linarith [neg_le_abs c]
  have hc : c < y := by dsimp [y]; linarith [le_abs_self c]
  have eq : y^2-c*y = b := by dsimp [y]; nlinarith
  refine ⟨y, ⟨hy, eq⟩, ?_⟩
  rintro u ⟨hu, heq⟩
  have factors : (u-y)*(u+y-c) = 0 := by change u^2-c*u = b at heq; nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp factors).resolve_right (by linarith))

/-- F11. The two printed coefficients have opposite signs off their common threshold. -/
theorem scaling_signs {y c ell V : ℝ} (hy : 0 < y) (hell : 0 < ell) (hV : 0 < V)
    (gap : y^2-c*y = ell/(6*V)) :
    let D₀ := 6-216/(Real.pi*y*(2*y-c))
    let growth := (72/(Real.pi*y)-4*y+2*c)/3
    (growth = 0 ↔ D₀ = 0) ∧ (D₀ ≠ 0 → D₀*growth < 0) := by
  have hb : 0 < ell/(6*V) := by positivity
  have hyc : 0 < y-c := pos_of_mul_pos_right (a := y) (by nlinarith) hy.le
  have hp : 0 < 2*y-c := by linarith
  dsimp only
  let D₀ := 6-216/(Real.pi*y*(2*y-c))
  have id : (72/(Real.pi*y)-4*y+2*c)/3 = -(2*y-c)/9 * D₀ := by
    dsimp [D₀]
    have denom : y*2-c ≠ 0 := by linarith
    field_simp [hy.ne', hp.ne', denom, Real.pi_ne_zero]
    ring
  rw [id]
  change (-(2*y-c)/9*D₀ = 0 ↔ D₀ = 0) ∧ (D₀ ≠ 0 → D₀*(-(2*y-c)/9*D₀) < 0)
  constructor
  · exact mul_eq_zero_iff_left (by linarith : -(2*y-c)/9 ≠ 0)
  · intro h
    have hh := mul_neg_of_neg_of_pos (show -(2*y-c)/9 < 0 by linarith) (sq_pos_of_ne_zero h)
    linarith only [hh]

/-- F15. Mean and source derivative use the same family at a fixed source value H.
The derivative here is with respect to the source coordinate, with g held fixed. -/
theorem mean_and_sensitivity (X : ℝ → ℝ → ℝ) (H L : ℝ)
    (mean : (fun g => X g H) =O[𝓝[>] 0] (fun g : ℝ => (Real.sqrt g)⁻¹))
    (sensitivity : Tendsto (fun g => g * deriv (X g) H) (𝓝[>] 0) (𝓝 L))
    (survives : L ≠ 0) :
    Tendsto (fun g => g * X g H) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun g => g * deriv (X g) H) (𝓝[>] 0) (𝓝 L) ∧ L ≠ 0 := by
  obtain ⟨C, bound⟩ := isBigO_iff.mp mean
  have small : Tendsto (fun g : ℝ => C * Real.sqrt g) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi 0)))
  refine ⟨squeeze_zero_norm' ?_ small, sensitivity, survives⟩
  filter_upwards [bound, self_mem_nhdsWithin] with g h hg
  have hpos : 0 < g := hg
  have hs := Real.sqrt_pos.2 hpos
  rw [norm_mul, Real.norm_of_nonneg hpos.le]
  calc
    g * ‖X g H‖ ≤ g * (C * ‖(Real.sqrt g)⁻¹‖) := mul_le_mul_of_nonneg_left h hpos.le
    _ = C * Real.sqrt g := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      field_simp
      nlinarith [Real.sq_sqrt hpos.le, congrArg (C * ·) (Real.sq_sqrt hpos.le)]

#print axioms unique_scaling_gap
#print axioms scaling_signs
#print axioms mean_and_sensitivity
end DeSitter.S2
