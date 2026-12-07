import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace DeSitter.S2

open Set Filter
open scoped Topology

/-- F01. Both equations use the dimensionless time of the stationary background. -/
theorem ward_acceleration {α t : ℝ} {h r p : ℝ → ℝ}
    (constraint : h =ᶠ[𝓝 t] fun u => α * r u / 3)
    (ward : HasDerivAt r (-3 * (r t + p t)) t) :
    HasDerivAt h (-α * (r t + p t)) t := by
  convert ((ward.const_mul α).div_const 3).congr_of_eventuallyEq constraint using 1
  ring

/-- F02. The auxiliary stationarity equation has been multiplied by λ.
The trace convention gives a contribution minus the mixed Hessian times δσ. -/
theorem auxiliary_response {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {lam B R δσ : 𝕜}
    (regular : 1 + lam * B / 6 ≠ 0)
    (stationary : (-lam * B / 2 - 3) * δσ + lam * R / 2 = 0) :
    -(R / 2) * δσ = -lam * R ^ 2 / (12 * (1 + lam * B / 6)) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) regular)).2
  linear_combination 2 * R * stationary

/-- The unscaled Hessian gives the stationarity equation used in F02. -/
theorem auxiliary_hessian {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {lam B R δσ : 𝕜} (coupled : lam ≠ 0)
    (regular : 1 + lam * B / 6 ≠ 0)
    (stationary : (-B / 2 - 3 / lam) * δσ + R / 2 = 0) :
    -(R / 2) * δσ = -lam * R ^ 2 / (12 * (1 + lam * B / 6)) := by
  apply auxiliary_response regular
  convert congrArg (lam * ·) stationary using 1 <;> field_simp [coupled]
  ring

/-- F08. D denotes the physical determinant after extension across the gauge point. -/
theorem positive_growth_zero {D : ℝ → ℝ} (regular : ContinuousOn D (Icc 0 10))
    (left : D 0 < 0) (right : 0 < D 10) :
    ∃ s ∈ Ioo (0 : ℝ) 2, D (s * (s + 3)) = 0 := by
  have maps : MapsTo (fun s : ℝ => s * (s + 3)) (Icc 0 2) (Icc 0 10) := by
    intro s ⟨hs, ht⟩
    have upper := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ s + 5 by linarith)
    exact ⟨mul_nonneg hs (by linarith), by dsimp; nlinarith⟩
  have cont := regular.comp (f := fun s : ℝ => s * (s + 3)) (by fun_prop) maps
  apply intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) cont
  exact ⟨by simpa [Function.comp_apply] using left, by norm_num [Function.comp_apply]; exact right⟩

noncomputable def atomCoefficient (A d : ℝ) : ℝ :=
  A * Real.Gamma d * Real.Gamma (3 - 2*d) / Real.Gamma (2-d)

/-- F09. σ < 27/16 is exactly the upper bound for 2Δ < 3/2 on this branch. -/
theorem light_atom_positive {σ A : ℝ} (mass : 0 < σ) (light : σ < 27/16) (norm : 0 < A) :
    let Δ := 3/2 - Real.sqrt (9/4 - σ)
    0 < Δ ∧ 2*Δ < 3/2 ∧ 0 < 2*Δ*(3-2*Δ) ∧
      0 < atomCoefficient A Δ ^ 2 / atomCoefficient A (2*Δ) := by
  dsimp only
  let d := 3/2 - Real.sqrt (9/4 - σ)
  have hs := Real.sq_sqrt (show 0 ≤ 9/4 - σ by linarith)
  have hn := Real.sqrt_nonneg (9/4 - σ)
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hlight : 2*d < 3/2 := by dsimp [d]; nlinarith
  have posC (u : ℝ) (hu : 0 < u) (hlt : u < 3/2) : 0 < atomCoefficient A u := by
    unfold atomCoefficient
    exact div_pos (mul_pos (mul_pos norm (Real.Gamma_pos_of_pos hu))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  exact ⟨hd, hlight, mul_pos (by linarith : 0 < 2*d) (by linarith : 0 < 3-2*d),
    div_pos (sq_pos_of_pos (posC d hd (by linarith))) (posC (2*d) (by linarith) hlight)⟩

/-- F17. The constraint and geometric transfer of a homogeneous mode in H = 1 units.
The linear relation also applies to modes with zero curvature amplitude. -/
theorem curvature_transfer {s : ℝ} {coupling δT δρ δR δH δQ : ℂ} (growth : 0 < s)
    (ward : ((s:ℂ)+4)*δρ = -δT) (traceEq : δR = -coupling*δT)
    (scalar : δR = 6*((s:ℂ)+4)*δH) (tidal : δQ = -((s:ℂ)+2)*δH) :
    let gain := -(s+2)/(6*(s+4))
    6*δH = coupling*δρ ∧ δQ = (gain:ℂ)*δR ∧ gain < 0 ∧
      (δR ≠ 0 → δQ/δR = (gain:ℂ)) := by
  have hs : 0 < s+4 := by linarith
  have regular : (s:ℂ)+4 ≠ 0 := by exact_mod_cast hs.ne'
  dsimp only
  have transfer : δQ = ((-(s+2)/(6*(s+4)) : ℝ):ℂ) * δR := by
    rw [scalar, tidal]
    push_cast
    field_simp [regular]
  refine ⟨?_, transfer, div_neg_of_neg_of_pos (by linarith) (by positivity), ?_⟩
  · apply mul_right_cancel₀ regular
    linear_combination -coupling * ward + traceEq - scalar
  · intro hR
    exact (div_eq_iff hR).mpr transfer

/-- F17. At s=1 zero amplitudes satisfy all four linear equations. The literal
quotient then fails in Lean's total division convention. -/
theorem zero_curvature_example :
    ∃ δT δρ δR δH δQ : ℂ,
      (1+4)*δρ = -δT ∧ δR = -δT ∧ δR = 6*(1+4)*δH ∧ δQ = -(1+2)*δH ∧
      δR = 0 ∧ δQ/δR ≠ -(1+2)/(6*(1+4)) := by
  exact ⟨0, 0, 0, 0, 0, by norm_num⟩

#print axioms zero_curvature_example
#print axioms ward_acceleration
#print axioms auxiliary_response
#print axioms auxiliary_hessian
#print axioms positive_growth_zero
#print axioms light_atom_positive
#print axioms curvature_transfer
end DeSitter.S2
