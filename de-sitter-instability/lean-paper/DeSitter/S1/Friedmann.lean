import DeSitter.Base.Level4Bounce
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace DeSitter.S1
open Filter Real Set
open scoped Topology

/-- E01. The trace source is exact before setting the trace to zero. -/
theorem trace_source {a ρ : ℝ → ℝ} {t v d p : ℝ} (ha : 0 < a t)
    (hv : HasDerivAt a v t) (hd : HasDerivAt ρ d t)
    (hcons : d + 3*(v/a t)*(ρ t+p) = 0) :
    HasDerivAt (fun u => a u^4*ρ u) ((v/a t)*a t^4*(ρ t-3*p)) t := by
  convert (hv.pow 4).mul hd using 1
  simp only [Pi.pow_apply]
  field_simp [ha.ne'] at hcons ⊢
  linear_combination -(a t)^3*hcons

theorem radiation_charge_constant {U : Set ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    {a ρ p v d : ℝ → ℝ} (ha : ∀ t ∈ U, 0 < a t)
    (hv : ∀ t ∈ U, HasDerivAt a (v t) t) (hd : ∀ t ∈ U, HasDerivAt ρ (d t) t)
    (hcons : ∀ t ∈ U, d t + 3*(v t/a t)*(ρ t+p t) = 0)
    (htrace : ∀ t ∈ U, ρ t = 3*p t) {t u : ℝ} (ht : t ∈ U) (hu : u ∈ U) :
    a t^4*ρ t = a u^4*ρ u := by
  have D (x : ℝ) (hx : x ∈ U) : HasDerivAt (fun y => a y^4*ρ y) 0 x := by
    simpa only [htrace x hx, sub_self, mul_zero] using
      trace_source (ha x hx) (hv x hx) (hd x hx) (hcons x hx)
  exact ho.is_const_of_deriv_eq_zero hc (fun x hx => (D x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (D x hx).deriv) ht hu

/-- E07. The outer contracting solution at k = 1/4 in the squared-radius coordinate. -/
theorem critical_outer_limit {ym : ℝ} (hm : 1/2 < ym) :
    let y := DeSitter.Bounce.radiusSq 0 (ym-1/2)
    (∀ t, y t - 1/2 = (ym-1/2)*exp (-2*t) ∧ 1/2 < y t) ∧
    StrictAnti y ∧ Tendsto y atTop (𝓝 (1/2)) := by
  dsimp only
  have eqn : DeSitter.Bounce.radiusSq 0 (ym-1/2) =
      fun t => 1/2 + (ym-1/2)*exp (-2*t) := by funext; simp [DeSitter.Bounce.radiusSq]
  rw [eqn]
  refine ⟨fun t => ⟨by ring, lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hm) (exp_pos _))⟩, ?_, ?_⟩
  · intro a b hab
    exact add_lt_add_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (show -2*b < -2*a by linarith)) (sub_pos.mpr hm)) _
  · have e := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
    simpa using (e.const_mul (ym-1/2)).const_add (1/2:ℝ)

/-- E08. Real fractional powers on the positive preparation scale. -/
theorem joint_scaling {γ A : ℝ} (hg : 0 < γ) (hA : 0 < A) :
    γ*(γ^(1/3:ℝ))^2/(A*γ^(5/12:ℝ))^4 = (A^4)⁻¹ := by
  rw [mul_pow, ← Real.rpow_mul_natCast hg.le, ← Real.rpow_mul_natCast hg.le]
  have he : γ * γ^((1/3:ℝ)*(2:ℕ)) = γ^((5/12:ℝ)*(4:ℕ)) := by
    nth_rw 1 [← Real.rpow_one γ]
    rw [← Real.rpow_add hg]
    norm_num
  rw [he]
  field_simp

theorem matching_slice_limit {ι : Type*} {L : Filter ι} {η : ι → ℝ} (k : ℝ)
    (hm : Tendsto η L (𝓝 0)) : Tendsto (fun i => k*(η i)^4) L (𝓝 0) := by
  simpa using (hm.pow 4).const_mul k

/-- E18. Units H = 1, calibrated Ricci contraction Q = 3 - 3 a''/a. -/
theorem tidal_calibration {a k acc : ℝ} (ha : 0 < a) (hacc : acc = a-k/a^3) :
    3 - 3*acc/a = 3*k/a^4 := by rw [hacc]; field_simp; ring

theorem tidal_static {a : ℝ} (hstatic : a^2 = 1/2) : 3*(1/4)/a^4 = 3 := by
  rw [show a^4 = (a^2)^2 by ring, hstatic]; norm_num

theorem tidal_outer_bound {a k : ℝ} (hk : 0 < k) (hsub : k < 1/4)
    (houter : DeSitter.Algebra.outerRoot k ≤ a^2) : 3*k/a^4 ≤ 3 := by
  have h := (DeSitter.Algebra.frw_subcritical hk hsub).2.2.1.trans_le houter
  have h4 : 1/4 < a^4 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a^2 + 1/2 by positivity)]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem tidal_collapse {ι : Type*} {L : Filter ι} {a : ι → ℝ} {k : ℝ} (hk : 0 < k)
    (hc : Tendsto a L (𝓝[>] 0)) : Tendsto (fun i => 3*k/a i^4) L atTop := by
  have h := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_inv_nhdsGT_zero.comp hc)
  simpa [Function.comp_def, div_eq_mul_inv] using h.const_mul_atTop (show 0 < 3*k by positivity)

#print axioms trace_source
#print axioms radiation_charge_constant
#print axioms critical_outer_limit
#print axioms joint_scaling
#print axioms matching_slice_limit
#print axioms tidal_calibration
#print axioms tidal_static
#print axioms tidal_outer_bound
#print axioms tidal_collapse
end DeSitter.S1
