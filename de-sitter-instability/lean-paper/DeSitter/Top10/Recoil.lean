import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic
open Real Filter Set
open scoped Topology
namespace DeSitter.Top10
noncomputable section

/-- Hr is the spatial embedding coordinate of the boosted central geodesic in H units. -/
def properRadius (H η τ : ℝ) := sinh η * sinh (H*τ)
def staticRadius (H v t : ℝ) :=
  let u := v*sinh (H*t)
  u/√(1+u^2)
def tubeTime (H v α : ℝ) := arsinh (α/(v*√(1-α^2)))/H

theorem proper_horizon (H η : ℝ) (hH : 0 < H) (hη : 0 < η) :
    let τ := log (cosh (η/2)/sinh (η/2))/H
    0 < τ ∧ ∀ t, properRadius H η t = 1 ↔ t=τ := by
  dsimp only
  have hp := sinh_pos_iff.mpr (show 0 < η/2 by linarith)
  have hc := cosh_pos (η/2)
  have hη' := sinh_pos_iff.mpr hη
  have hid : sinh η = 2*sinh (η/2)*cosh (η/2) := by
    convert sinh_two_mul (η/2) using 2
    ring
  have hit : sinh (log (cosh (η/2)/sinh (η/2))) = (sinh η)⁻¹ := by
    rw [sinh_log (div_pos hc hp),hid]
    field_simp [hc.ne',hp.ne']
    nlinarith [cosh_sq_sub_sinh_sq (η/2)]
  constructor
  · apply div_pos _ hH
    apply sinh_pos_iff.mp
    rwa [hit,inv_pos]
  · intro t
    unfold properRadius
    rw [eq_div_iff hH.ne',mul_comm t H,← @sinh_inj (H*t) (log (cosh (η/2)/sinh (η/2))),hit]
    constructor <;> intro h <;> field_simp [hη'.ne'] at h ⊢ <;> linarith

theorem static_tube (H v α : ℝ) (hH : 0 < H) (hv : 0 < v) (hα : 0 < α) (h1 : α < 1) :
    0 < tubeTime H v α ∧ staticRadius H v (tubeTime H v α) = α ∧
    ∀ t, staticRadius H v t < 1 := by
  have hq : 0 < 1-α^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+α by linarith)]
  have hs := sqrt_pos.mpr hq
  have hsq := sq_sqrt hq.le
  have harg : H*tubeTime H v α = arsinh (α/(v*√(1-α^2))) := by
    unfold tubeTime; field_simp
  refine ⟨div_pos (arsinh_pos_iff.mpr (by positivity)) hH,?_,?_⟩
  · unfold staticRadius
    rw [harg,sinh_arsinh,show v*(α/(v*√(1-α^2))) = α/√(1-α^2) by field_simp]
    have hroot : √(1+(α/√(1-α^2))^2) = 1/√(1-α^2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [sq_sqrt (by positivity)]
      field_simp
      nlinarith
    dsimp only
    rw [hroot]
    field_simp
  · intro t
    let u := v*sinh (H*t)
    change u/√(1+u^2) < 1
    rw [div_lt_iff₀ (sqrt_pos.mpr (by positivity)),one_mul]
    nlinarith [sq_sqrt (show 0 ≤ 1+u^2 by positivity),sqrt_nonneg (1+u^2)]

theorem static_horizon (H v : ℝ) (hH : 0 < H) (hv : 0 < v) :
    Tendsto (tubeTime H v) (𝓝[<] 1) atTop := by
  have hα : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hq : Tendsto (fun x : ℝ => v*√(1-x^2)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := v)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub (hα.pow 2)).sqrt
    · filter_upwards [self_mem_nhdsWithin, hα.eventually_const_lt (by norm_num : (0:ℝ)<1)] with x hx hx'
      apply mul_pos hv (sqrt_pos.mpr _)
      change x < 1 at hx
      nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < 1+x by linarith)]
  have hd := hα.pos_mul_atTop (by norm_num : (0:ℝ)<1) (tendsto_inv_nhdsGT_zero.comp hq)
  have ha : Tendsto arsinh atTop atTop := sinhOrderIso.symm.tendsto_atTop
  unfold tubeTime
  simpa [div_eq_mul_inv,Function.comp_def] using
    (ha.comp hd).atTop_mul_const (inv_pos.mpr hH)

/-- The two expressions for the embedding time X⁰ at a fixed worldtube
give its old static crossing time on the very same boosted orbit. -/
theorem same_orbit_tube_time {H η τ t α : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hα : 0 < α) (h1 : α < 1) (hr : properRadius H η τ = α)
    (hX : √(1-α^2)*sinh (H*t) = cosh η*sinh (H*τ)) :
    t = tubeTime H (tanh η) α := by
  have hq : 0 < 1-α^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+α by linarith)]
  have hs := sqrt_pos.mpr hq
  have hη' := sinh_pos_iff.mpr hη
  have hc := cosh_pos η
  unfold properRadius at hr
  unfold tubeTime
  rw [eq_div_iff hH.ne',mul_comm t H, ← @sinh_inj (H*t) (arsinh _),sinh_arsinh,
    tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination sinh η * hX + cosh η * hr

/-- At a fixed tube the bounded correction to Ht-log(1/v) has a limit. -/
theorem tube_logarithmic {H α : ℝ} (hH : 0 < H) (hα : 0 < α) (h1 : α < 1) :
    Tendsto (fun v => H*tubeTime H v α-log (1/v)) (𝓝[>] 0)
      (𝓝 (log (2*α/√(1-α^2)))) := by
  have hq : 0 < 1-α^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+α by linarith)]
  let c := α/√(1-α^2)
  have hc : 0 < c := div_pos hα (sqrt_pos.mpr hq)
  have cont : ContinuousAt (fun v : ℝ => log (c+√(v^2+c^2))) 0 := by
    apply ContinuousAt.log (by fun_prop)
    positivity
  have hc0 : log (c+√((0:ℝ)^2+c^2))=log (2*α/√(1-α^2)) := by
    simp [sqrt_sq hc.le,c,two_mul,add_div]
  rw [← hc0]
  apply (cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change 0 < v at hv
  have hroot : √(1+(c/v)^2) = √(v^2+c^2)/v := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    simp only [div_pow, sq_sqrt (by positivity : 0 ≤ v^2+c^2)]
    field_simp [hv.ne']
  unfold tubeTime
  rw [mul_div_cancel₀ _ hH.ne', show α/(v*√(1-α^2))=c/v by dsimp [c]; ring,
    arsinh,hroot,← add_div,log_div (by positivity) hv.ne',log_div one_ne_zero hv.ne',log_one]
  ring

#print axioms same_orbit_tube_time
#print axioms tube_logarithmic
#print axioms proper_horizon
#print axioms static_tube
#print axioms static_horizon
end
end DeSitter.Top10
