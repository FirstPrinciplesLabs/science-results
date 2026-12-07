import DeSitter.Top10.Affine
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace DeSitter.S1
open Filter Real Set Metric
open scoped Topology
noncomputable section

/-- D34. z = C/w₀. The common angular domain is V; N is the background-dependent squared norm.
Only the l = 3 instance of the uniform lower estimate is required. -/
theorem higher_static_forms {V : Type*} [Zero V]
    (q : ℝ → ℝ → ℝ → ℕ → V → ℝ) (N : ℝ → ℝ → ℝ → V → ℝ) (ε : ℝ → ℝ) (w₀ : ℝ)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hnorm : ∀ z > 0, ∀ x ∈ Icc (11/35:ℝ) (17/35), ∀ w ∈ Icc w₀ 1,
      ∀ v ≠ 0, 0 < N z x w v)
    (hshift : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (11/35:ℝ) (17/35), ∀ w ∈ Icc w₀ 1,
      ∀ l : ℕ, 2 ≤ l → ∀ v, q z x w l v = q z x w 2 v + ((l:ℝ)*(l+1)-6)*N z x w v)
    (hthree : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (11/35:ℝ) (17/35), ∀ w ∈ Icc w₀ 1,
      ∀ v, (41/36-ε z)*N z x w v ≤ q z x w 3 v) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (11/35:ℝ) (17/35), ∀ w ∈ Icc w₀ 1,
      ∀ l : ℕ, 3 ≤ l → ∀ v ≠ 0, 0 < q z x w l v := by
  filter_upwards [hε.eventually_lt_const (by norm_num : (0:ℝ) < 41/36),
    hshift, hthree, self_mem_nhdsWithin] with z he shift three hz
  intro x hx w hw l hl v hv
  have h3 := three x hx w hw v
  rw [shift x hx w hw 3 (by decide) v] at h3
  rw [shift x hx w hw l (by omega) v]
  have hN := hnorm z hz x hx w hw v hv
  have hl' : 3 ≤ (l:ℝ) := by exact_mod_cast hl
  have hinc : 0 ≤ ((l:ℝ)*(l+1)-12)*N z x w v :=
    mul_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ (l:ℝ)+4 by positivity)]) hN.le
  norm_num at h3
  nlinarith [mul_pos (sub_pos.mpr he) hN]

/-- D38. Normalized energy on an arbitrary affine shape with factor F and trace T. -/
theorem shear_shift (χ η F T : ℝ) :
    (1-F-χ*(T-3)/6) + η/2*(T-3) = 1-F-(χ-3*η)*(T-3)/6 ∧
    (2/15-(χ-3*η)/3 = 0 ↔ χ = 3*η+2/5) ∧
    (0 < 2/15-(χ-3*η)/3 ↔ χ < 3*η+2/5) := by
  refine ⟨by ring, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

open DeSitter.Top10

private theorem prolate_factor_bounded {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ shapeFactor t ∧ shapeFactor t ≤ 8 := by
  have ht0 : 0 < t := by linarith
  have hp : (2:ℝ)^6 ≤ t^6 := pow_le_pow_left₀ (by norm_num) ht 6
  have hd : 0 < t^6 := by positivity
  have hfrac : 1/t^6 ≤ 1/2 := (div_le_iff₀ hd).mpr (by norm_num at hp; linarith)
  let z := √(1-1/t^6)
  have hzsq : z^2 = 1-1/t^6 := sq_sqrt (by linarith)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hz : 1/2 ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hz1 : z < 1 := by nlinarith [one_div_pos.mpr hd, sq_nonneg (z-1)]
  have hlog : (1+z)/(1-z) = (1+z)^2*t^6 := by
    apply (div_eq_iff (by linarith)).mpr
    field_simp at hzsq
    linear_combination (1+z)*hzsq
  have hval : artanh z = log (1+z) + 3*log t := by
    rw [artanh_eq_half_log ⟨by linarith, hz1.le⟩, hlog, log_mul (by positivity) hd.ne',
      log_pow, log_pow]
    ring
  unfold shapeFactor
  split_ifs with h
  · linarith
  change 0 ≤ (1/t)^2*artanh z/z ∧ (1/t)^2*artanh z/z ≤ 8
  refine ⟨by positivity [Real.artanh_nonneg hz0], ?_⟩
  rw [div_le_iff₀ (by linarith), hval]
  have h1 := log_le_sub_one_of_pos (show 0 < 1+z by linarith)
  have h2 := log_le_sub_one_of_pos ht0
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg t), sq_nonneg (t-1)]

theorem shear_prolate_boundary (χ η : ℝ) :
    Tendsto (fun t => affineEnergy χ t + η/2*(axesSq t-3)) atTop atBot ↔ 3*η < χ := by
  have grow := (affine_runaway (1/5) (by norm_num) (by norm_num)).2.2.1
  have eqn (t : ℝ) := (shear_shift χ η (shapeFactor t) (axesSq t)).1
  constructor
  · intro h
    by_contra! hn
    obtain ⟨t, hsmall, ht, haxes⟩ := ((h.eventually_lt_atBot (-8)).and
      ((eventually_ge_atTop (2:ℝ)).and (grow.eventually_ge_atTop 3))).exists
    change affineEnergy χ t + η/2*(axesSq t-3) < -8 at hsmall
    unfold affineEnergy at hsmall
    rw [eqn] at hsmall
    nlinarith [(prolate_factor_bounded ht).2, mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hn) (sub_nonneg.mpr haxes)]
  · intro h
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [grow.eventually_gt_atTop (3+6*(1-b)/(χ-3*η)),
      eventually_ge_atTop (2:ℝ)] with t hbig ht
    unfold affineEnergy
    rw [eqn]
    have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp (show 6*(1-b)/(χ-3*η) < axesSq t-3 by linarith)
    nlinarith [(prolate_factor_bounded ht).1]

/-- D39. The two radii in y(X)=R Y(X/R) cancel in its derivative,
so the physical map inherits the unit Jacobian. -/
theorem rescale_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E → E} {R : ℝ} (hR : 0 < R) (X : E) {D : E →L[ℝ] E}
    (hd : HasFDerivAt Y D (R⁻¹ • X)) :
    HasFDerivAt (fun x => R • Y (R⁻¹ • x)) D X := by
  have hin := (hasFDerivAt_id (𝕜 := ℝ) X).const_smul R⁻¹
  convert (hd.comp X hin).const_smul R using 1
  · rfl
  · ext v
    simp [smul_smul, hR.ne']

/-- Dimensional energy obtained by undoing the normalization ρ H² R⁵. -/
def physicalEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (energy : (E → E) → ℝ) (ρ H R : ℝ) (y : E → E) : ℝ :=
  (ρ*H^2*R^5)*energy (fun ξ => R⁻¹ • y (R • ξ))

/-- A finite bound on the entire physical image at even one slice is equivalent to
a finite bound on the competitor's reference image. This lemma needs no regularity. -/
theorem image_bound_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → E) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∃ b : ℝ, ∀ X, ‖X‖ ≤ R → H*‖R • Y (R⁻¹ • X)‖ ≤ b) ↔
      ∃ b : ℝ, ∀ ξ, ‖ξ‖ ≤ 1 → ‖Y ξ‖ ≤ b := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b/(H*R), fun ξ hξ => ?_⟩
    have hX : ‖R • ξ‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      simpa using mul_le_mul_of_nonneg_left hξ hR.le
    have h := hb (R • ξ) hX
    simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR] at h
    exact (le_div_iff₀ (mul_pos hH hR)).mpr (by linarith)
  · rintro ⟨b, hb⟩
    refine ⟨H*R*b, fun X hX => ?_⟩
    have hi : ‖R⁻¹ • X‖ ≤ 1 := by
      simp [norm_smul, abs_of_pos hR, inv_mul_eq_div, div_le_one hR, hX]
    simpa [norm_smul, abs_of_pos hR, mul_assoc] using
      mul_le_mul_of_nonneg_left (hb _ hi) (mul_pos hH hR).le

theorem compact_image_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Y : E → E) (hY : ContinuousOn Y (closedBall 0 1)) :
    ∃ b : ℝ, ∀ ξ, ‖ξ‖ ≤ 1 → ‖Y ξ‖ ≤ b := by
  obtain ⟨u, _, hu⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hY.norm
  exact ⟨‖Y u‖, fun ξ hξ => hu (by simpa [mem_closedBall] using hξ)⟩

theorem subhorizon_competitor {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → E) (energy : (E → E) → ℝ)
    (hY : ∃ b : ℝ, ∀ ξ, ‖ξ‖ ≤ 1 → ‖Y ξ‖ ≤ b) (hbetter : energy Y < energy id)
    (H R ρ : ι → ℝ) (hH : ∀ i, 0 < H i) (hR : ∀ i, 0 < R i) (hρ : ∀ i, 0 < ρ i)
    (L : Filter ι) (hsmall : Tendsto (fun i => H i * R i) L (𝓝 0)) :
    let y := fun i X => R i • Y ((R i)⁻¹ • X)
    (∀ i, physicalEnergy energy (ρ i) (H i) (R i) (y i) <
      physicalEnergy energy (ρ i) (H i) (R i) id) ∧
    ∃ bound : ι → ℝ, Tendsto bound L (𝓝 0) ∧
      ∀ i X, ‖X‖ ≤ R i → H i * ‖y i X‖ ≤ bound i := by
  dsimp only
  constructor
  · intro i
    simpa [physicalEnergy, smul_smul, (hR i).ne', Function.id_def] using
      mul_lt_mul_of_pos_left hbetter (show 0 < ρ i * H i^2 * R i^5 by positivity [hR i, hH i, hρ i])
  · obtain ⟨b, hb⟩ := hY
    refine ⟨fun i => (H i * R i)*b, by simpa using hsmall.mul_const b, ?_⟩
    intro i X hX
    have hi := hR i
    have hin : ‖(R i)⁻¹ • X‖ ≤ 1 := by
      simp [ norm_smul, abs_of_pos hi, inv_mul_eq_div, div_le_one hi, hX]
    have hbound := hb _ hin
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (mul_nonneg (hH i).le hi.le)

#print axioms higher_static_forms
#print axioms shear_shift
#print axioms shear_prolate_boundary
#print axioms rescale_derivative
#print axioms image_bound_iff
#print axioms compact_image_bound
#print axioms subhorizon_competitor
end
end DeSitter.S1
