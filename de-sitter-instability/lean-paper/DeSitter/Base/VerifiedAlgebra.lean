import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Algebra from the fluid spectrum, the Friedmann constraint and the coefficient of R.
The input equations and the upper-branch Wick square are supplied by the paper. -/

namespace DeSitter.Algebra

open Filter Finset
open scoped Topology

noncomputable section

/-- The frequency squared in units of H², with r = ρ/ρ_Λ. -/
def frequencySq (r : ℝ) (ℓ : ℕ) : ℝ :=
  r * ℓ * (ℓ - 1 : ℝ) / (2 * ℓ + 1) - ℓ

def threshold (ℓ : ℕ) : ℝ := 2 + 3 / (ℓ - 1 : ℝ)

/-- The ℓ = 1 translation has ω²/H² = -1 at every density. -/
theorem translation_frequency (r : ℝ) : frequencySq r 1 = -1 := by norm_num [frequencySq]

/-- The positive prefactor identifies both the marginal and strictly unstable modes. -/
theorem shape_threshold (r : ℝ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (frequencySq r ℓ = 0 ↔ r = threshold ℓ) ∧
    (frequencySq r ℓ < 0 ↔ r < threshold ℓ) := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm : 0 < (ℓ : ℝ) - 1 := by linarith
  have hd : 0 < 2 * (ℓ : ℝ) + 1 := by positivity
  have hp : 0 < (ℓ : ℝ) * (ℓ - 1 : ℝ) / (2 * ℓ + 1) := by positivity
  have factor : frequencySq r ℓ =
      (ℓ * (ℓ - 1 : ℝ) / (2 * ℓ + 1)) * (r - threshold ℓ) := by
    unfold frequencySq threshold
    field_simp [hm.ne', hd.ne']
    ring
  rw [factor]
  constructor
  · simp [hp.ne', sub_eq_zero]
  · simpa only [mul_zero, sub_neg] using
      (mul_lt_mul_iff_right₀ hp (b := r - threshold ℓ) (c := 0))

theorem threshold_values : threshold 2 = 5 ∧ threshold 3 = 7 / 2 ∧ threshold 4 = 3 := by
  norm_num [threshold]

theorem threshold_limit : Tendsto threshold atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop
  unfold threshold
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_const_nhds.div_atTop (g := fun n : ℕ => (n : ℝ) - 1) (a := (3 : ℝ)) h)

/-- T3's strict upper cutoff. It equals one when there are no unstable shape modes. -/
def lastUnstable (r : ℝ) : ℕ := ⌈1 + 3 / (r - 2)⌉₊ - 1

theorem unstable_iff_le_cutoff {r : ℝ} (hr : 2 < r) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    frequencySq r ℓ < 0 ↔ ℓ ≤ lastUnstable r := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd : 0 < (ℓ : ℝ) - 1 := by linarith
  have hr' := sub_pos.mpr hr
  have hceil : 0 < ⌈1 + 3 / (r - 2)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [(shape_threshold r ℓ hℓ).2]
  unfold threshold lastUnstable
  rw [show ℓ ≤ ⌈1 + 3 / (r - 2)⌉₊ - 1 ↔ ℓ < ⌈1 + 3 / (r - 2)⌉₊ by omega,
    Nat.lt_ceil, ← sub_lt_iff_lt_add', ← sub_lt_iff_lt_add', lt_div_iff₀ hd, lt_div_iff₀ hr']
  rw [mul_comm]

/-- Sum the spherical-harmonic multiplicities beginning at the quadrupole. -/
theorem shape_multiplicity_sum (L : ℕ) :
    ∑ ℓ ∈ Icc 2 L, (2 * ℓ + 1) = (L - 1) * (L + 3) := by
  induction L with
  | zero => simp
  | succ L ih =>
    cases L with
    | zero => decide
    | succ n =>
      rw [sum_Icc_succ_top (by omega), ih]
      simp only [Nat.succ_sub_one]
      ring

/-- The set characterization excludes every marginal multipole, including at r = 5. -/
theorem unstable_shape_count {r : ℝ} (hr : 2 < r) :
    {ℓ : ℕ | 2 ≤ ℓ ∧ frequencySq r ℓ < 0} = ↑(Icc 2 (lastUnstable r)) ∧
    ∑ ℓ ∈ Icc 2 (lastUnstable r), (2 * ℓ + 1) =
      (lastUnstable r - 1) * (lastUnstable r + 3) := by
  refine ⟨?_, shape_multiplicity_sum _⟩
  ext ℓ
  simp only [Set.mem_ofPred_eq, mem_coe, mem_Icc]
  exact and_congr_right fun hℓ => unstable_iff_le_cutoff hr hℓ

/-- At and above the quadrupole threshold the strict negative-mode count is zero. -/
theorem no_unstable_shapes {r : ℝ} (hr : 5 ≤ r) :
    {ℓ : ℕ | 2 ≤ ℓ ∧ frequencySq r ℓ < 0} = ∅ := by
  have hcut : ⌈1 + 3 / (r - 2)⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
    have h : 3 / (r - 2) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    norm_num
    linarith)
  rw [(unstable_shape_count (by linarith : 2 < r)).1]
  have h : lastUnstable r < 2 := by unfold lastUnstable; omega
  simp [Finset.Icc_eq_empty_of_lt h]

/-- At and below the limiting threshold every finite multipole ℓ ≥ 2 is unstable. -/
theorem all_shapes_unstable {r : ℝ} (hr : r ≤ 2) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    frequencySq r ℓ < 0 := by
  apply (shape_threshold r ℓ hℓ).2.mpr
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  exact hr.trans_lt (lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith)))

/-- Squared expansion rate, written in the positive squared radius x = a². -/
def frwRateSq (k x : ℝ) : ℝ := x - 1 + k / x

private theorem rate_mul_radius {x : ℝ} (hx : 0 < x) (k : ℝ) :
    frwRateSq k x * x = x ^ 2 - x + k := by
  unfold frwRateSq
  field_simp

def innerRoot (k : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * k)) / 2
def outerRoot (k : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * k)) / 2

private theorem frw_factor {k : ℝ} (hk : k ≤ 1 / 4) (x : ℝ) :
    x ^ 2 - x + k = (x - innerRoot k) * (x - outerRoot k) := by
  unfold innerRoot outerRoot
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 4 * k by linarith)]

theorem frw_turning_points {k x : ℝ} (hx : 0 < x) :
    frwRateSq k x = 0 ↔ k ≤ 1 / 4 ∧ (x = innerRoot k ∨ x = outerRoot k) := by
  rw [← mul_eq_zero_iff_right hx.ne', rate_mul_radius hx]
  constructor
  · intro h
    have hk : k ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    exact ⟨hk, by simpa [frw_factor hk, sub_eq_zero] using h⟩
  · rintro ⟨hk, h⟩
    simpa [frw_factor hk, sub_eq_zero] using h

/-- Below the critical radiation density the forbidden interval separates two branches. -/
theorem frw_subcritical {k : ℝ} (hk : 0 < k) (hcrit : k < 1 / 4) :
    0 < innerRoot k ∧ innerRoot k < 1 / 2 ∧ 1 / 2 < outerRoot k ∧
    ∀ x : ℝ, 0 < x → (0 ≤ frwRateSq k x ↔ x ≤ innerRoot k ∨ outerRoot k ≤ x) := by
  have hD : 0 < 1 - 4 * k := by linarith
  have hs := Real.sqrt_pos.2 hD
  have hs' : Real.sqrt (1 - 4 * k) < 1 := by
    nlinarith [Real.sq_sqrt hD.le]
  have hi : innerRoot k < 1 / 2 := by unfold innerRoot; linarith
  have ho : 1 / 2 < outerRoot k := by unfold outerRoot; linarith
  refine ⟨by unfold innerRoot; linarith, hi, ho, ?_⟩
  intro x hx
  rw [← mul_nonneg_iff_of_pos_right hx, rate_mul_radius hx, frw_factor hcrit.le,
    mul_nonneg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem frw_critical {x : ℝ} (hx : 0 < x) :
    frwRateSq (1 / 4) x = (x - 1 / 2) ^ 2 / x ∧
    (frwRateSq (1 / 4) x = 0 ↔ x = 1 / 2) := by
  constructor
  · apply (eq_div_iff hx.ne').mpr
    rw [rate_mul_radius hx]
    ring
  · norm_num [frw_turning_points hx, innerRoot, outerRoot]

theorem frw_supercritical {k : ℝ} (hk : 1 / 4 < k) {x : ℝ} (hx : 0 < x) :
    0 < frwRateSq k x := by
  rw [← mul_pos_iff_of_pos_right hx, rate_mul_radius hx]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Algebraic bounce test: at a positive turning radius the FRW acceleration
`a - k/a³` is positive precisely on the outer simple root. -/
theorem frw_bounce_threshold (k : ℝ) :
    (∃ a : ℝ, 0 < a ∧ frwRateSq k (a ^ 2) = 0 ∧ 0 < a - k / a ^ 3) ↔ k < 1 / 4 := by
  constructor
  · rintro ⟨a, ha, hzero, hacc⟩
    have hx : 0 < a ^ 2 := by positivity
    obtain ⟨hk, _⟩ := (frw_turning_points hx).mp hzero
    apply lt_of_le_of_ne hk
    rintro rfl
    have he := (frw_critical hx).2.mp hzero
    have h := (div_lt_iff₀ (show 0 < a ^ 3 by positivity)).mp (sub_pos.mp hacc)
    nlinarith [congrArg (fun x : ℝ => x ^ 2) he]
  · intro hk
    let x := outerRoot k
    have houter : 1 / 2 < x := by
      dsimp [x, outerRoot]; linarith [Real.sqrt_pos.mpr (show 0 < 1 - 4 * k by linarith)]
    have hx : 0 < x := by linarith
    have ha := Real.sqrt_pos.mpr hx
    have hroot := (frw_turning_points hx).mpr ⟨hk.le, Or.inr rfl⟩
    refine ⟨Real.sqrt x, ha, by simpa [Real.sq_sqrt hx.le] using hroot, ?_⟩
    apply sub_pos.mpr
    apply (div_lt_iff₀ (pow_pos ha 3)).mpr
    calc
      k < x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr houter) hx, rate_mul_radius hx k]
      _ = Real.sqrt x * Real.sqrt x ^ 3 := by
        calc
          x ^ 2 = (Real.sqrt x ^ 2) ^ 2 := by rw [Real.sq_sqrt hx.le]
          _ = _ := by ring

/-- The paper defines 1/(16π G_eff) by N times its per-field coefficient of R.
Only the sign of the computed Wick square F is needed. -/
theorem effective_gravity_positive {N : ℕ} (hN : 0 < N) {F G_eff : ℝ} (hF : 0 ≤ F)
    (hcoeff : 1 / (16 * Real.pi * G_eff) =
      N * (1 / (16 * Real.pi * (1e-4 : ℝ)) - ((-0.01 : ℝ) / 2) * F)) : 0 < G_eff := by
  have hbase : 0 < 1 / (16 * Real.pi * (1e-4 : ℝ)) := by positivity
  have hc : 0 < 1 / (16 * Real.pi * (1e-4 : ℝ)) - ((-0.01 : ℝ) / 2) * F := by linarith
  have h : 0 < 1 / (16 * Real.pi * G_eff) := by
    rw [hcoeff]
    exact mul_pos (Nat.cast_pos.mpr hN) hc
  exact (mul_pos_iff_of_pos_left (show 0 < 16 * Real.pi by positivity)).mp (one_div_pos.mp h)

/-- Specialization to the printed H = 1 input in step_c_backgrounds.csv
(Hadamard subtraction at μ = 1). The decimal is an input to the sign check. -/
theorem upper_branch_effective_gravity {N : ℕ} (hN : 0 < N) {G_eff : ℝ}
    (hcoeff : 1 / (16 * Real.pi * G_eff) = N *
      (1 / (16 * Real.pi * (1e-4 : ℝ)) - ((-0.01 : ℝ) / 2) * 263.86801124552034688590510456191)) :
    0 < G_eff :=
  effective_gravity_positive hN (by norm_num) hcoeff

#print axioms translation_frequency
#print axioms shape_threshold
#print axioms threshold_values
#print axioms threshold_limit
#print axioms unstable_iff_le_cutoff
#print axioms shape_multiplicity_sum
#print axioms unstable_shape_count
#print axioms no_unstable_shapes
#print axioms all_shapes_unstable
#print axioms frw_turning_points
#print axioms frw_subcritical
#print axioms frw_critical
#print axioms frw_supercritical
#print axioms frw_bounce_threshold
#print axioms effective_gravity_positive
#print axioms upper_branch_effective_gravity

end
end DeSitter.Algebra
