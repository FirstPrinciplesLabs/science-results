/- Vendored from Xingyang Yu's QFTStrings library.
   Original path: QFTStrings/ClassicalMechanics/FreeParticleAction.lean -/
import Vendor.QFTStrings.ClassicalMechanics.NoetherCharge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Real one-coordinate free action with global C1 paths. Fixed positive oriented interval
and mass yield an attained minimum and pointwise uniqueness on Icc. The global
minimum is a project deduction from S12 print143–144, not a literal book claim. -/
noncomputable section
open MeasureTheory
open QFTStrings.ClassicalMechanics.NoetherCharge
namespace QFTStrings.ClassicalMechanics.FreeParticleAction

def action (m : ℝ) (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, freeL m t (q t) (velocity q t)

def meanVelocity (q : ℝ → ℝ) (a b : ℝ) : ℝ := (q b - q a) / (b - a)

def interpolant (q : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  q a + meanVelocity q a b * (t - a)

def changedPath (t : ℝ) : ℝ := 2 + 3 * t

def deformationPath (t : ℝ) : ℝ := t + t * (1 - t)

private def deformationPrimitive (t : ℝ) : ℝ :=
  4 * t - 4 * t ^ 2 + (4 / 3 : ℝ) * t ^ 3

theorem action_integrable (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hd : Continuous (deriv q)) :
  IntervalIntegrable (fun t => freeL m t (q t) (velocity q t)) volume a b := by
  simpa [freeL, velocity, div_eq_mul_inv] using
    (((hd.pow 2).const_mul m).mul_const (2 : ℝ)⁻¹).intervalIntegrable a b

theorem action_eq_square_integral (m : ℝ) (q : ℝ → ℝ) (a b : ℝ) :
  action m q a b = (m / 2) * ∫ t in a..b, (deriv q t) ^ 2 := by
  unfold action freeL velocity
  calc
    (∫ t in a..b, m * deriv q t ^ 2 / 2) =
        ∫ t in a..b, (m / 2) * deriv q t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem velocity_integral (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) :
  (∫ t in a..b, velocity q t) = q b - q a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hq t).hasDerivAt) (hd.intervalIntegrable a b)

private theorem fluctuation_integral (q : ℝ → ℝ) (a b c : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) :
  (∫ t in a..b, (deriv q t - c) ^ 2) =
    (∫ t in a..b, (deriv q t) ^ 2) - 2 * c * (q b - q a) + (b - a) * c ^ 2 := by
  have hi : IntervalIntegrable (deriv q) volume a b := hd.intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t => deriv q t ^ 2) volume a b := (hd.pow 2).intervalIntegrable a b
  have hic : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  have he : (fun t => (deriv q t - c) ^ 2) =
      (fun t => (deriv q t ^ 2 - (2 * c) * deriv q t) + c ^ 2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add (hi2.sub (hi.const_mul (2 * c))) hic,
    intervalIntegral.integral_sub hi2 (hi.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  rw [show (∫ t in a..b, deriv q t) = q b - q a from velocity_integral q a b hq hd]
  simp only [smul_eq_mul]

private theorem square_integral_zero_iff (f : ℝ → ℝ) (a b : ℝ)
  (hf : Continuous f) (hab : a < b) :
  (∫ t in a..b, (f t) ^ 2) = 0 ↔ ∀ t ∈ Set.Icc a b, f t = 0 := by
  constructor
  · intro hz t ht
    by_contra hn
    have hp := intervalIntegral.integral_pos hab (hf.pow 2).continuousOn
      (fun x _ => sq_nonneg (f x)) ⟨t, ht, sq_pos_of_ne_zero hn⟩
    change 0 < ∫ x in a..b, f x ^ 2 at hp
    linarith
  · intro hfz
    calc
      (∫ t in a..b, (f t) ^ 2) = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab.le] at ht
        change f t ^ 2 = 0
        rw [hfz t ht]
        ring
      _ = 0 := by simp

theorem interpolant_hasDerivAt (q : ℝ → ℝ) (a b t : ℝ) :
  HasDerivAt (interpolant q a b) (meanVelocity q a b) t := by
  convert (hasDerivAt_const t (q a)).add
      (((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (meanVelocity q a b)) using 1
  · ext s
    rfl
  · ring

theorem interpolant_regular (q : ℝ → ℝ) (a b : ℝ) :
  Differentiable ℝ (interpolant q a b) ∧ Continuous (deriv (interpolant q a b)) := by
  constructor
  · intro t
    exact (interpolant_hasDerivAt q a b t).differentiableAt
  · have he : deriv (interpolant q a b) = fun _ => meanVelocity q a b :=
      funext fun t => (interpolant_hasDerivAt q a b t).deriv
    rw [he]
    exact continuous_const

theorem interpolant_endpoints (q : ℝ → ℝ) (a b : ℝ) (hab : a < b) :
  interpolant q a b a = q a ∧ interpolant q a b b = q b := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  constructor
  · simp [interpolant]
  · unfold interpolant meanVelocity
    field_simp
    ring

theorem interpolant_action (m : ℝ) (q : ℝ → ℝ) (a b : ℝ) (hab : a < b) :
  action m (interpolant q a b) a b = m * (q b - q a) ^ 2 / (2 * (b - a)) := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  rw [action_eq_square_integral]
  have he : (fun t => deriv (interpolant q a b) t ^ 2) =
      fun _ => meanVelocity q a b ^ 2 := by
    funext t
    rw [(interpolant_hasDerivAt q a b t).deriv]
  rw [he, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  unfold meanVelocity
  field_simp
  <;> ring

theorem action_gap (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hab : a < b) :
  action m q a b - m * (q b - q a) ^ 2 / (2 * (b - a)) =
    (m / 2) * ∫ t in a..b, (deriv q t - meanVelocity q a b) ^ 2 := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  rw [action_eq_square_integral, fluctuation_integral q a b (meanVelocity q a b) hq hd]
  unfold meanVelocity
  field_simp
  <;> ring

theorem action_lower_bound (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hm : 0 < m) (hab : a < b) :
  m * (q b - q a) ^ 2 / (2 * (b - a)) ≤ action m q a b := by
  have hg := action_gap m q a b hq hd hab
  have hi : 0 ≤ ∫ t in a..b, (deriv q t - meanVelocity q a b) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun t => sq_nonneg _)
  have hp := mul_nonneg (le_of_lt (div_pos hm (by norm_num : (0 : ℝ) < 2))) hi
  linarith

private theorem path_eq_interpolant_of_velocity (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hab : a < b)
  (hc : ∀ t ∈ Set.Icc a b, deriv q t = meanVelocity q a b) :
  Set.EqOn q (interpolant q a b) (Set.Icc a b) := by
  intro t ht
  have hv := velocity_integral q a t hq hd
  have he : (∫ s in a..t, velocity q s) = (t - a) * meanVelocity q a b := by
    calc
      (∫ s in a..t, velocity q s) = ∫ _ in a..t, meanVelocity q a b := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        exact hc s ⟨hs.1, hs.2.trans ht.2⟩
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  unfold interpolant
  linarith

theorem action_eq_lower_iff_velocity (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hm : 0 < m) (hab : a < b) :
  action m q a b = m * (q b - q a) ^ 2 / (2 * (b - a)) ↔
    ∀ t ∈ Set.Icc a b, deriv q t = meanVelocity q a b := by
  have hg := action_gap m q a b hq hd hab
  have hp : 0 < m / 2 := div_pos hm (by norm_num)
  have hz := square_integral_zero_iff (fun t => deriv q t - meanVelocity q a b)
    a b (hd.sub continuous_const) hab
  constructor
  · intro he
    have hi : (∫ t in a..b, (deriv q t - meanVelocity q a b) ^ 2) = 0 := by
      have hmz : m / 2 ≠ 0 := ne_of_gt hp
      apply (mul_eq_zero.mp (show (m / 2) *
        (∫ t in a..b, (deriv q t - meanVelocity q a b) ^ 2) = 0 by linarith)).resolve_left hmz
    intro t ht
    exact sub_eq_zero.mp (hz.mp hi t ht)
  · intro hc
    have hi := hz.mpr (fun t ht => sub_eq_zero.mpr (hc t ht))
    rw [hi, mul_zero] at hg
    linarith

theorem action_eq_lower_iff_interpolant (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hm : 0 < m) (hab : a < b) :
  action m q a b = m * (q b - q a) ^ 2 / (2 * (b - a)) ↔
    Set.EqOn q (interpolant q a b) (Set.Icc a b) := by
  constructor
  · intro he
    exact path_eq_interpolant_of_velocity q a b hq hd hab
      ((action_eq_lower_iff_velocity m q a b hq hd hm hab).mp he)
  · intro he
    have hdEq : Set.EqOn (deriv q) (deriv (interpolant q a b)) (Set.Ioo a b) :=
      (he.mono Set.Ioo_subset_Icc_self).deriv isOpen_Ioo
    have ha : action m q a b = action m (interpolant q a b) a b := by
      rw [action_eq_square_integral, action_eq_square_integral]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le hab.le
      intro t ht
      change deriv q t ^ 2 = deriv (interpolant q a b) t ^ 2
      rw [hdEq ht]
    exact ha.trans (interpolant_action m q a b hab)

theorem action_minimizer (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hm : 0 < m) (hab : a < b) :
  action m (interpolant q a b) a b ≤ action m q a b ∧
    (action m q a b = action m (interpolant q a b) a b ↔
      Set.EqOn q (interpolant q a b) (Set.Icc a b)) := by
  rw [interpolant_action m q a b hab]
  exact ⟨action_lower_bound m q a b hq hd hm hab,
    action_eq_lower_iff_interpolant m q a b hq hd hm hab⟩

theorem action_strict_of_not_affine (m : ℝ) (q : ℝ → ℝ) (a b : ℝ)
  (hq : Differentiable ℝ q) (hd : Continuous (deriv q)) (hm : 0 < m) (hab : a < b)
  (hne : ¬ Set.EqOn q (interpolant q a b) (Set.Icc a b)) :
  action m (interpolant q a b) a b < action m q a b := by
  have h := action_minimizer m q a b hq hd hm hab
  apply lt_of_le_of_ne h.1
  intro he
  exact hne (h.2.mp he.symm)

theorem old_example_deriv_continuous : Continuous (deriv examplePath) := by
  have he : deriv examplePath = fun _ => (2 : ℝ) :=
    funext fun t => examplePath_velocity t
  rw [he]
  exact continuous_const

theorem changedPath_hasDerivAt (t : ℝ) : HasDerivAt changedPath 3 t := by
  convert (hasDerivAt_const t (2 : ℝ)).add ((hasDerivAt_id t).const_mul 3) using 1
  · ext s
    rfl
  · norm_num

theorem changedPath_regular : Differentiable ℝ changedPath ∧ Continuous (deriv changedPath) := by
  constructor
  · intro t
    exact (changedPath_hasDerivAt t).differentiableAt
  · have he : deriv changedPath = fun _ => (3 : ℝ) :=
      funext fun t => (changedPath_hasDerivAt t).deriv
    rw [he]
    exact continuous_const

theorem deformationPath_hasDerivAt (t : ℝ) : HasDerivAt deformationPath (2 - 2 * t) t := by
  convert (hasDerivAt_id t).add
    ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))) using 1
  · ext s
    rfl
  · dsimp
    ring

theorem deformationPath_regular :
  Differentiable ℝ deformationPath ∧ Continuous (deriv deformationPath) := by
  constructor
  · intro t
    exact (deformationPath_hasDerivAt t).differentiableAt
  · have he : deriv deformationPath = fun t => 2 - 2 * t :=
      funext fun t => (deformationPath_hasDerivAt t).deriv
    rw [he]
    exact continuous_const.sub (continuous_id.const_mul 2)

private theorem deformationPrimitive_hasDerivAt (t : ℝ) :
  HasDerivAt deformationPrimitive ((2 - 2 * t) ^ 2) t := by
  convert (((hasDerivAt_id t).const_mul 4).sub
    (((hasDerivAt_id t).pow 2).const_mul 4)).add
    (((hasDerivAt_id t).pow 3).const_mul (4 / 3 : ℝ)) using 1
  · ext s
    rfl
  · dsimp
    ring

theorem old_example_gap_call :
  action 3 examplePath 0 1 - 6 = (3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (deriv examplePath t - 2) ^ 2 := by
  have h := action_gap 3 examplePath 0 1 examplePath_regular
    old_example_deriv_continuous (by norm_num)
  norm_num [meanVelocity, examplePath] at h ⊢
  exact h

theorem old_example_action : action 3 examplePath 0 1 = 6 := by
  have h := old_example_gap_call
  have he : (fun t => (deriv examplePath t - 2) ^ 2) = fun _ => (0 : ℝ) := by
    funext t
    rw [show deriv examplePath t = 2 from examplePath_velocity t]
    ring
  rw [he] at h
  simp only [intervalIntegral.integral_zero, mul_zero] at h
  linarith

theorem old_example_minimum (q : ℝ → ℝ) (hq : Differentiable ℝ q)
  (hd : Continuous (deriv q)) (ha : q 0 = 1) (hb : q 1 = 3) :
  action 3 examplePath 0 1 ≤ action 3 q 0 1 ∧
    (action 3 q 0 1 = action 3 examplePath 0 1 ↔ Set.EqOn q examplePath (Set.Icc 0 1)) := by
  have h := action_minimizer 3 q 0 1 hq hd (by norm_num) (by norm_num)
  have he : interpolant q 0 1 = examplePath := by
    funext t
    norm_num [interpolant, meanVelocity, ha, hb, examplePath]
  rw [he] at h
  exact h

theorem changed_action : action 2 changedPath 1 3 = 18 := by
  have h := action_gap 2 changedPath 1 3 changedPath_regular.1
    changedPath_regular.2 (by norm_num)
  have he : (fun t => (deriv changedPath t - meanVelocity changedPath 1 3) ^ 2) =
      fun _ => (0 : ℝ) := by
    funext t
    rw [(changedPath_hasDerivAt t).deriv]
    norm_num [meanVelocity, changedPath]
  rw [he] at h
  norm_num [changedPath] at h
  linarith

theorem changed_minimum (q : ℝ → ℝ) (hq : Differentiable ℝ q)
  (hd : Continuous (deriv q)) (ha : q 1 = 5) (hb : q 3 = 11) :
  action 2 changedPath 1 3 ≤ action 2 q 1 3 ∧
    (action 2 q 1 3 = action 2 changedPath 1 3 ↔ Set.EqOn q changedPath (Set.Icc 1 3)) := by
  have h := action_minimizer 2 q 1 3 hq hd (by norm_num) (by norm_num)
  have he : interpolant q 1 3 = changedPath := by
    funext t
    norm_num [interpolant, meanVelocity, ha, hb, changedPath]
    ring
  rw [he] at h
  exact h

theorem deformation_action : action 2 deformationPath 0 1 = (4 / 3 : ℝ) := by
  rw [action_eq_square_integral]
  have he : (fun t => deriv deformationPath t ^ 2) = fun t => (2 - 2 * t) ^ 2 := by
    funext t
    rw [(deformationPath_hasDerivAt t).deriv]
  rw [he]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => deformationPrimitive_hasDerivAt t)
    ((continuous_const.sub (continuous_id.const_mul 2)).pow 2 |>.intervalIntegrable 0 1)
  rw [hi]
  norm_num [deformationPrimitive]

theorem deformation_straight_action : action 2 (interpolant deformationPath 0 1) 0 1 = 1 := by
  have h := interpolant_action 2 deformationPath 0 1 (by norm_num)
  norm_num [deformationPath] at h
  exact h

theorem deformation_strict_call :
  action 2 (interpolant deformationPath 0 1) 0 1 < action 2 deformationPath 0 1 := by
  apply action_strict_of_not_affine 2 deformationPath 0 1
    deformationPath_regular.1 deformationPath_regular.2 (by norm_num) (by norm_num)
  intro he
  have h := he (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  norm_num [deformationPath, interpolant, meanVelocity] at h

end QFTStrings.ClassicalMechanics.FreeParticleAction
