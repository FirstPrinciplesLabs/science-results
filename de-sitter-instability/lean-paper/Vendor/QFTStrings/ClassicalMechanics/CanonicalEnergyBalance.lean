/- Vendored from Xingyang Yu's QFTStrings library.
   Original path: QFTStrings/ClassicalMechanics/CanonicalEnergyBalance.lean -/
import Vendor.QFTStrings.ClassicalMechanics.FirstVariationBoundary
import Mathlib.Analysis.Calculus.MeanValue

/-! Canonical energy in the real one-coordinate mechanical restriction of S12 §2.9.
The time-translation current is minus energy. Off-shell balance and time-dependent
forcing are project deductions; the latter is not a Poincare conservation claim.
All derivatives reuse the existing momentum, velocity, density and EL objects. -/
noncomputable section
open QFTStrings.ClassicalMechanics.NoetherCharge
open QFTStrings.ClassicalMechanics.FirstVariationBoundary
namespace QFTStrings.ClassicalMechanics.CanonicalEnergyBalance

def Lt : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian → ℝ → ℝ → ℝ → ℝ := fun L t x v => deriv (fun s => L s x v) t

def canonicalEnergy : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian → (ℝ → ℝ) → ℝ → ℝ := fun L q t => QFTStrings.ClassicalMechanics.NoetherCharge.momentum L q t * QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t - QFTStrings.ClassicalMechanics.FirstVariationBoundary.density L q t

theorem canonical_current_sign (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (q : ℝ → ℝ) (t : ℝ) : QFTStrings.ClassicalMechanics.FirstVariationBoundary.density L q t - QFTStrings.ClassicalMechanics.NoetherCharge.momentum L q t * QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t = -canonicalEnergy L q t := by
  unfold canonicalEnergy
  ring

private theorem Lt_eq_fderiv (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (t x v : ℝ) : Lt L t x v = fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v)) (1, (0, 0)) := by
  have hf : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v))) (t, (x, v)) :=
    (hL.differentiable (by norm_num) (t, (x, v))).hasFDerivAt
  have hc := (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t v))
  have hd := hf.comp_hasDerivAt t hc
  simpa only [Lt, Function.comp_def, id_eq] using! hd.deriv

private theorem Lq_eq_fderiv (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (t x v : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.Lq L t x v = fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v)) (0, (1, 0)) := by
  have hf : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v))) (t, (x, v)) :=
    (hL.differentiable (by norm_num) (t, (x, v))).hasFDerivAt
  have hc := (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hd := hf.comp_hasDerivAt x hc
  simpa only [Lq, Function.comp_def, id_eq] using! hd.deriv

private theorem Lv_eq_fderiv (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (t x v : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.Lv L t x v = fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v)) (0, (0, 1)) := by
  have hf : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2) (t, (x, v))) (t, (x, v)) :=
    (hL.differentiable (by norm_num) (t, (x, v))).hasFDerivAt
  have hc := (hasDerivAt_const v t).prodMk ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  have hd := hf.comp_hasDerivAt v hc
  simpa only [Lv, Function.comp_def, id_eq] using! hd.deriv

theorem density_time_hasDerivAt (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (q : ℝ → ℝ) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (hq : ContDiff ℝ 2 q) (t : ℝ) : HasDerivAt (QFTStrings.ClassicalMechanics.FirstVariationBoundary.density L q) (Lt L t (q t) (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t) + QFTStrings.ClassicalMechanics.NoetherCharge.Lq L t (q t) (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t) * QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t + QFTStrings.ClassicalMechanics.NoetherCharge.momentum L q t * deriv (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q) t) t := by
  let f : ℝ × (ℝ × ℝ) → ℝ := fun z => L z.1 z.2.1 z.2.2
  let D := fderiv ℝ f (t, (q t, velocity q t))
  have hf : HasFDerivAt f D (t, (q t, velocity q t)) :=
    (hL.differentiable (by norm_num) (t, (q t, velocity q t))).hasFDerivAt
  have hv : ContDiff ℝ 1 (velocity q) := hq.deriv'
  have hc := (hasDerivAt_id t).prodMk
    (((hq.differentiable (by norm_num) t).hasDerivAt).prodMk
      ((hv.differentiable one_ne_zero t).hasDerivAt))
  have hd : HasDerivAt (density L q) (D (1, (velocity q t, deriv (velocity q) t))) t := by
    simpa only [f, density, Function.comp_def, velocity, id_eq] using! hf.comp_hasDerivAt t hc
  have he : D (1, (velocity q t, deriv (velocity q) t)) =
      Lt L t (q t) (velocity q t) + Lq L t (q t) (velocity q t) * velocity q t +
      momentum L q t * deriv (velocity q) t := by
    rw [show ((1 : ℝ), (velocity q t, deriv (velocity q) t)) =
      ((1 : ℝ), (0, 0)) + velocity q t • ((0 : ℝ), (1, 0)) +
        deriv (velocity q) t • ((0 : ℝ), (0, 1)) by simp]
    rw [map_add, map_add, map_smul, map_smul]
    dsimp [D, f]
    rw [← Lt_eq_fderiv L hL, ← Lq_eq_fderiv L hL, ← Lv_eq_fderiv L hL]
    simp only [smul_eq_mul, momentum]
    ring
  rw [he] at hd
  exact hd

theorem energy_balance_hasDerivAt (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (q : ℝ → ℝ) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (hq : ContDiff ℝ 2 q) (t : ℝ) : HasDerivAt (canonicalEnergy L q) (QFTStrings.ClassicalMechanics.FirstVariationBoundary.residual L q t * QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t - Lt L t (q t) (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t)) t := by
  have hp := momentum_contDiff L q hL hq
  have hv : ContDiff ℝ 1 (velocity q) := hq.deriv'
  have hd := (((hp.differentiable one_ne_zero t).hasDerivAt).mul
    ((hv.differentiable one_ne_zero t).hasDerivAt)).sub
    (density_time_hasDerivAt L q hL hq t)
  convert hd using 1
  · rfl
  · unfold QFTStrings.ClassicalMechanics.FirstVariationBoundary.residual
    ring

theorem energy_onShell_hasDerivAt (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (q : ℝ → ℝ) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (hq : ContDiff ℝ 2 q) (hEL : QFTStrings.ClassicalMechanics.NoetherCharge.EulerLagrange L q) (t : ℝ) : HasDerivAt (canonicalEnergy L q) (-Lt L t (q t) (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t)) t := by
  have hd := energy_balance_hasDerivAt L q hL hq t
  have hr : QFTStrings.ClassicalMechanics.FirstVariationBoundary.residual L q t = 0 := by
    unfold QFTStrings.ClassicalMechanics.FirstVariationBoundary.residual
    rw [(hEL t).deriv, sub_self]
  simpa only [hr, zero_mul, zero_sub] using hd

theorem energy_const (L : QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian) (q : ℝ → ℝ) (hL : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL L) (hq : ContDiff ℝ 2 q) (hEL : QFTStrings.ClassicalMechanics.NoetherCharge.EulerLagrange L q) (hLt : ∀ t, Lt L t (q t) (QFTStrings.ClassicalMechanics.NoetherCharge.velocity q t) = 0) (a b : ℝ) : canonicalEnergy L q a = canonicalEnergy L q b := by
  have hd : ∀ t, HasDerivAt (canonicalEnergy L q) 0 t := by
    intro t
    simpa only [hLt t, neg_zero] using energy_onShell_hasDerivAt L q hL hq hEL t
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) a b

def timeForceL : ℝ → ℝ → QFTStrings.ClassicalMechanics.NoetherCharge.Lagrangian := fun m c t x v => QFTStrings.ClassicalMechanics.NoetherCharge.freeL m t x v + c * t * x

def timeForcePath : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun m c q0 v0 t => q0 + v0 * t + (c / (6 * m)) * t ^ 3

private theorem freeL_smooth (m : ℝ) : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) := by
  change ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) => m * z.2.2 ^ 2 / 2)
  simpa only [div_eq_mul_inv] using!
    (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).mul contDiff_const

private theorem examplePath_contDiff : ContDiff ℝ 2 QFTStrings.ClassicalMechanics.NoetherCharge.examplePath := by
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

private theorem examplePath_EL_allMass (m : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.EulerLagrange (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath := by
  have hp : momentum (freeL m) examplePath = fun _ => m * 2 := by
    funext t
    simp only [momentum, examplePath_velocity, freeL_Lv]
  intro t
  rw [hp]
  simpa only [freeL_Lq] using hasDerivAt_const t (m * 2)

theorem timeForce_smooth (m c : ℝ) : QFTStrings.ClassicalMechanics.FirstVariationBoundary.SmoothL (timeForceL m c) := by
  change ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) => m * z.2.2 ^ 2 / 2 + c * z.1 * z.2.1)
  exact (freeL_smooth m).add ((contDiff_const.mul contDiff_fst).mul
    (contDiff_fst.comp contDiff_snd))

theorem timeForcePath_contDiff (m c q0 v0 : ℝ) : ContDiff ℝ 2 (timeForcePath m c q0 v0) := by
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 3))

theorem timeForce_partials (m c t x v : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.Lq (timeForceL m c) t x v = c * t ∧ QFTStrings.ClassicalMechanics.NoetherCharge.Lv (timeForceL m c) t x v = m * v ∧ Lt (timeForceL m c) t x v = c * x := by
  have hx : HasDerivAt (fun y => timeForceL m c t y v) (c * t) x := by
    convert (hasDerivAt_const x (m * v ^ 2 / 2)).add
      ((hasDerivAt_id x).const_mul (c * t)) using 1
    · rfl
    · simp
  have hv : HasDerivAt (timeForceL m c t x) (m * v) v := by
    convert ((((hasDerivAt_id v).pow 2).const_mul m).div_const 2).add
      (hasDerivAt_const v (c * t * x)) using 1
    · rfl
    · dsimp; ring
  have ht : HasDerivAt (fun s => timeForceL m c s x v) (c * x) t := by
    convert (hasDerivAt_const t (m * v ^ 2 / 2)).add
      (((hasDerivAt_id t).const_mul c).mul_const x) using 1
    · rfl
    · ring
  exact ⟨hx.deriv, hv.deriv, ht.deriv⟩

theorem timeForce_velocity (m c q0 v0 : ℝ) (hm : 0 < m) (t : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.velocity (timeForcePath m c q0 v0) t = v0 + c / (2 * m) * t ^ 2 := by
  have hd := ((hasDerivAt_const t q0).add ((hasDerivAt_id t).const_mul v0)).add
    (((hasDerivAt_id t).pow 3).const_mul (c / (6 * m)))
  have h : HasDerivAt (timeForcePath m c q0 v0) (v0 + c / (2 * m) * t ^ 2) t := by
    convert hd using 1
    · rfl
    · dsimp
      field_simp [ne_of_gt hm]
      <;> ring
  exact h.deriv

theorem timeForce_momentum (m c q0 v0 : ℝ) (hm : 0 < m) (t : ℝ) : QFTStrings.ClassicalMechanics.NoetherCharge.momentum (timeForceL m c) (timeForcePath m c q0 v0) t = m * v0 + c * t ^ 2 / 2 := by
  unfold momentum
  rw [(timeForce_partials m c t _ _).2.1, timeForce_velocity m c q0 v0 hm t]
  field_simp [ne_of_gt hm]
  <;> ring

theorem timeForce_EL (m c q0 v0 : ℝ) (hm : 0 < m) : QFTStrings.ClassicalMechanics.NoetherCharge.EulerLagrange (timeForceL m c) (timeForcePath m c q0 v0) := by
  have hp : momentum (timeForceL m c) (timeForcePath m c q0 v0) =
      fun s => m * v0 + c * s ^ 2 / 2 := by
    funext s
    exact timeForce_momentum m c q0 v0 hm s
  intro t
  rw [hp, (timeForce_partials m c t _ _).1]
  convert (hasDerivAt_const t (m * v0)).add
    ((((hasDerivAt_id t).pow 2).const_mul c).div_const 2) using 1
  · rfl
  · dsimp; ring

theorem timeForce_energy (m c q0 v0 : ℝ) (hm : 0 < m) (t : ℝ) : canonicalEnergy (timeForceL m c) (timeForcePath m c q0 v0) t = m * (v0 + c / (2 * m) * t ^ 2) ^ 2 / 2 - c * t * (timeForcePath m c q0 v0) t := by
  unfold canonicalEnergy density momentum
  rw [(timeForce_partials m c t _ _).2.1, timeForce_velocity m c q0 v0 hm t]
  unfold timeForceL freeL
  ring

theorem timeForce_balance (m c q0 v0 : ℝ) (hm : 0 < m) (t : ℝ) : HasDerivAt (canonicalEnergy (timeForceL m c) (timeForcePath m c q0 v0)) (-c * (timeForcePath m c q0 v0) t) t := by
  have hd := energy_onShell_hasDerivAt (timeForceL m c) (timeForcePath m c q0 v0)
    (timeForce_smooth m c) (timeForcePath_contDiff m c q0 v0) (timeForce_EL m c q0 v0 hm) t
  rw [(timeForce_partials m c t _ _).2.2] at hd
  simpa only [neg_mul] using hd

theorem forced_numeric_call : (timeForcePath 2 12 1 0) 1 = 2 ∧ QFTStrings.ClassicalMechanics.NoetherCharge.momentum (timeForceL 2 12) (timeForcePath 2 12 1 0) 1 = 6 ∧ canonicalEnergy (timeForceL 2 12) (timeForcePath 2 12 1 0) 1 = -15 ∧ HasDerivAt (canonicalEnergy (timeForceL 2 12) (timeForcePath 2 12 1 0)) (-24) 1 ∧ canonicalEnergy (timeForceL 2 12) (timeForcePath 2 12 1 0) 0 = 0 := by
  have hm : (0 : ℝ) < 2 := by norm_num
  refine ⟨by norm_num [timeForcePath], ?_, ?_, ?_, ?_⟩
  · rw [timeForce_momentum 2 12 1 0 hm]; norm_num
  · rw [timeForce_energy 2 12 1 0 hm]; norm_num [timeForcePath]
  · have h := timeForce_balance 2 12 1 0 hm 1
    norm_num [timeForcePath] at h
    exact h
  · rw [timeForce_energy 2 12 1 0 hm]; norm_num [timeForcePath]

theorem forced_nonconstant : canonicalEnergy (timeForceL 2 12) (timeForcePath 2 12 1 0) 1 ≠ canonicalEnergy (timeForceL 2 12) (timeForcePath 2 12 1 0) 0 := by
  rw [forced_numeric_call.2.2.1, forced_numeric_call.2.2.2.2]
  norm_num

theorem changed_mass_call : (timeForcePath 3 6 (-1) 2) 1 = (4 / 3 : ℝ) ∧ QFTStrings.ClassicalMechanics.NoetherCharge.momentum (timeForceL 3 6) (timeForcePath 3 6 (-1) 2) 1 = 9 ∧ canonicalEnergy (timeForceL 3 6) (timeForcePath 3 6 (-1) 2) 1 = (11 / 2 : ℝ) ∧ HasDerivAt (canonicalEnergy (timeForceL 3 6) (timeForcePath 3 6 (-1) 2)) (-8) 1 := by
  have hm : (0 : ℝ) < 3 := by norm_num
  refine ⟨by norm_num [timeForcePath], ?_, ?_, ?_⟩
  · rw [timeForce_momentum 3 6 (-1) 2 hm]; norm_num
  · rw [timeForce_energy 3 6 (-1) 2 hm]; norm_num [timeForcePath]
  · have h := timeForce_balance 3 6 (-1) 2 hm 1
    norm_num [timeForcePath] at h
    exact h

theorem freeL_Lt (m t x v : ℝ) : Lt (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) t x v = 0 := by
  exact deriv_const t (m * v ^ 2 / 2)

theorem free_example_energy (m t : ℝ) : canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath t = 2 * m := by
  unfold canonicalEnergy density momentum
  rw [examplePath_velocity, freeL_Lv]
  unfold freeL
  ring

theorem free_example_const (m a b : ℝ) : canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath a = canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL m) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath b := by
  exact energy_const (freeL m) examplePath (freeL_smooth m) examplePath_contDiff
    (examplePath_EL_allMass m) (fun t => freeL_Lt m t _ _) a b

theorem old_nonnull_call (a b : ℝ) : canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL 3) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath a = 6 ∧ QFTStrings.ClassicalMechanics.NoetherCharge.momentum (QFTStrings.ClassicalMechanics.NoetherCharge.freeL 3) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath a = 6 ∧ QFTStrings.ClassicalMechanics.NoetherCharge.charge (QFTStrings.ClassicalMechanics.NoetherCharge.freeL 3) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath QFTStrings.ClassicalMechanics.NoetherCharge.boost (QFTStrings.ClassicalMechanics.NoetherCharge.boostBoundary 3) a = -3 ∧ canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL 3) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath a = canonicalEnergy (QFTStrings.ClassicalMechanics.NoetherCharge.freeL 3) QFTStrings.ClassicalMechanics.NoetherCharge.examplePath b := by
  refine ⟨?_, examplePath_momentum a, example_boost_charge a, free_example_const 3 a b⟩
  norm_num [free_example_energy]

end QFTStrings.ClassicalMechanics.CanonicalEnergyBalance
