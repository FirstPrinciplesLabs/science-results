/- Vendored from Xingyang Yu's QFTStrings library.
   Original path: QFTStrings/ClassicalMechanics/FirstVariationBoundary.lean -/
import Vendor.QFTStrings.ClassicalMechanics.FreeParticleAction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! General real one-coordinate, time-dependent first-order action. Global C2 data
on arbitrary finite oriented intervals; arbitrary endpoint variation. The density,
velocity, momentum and partial derivatives reuse the existing Noether objects.
This is the stated real 1D restriction of S12 chapter 2 §2.4 (2.53)/(2.55). -/
noncomputable section
open MeasureTheory
open QFTStrings.ClassicalMechanics.NoetherCharge
namespace QFTStrings.ClassicalMechanics.FirstVariationBoundary

private def jetL (L : Lagrangian) (z : ℝ × (ℝ × ℝ)) : ℝ := L z.1 z.2.1 z.2.2
def SmoothL (L : Lagrangian) : Prop :=
  ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) => L z.1 z.2.1 z.2.2)
def perturb (q η : ℝ → ℝ) (ε t : ℝ) : ℝ := q t + ε * η t
def density (L : Lagrangian) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  L t (q t) (velocity q t)
def action (L : Lagrangian) (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, density L q t
def densityDerivative (L : Lagrangian) (q η : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  Lq L t (perturb q η ε t) (velocity (perturb q η ε) t) * η t +
  Lv L t (perturb q η ε t) (velocity (perturb q η ε) t) * velocity η t
def residual (L : Lagrangian) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (momentum L q) t - Lq L t (q t) (velocity q t)
def boundary (L : Lagrangian) (q η : ℝ → ℝ) (a b : ℝ) : ℝ :=
  momentum L q b * η b - momentum L q a * η a
def bulk (L : Lagrangian) (q η : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, residual L q t * η t
def quarticL : Lagrangian := fun _ x v => v ^ 2 / 2 - x ^ 4 / 4
def timeDependentL : Lagrangian := fun t x v => (1 + t ^ 2) * v ^ 2 / 2 - x ^ 4 / 4

private theorem Lq_eq_fderiv (L : Lagrangian) (hL : SmoothL L) (t x v : ℝ) :
  Lq L t x v = fderiv ℝ (jetL L) (t, (x, v)) (0, (1, 0)) := by
  have hf : HasFDerivAt (jetL L) (fderiv ℝ (jetL L) (t, (x, v))) (t, (x, v)) :=
    (hL.differentiable (by norm_num) (t, (x, v))).hasFDerivAt
  have hc := (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hd := hf.comp_hasDerivAt x hc
  simpa only [Lq, jetL, Function.comp_def, id_eq] using! hd.deriv

private theorem Lv_eq_fderiv (L : Lagrangian) (hL : SmoothL L) (t x v : ℝ) :
  Lv L t x v = fderiv ℝ (jetL L) (t, (x, v)) (0, (0, 1)) := by
  have hf : HasFDerivAt (jetL L) (fderiv ℝ (jetL L) (t, (x, v))) (t, (x, v)) :=
    (hL.differentiable (by norm_num) (t, (x, v))).hasFDerivAt
  have hc := (hasDerivAt_const v t).prodMk ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  have hd := hf.comp_hasDerivAt v hc
  simpa only [Lv, jetL, Function.comp_def, id_eq] using! hd.deriv

private theorem Lq_contDiff (L : Lagrangian) (hL : SmoothL L) :
  ContDiff ℝ 1 (fun z : ℝ × (ℝ × ℝ) => Lq L z.1 z.2.1 z.2.2) := by
  have hf : ContDiff ℝ 1 (fderiv ℝ (jetL L)) := hL.fderiv_right (by norm_num)
  have hc := hf.clm_apply (contDiff_const (c := ((0, (1, 0)) : ℝ × (ℝ × ℝ))))
  have he : (fun z : ℝ × (ℝ × ℝ) => Lq L z.1 z.2.1 z.2.2) =
      (fun z => fderiv ℝ (jetL L) z (0, (1, 0))) := by
    funext z
    exact Lq_eq_fderiv L hL z.1 z.2.1 z.2.2
  rw [he]
  exact hc

private theorem Lv_contDiff (L : Lagrangian) (hL : SmoothL L) :
  ContDiff ℝ 1 (fun z : ℝ × (ℝ × ℝ) => Lv L z.1 z.2.1 z.2.2) := by
  have hf : ContDiff ℝ 1 (fderiv ℝ (jetL L)) := hL.fderiv_right (by norm_num)
  have hc := hf.clm_apply (contDiff_const (c := ((0, (0, 1)) : ℝ × (ℝ × ℝ))))
  have he : (fun z : ℝ × (ℝ × ℝ) => Lv L z.1 z.2.1 z.2.2) =
      (fun z => fderiv ℝ (jetL L) z (0, (0, 1))) := by
    funext z
    exact Lv_eq_fderiv L hL z.1 z.2.1 z.2.2
  rw [he]
  exact hc

theorem perturb_contDiff (q η : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
  (hη : ContDiff ℝ 2 η) (ε : ℝ) : ContDiff ℝ 2 (perturb q η ε) := by
  exact hq.add (contDiff_const.mul hη)

theorem perturb_velocity (q η : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
  (hη : ContDiff ℝ 2 η) (ε t : ℝ) :
  velocity (perturb q η ε) t = velocity q t + ε * velocity η t := by
  have hd := (hq.differentiable (by norm_num) t).hasDerivAt.add
    ((hη.differentiable (by norm_num) t).hasDerivAt.const_mul ε)
  exact hd.deriv

theorem momentum_contDiff (L : Lagrangian) (q : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) : ContDiff ℝ 1 (momentum L q) := by
  have hv : ContDiff ℝ 1 (velocity q) := hq.deriv'
  exact (Lv_contDiff L hL).comp
    (contDiff_id.prodMk ((hq.of_le (by norm_num)).prodMk hv))

private theorem parameterDensity_contDiff (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) :
  ContDiff ℝ 1 (fun z : ℝ × ℝ => density L (perturb q η z.1) z.2) := by
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hvq : ContDiff ℝ 1 (velocity q) := hq.deriv'
  have hvη : ContDiff ℝ 1 (velocity η) := hη.deriv'
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ =>
      (z.2, (q z.2 + z.1 * η z.2, velocity q z.2 + z.1 * velocity η z.2))) :=
    contDiff_snd.prodMk (((hq1.comp contDiff_snd).add
      (contDiff_fst.mul (hη1.comp contDiff_snd))).prodMk
      ((hvq.comp contDiff_snd).add (contDiff_fst.mul (hvη.comp contDiff_snd))))
  have he : (fun z : ℝ × ℝ => density L (perturb q η z.1) z.2) =
    (fun z => jetL L (z.2, (q z.2 + z.1 * η z.2,
      velocity q z.2 + z.1 * velocity η z.2))) := by
    funext z
    simp only [density, jetL, perturb_velocity q η hq hη, perturb]
  rw [he]
  exact (hL.of_le (by norm_num)).comp hc

private theorem densityDerivative_contDiff (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) :
  ContDiff ℝ 1 (fun z : ℝ × ℝ => densityDerivative L q η z.1 z.2) := by
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hvq : ContDiff ℝ 1 (velocity q) := hq.deriv'
  have hvη : ContDiff ℝ 1 (velocity η) := hη.deriv'
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ =>
      (z.2, (q z.2 + z.1 * η z.2, velocity q z.2 + z.1 * velocity η z.2))) :=
    contDiff_snd.prodMk (((hq1.comp contDiff_snd).add
      (contDiff_fst.mul (hη1.comp contDiff_snd))).prodMk
      ((hvq.comp contDiff_snd).add (contDiff_fst.mul (hvη.comp contDiff_snd))))
  have hh := (((Lq_contDiff L hL).comp hc).mul (hη1.comp contDiff_snd)).add
    (((Lv_contDiff L hL).comp hc).mul (hvη.comp contDiff_snd))
  simpa only [densityDerivative, perturb_velocity q η hq hη, perturb,
    Function.comp_def] using hh

theorem density_parameter_hasDerivAt (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) (ε t : ℝ) :
  HasDerivAt (fun e => density L (perturb q η e) t)
    (densityDerivative L q η ε t) ε := by
  let z : ℝ × (ℝ × ℝ) := (t, (perturb q η ε t, velocity (perturb q η ε) t))
  let D := fderiv ℝ (jetL L) z
  have hf : HasFDerivAt (jetL L) D z :=
    (hL.differentiable (by norm_num) z).hasFDerivAt
  have hc := (hasDerivAt_const ε t).prodMk
    (((hasDerivAt_const ε (q t)).add ((hasDerivAt_id ε).mul_const (η t))).prodMk
     ((hasDerivAt_const ε (velocity q t)).add
       ((hasDerivAt_id ε).mul_const (velocity η t))))
  have hc' : HasDerivAt (fun e => (t, (perturb q η e t,
      velocity (perturb q η e) t))) (0, (η t, velocity η t)) ε := by
    simpa [perturb, perturb_velocity q η hq hη] using hc
  have hd : HasDerivAt (fun e => density L (perturb q η e) t)
      (D (0, (η t, velocity η t))) ε := by
    simpa [jetL, density, Function.comp_def, z] using hf.comp_hasDerivAt ε hc'
  have he : D (0, (η t, velocity η t)) = densityDerivative L q η ε t := by
    rw [show ((0 : ℝ), (η t, velocity η t)) =
      η t • ((0 : ℝ), (1, 0)) + velocity η t • ((0 : ℝ), (0, 1)) by simp]
    rw [map_add, map_smul, map_smul]
    dsimp [D, z, densityDerivative]
    rw [← Lq_eq_fderiv L hL, ← Lv_eq_fderiv L hL]
    simp [smul_eq_mul, mul_comm]
  rw [he] at hd
  exact hd

private theorem uniform_parameter_bound (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) (a b : ℝ) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc a b,
    ‖densityDerivative L q η ε t‖ ≤ C := by
  have hc := (densityDerivative_contDiff L q η hL hq hη).continuous.norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro ε hε t ht
  exact (hC ⟨(ε, t), ⟨hε, ht⟩, rfl⟩).trans (le_max_right _ _)

theorem action_integrable (L : Lagrangian) (q : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (a b : ℝ) :
  IntervalIntegrable (density L q) volume a b := by
  have hv : ContDiff ℝ 1 (velocity q) := hq.deriv'
  have hc := (hL.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp
    (contDiff_id.prodMk ((hq.of_le (by norm_num)).prodMk hv))
  exact hc.continuous.intervalIntegrable a b

theorem action_hasDerivAt_integral (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η)
  (a b : ℝ) (hab : a < b) :
  HasDerivAt (fun ε => action L (perturb q η ε) a b)
    (∫ t in a..b, densityDerivative L q η 0 t) 0 := by
  obtain ⟨C, hC0, hC⟩ := uniform_parameter_bound L q η hL hq hη a b
  let μ := volume.restrict (Set.Ioc a b)
  have hFc : ∀ ε, Continuous (fun t => density L (perturb q η ε) t) := by
    intro ε
    exact (parameterDensity_contDiff L q η hL hq hη).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hGc : Continuous (fun t => densityDerivative L q η 0 t) :=
    (densityDerivative_contDiff L q η hL hq hη).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hbound : ∀ᵐ t ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖densityDerivative L q η ε t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro ε hε
    have he : |ε| < 1 := by simpa [Real.dist_eq] using hε
    exact hC ε ⟨le_of_lt (neg_lt_of_abs_lt he), le_of_lt (lt_of_abs_lt he)⟩
      t ⟨ht.1.le, ht.2⟩
  have hi : Integrable (fun t => density L (perturb q η 0) t) μ :=
    (action_integrable L (perturb q η 0) hL (perturb_contDiff q η hq hη 0) a b).1
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun ε t => density L (perturb q η ε) t)
    (F' := fun ε t => densityDerivative L q η ε t) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun ε => (hFc ε).aestronglyMeasurable)) hi
    hGc.aestronglyMeasurable hbound (integrable_const C)
    (Filter.Eventually.of_forall (fun t ε _ => density_parameter_hasDerivAt L q η hL hq hη ε t))
  simpa only [action, intervalIntegral.integral_of_le hab.le, μ] using hh.2

theorem density_integral_eq_boundary_sub_bulk (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) (a b : ℝ) :
  (∫ t in a..b, densityDerivative L q η 0 t) = boundary L q η a b - bulk L q η a b := by
  have hp := momentum_contDiff L q hL hq
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hcq : Continuous (fun t => Lq L t (q t) (velocity q t)) :=
    ((Lq_contDiff L hL).comp (contDiff_id.prodMk
      ((hq.of_le (by norm_num)).prodMk (show ContDiff ℝ 1 (velocity q) from hq.deriv')))).continuous
  have hiq : IntervalIntegrable (fun t => Lq L t (q t) (velocity q t) * η t) volume a b := (hcq.mul hη.continuous).intervalIntegrable a b
  have hip : IntervalIntegrable (fun t => deriv (momentum L q) t * η t) volume a b := (hp.continuous_deriv_one.mul hη.continuous).intervalIntegrable a b
  have hiv : IntervalIntegrable (fun t => momentum L q t * deriv η t) volume a b := (hp.continuous.mul (hη.continuous_deriv (by norm_num))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => (hp.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ => (hη.differentiable (by norm_num) t).hasDerivAt)
    (hp.continuous_deriv_one.intervalIntegrable a b)
    ((hη.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have he : (fun t => densityDerivative L q η 0 t) =
      (fun t => Lq L t (q t) (velocity q t) * η t + momentum L q t * deriv η t) := by
    funext t
    simp only [densityDerivative, perturb_velocity q η hq hη]
    simp [perturb, momentum, velocity]
  have hb : bulk L q η a b = (∫ t in a..b, deriv (momentum L q) t * η t) -
      ∫ t in a..b, Lq L t (q t) (velocity q t) * η t := by
    unfold bulk residual
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub hip hiq
  rw [he, intervalIntegral.integral_add hiq hiv, hibp, hb]
  unfold boundary
  ring

theorem integrated_firstVariation (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η)
  (a b : ℝ) (hab : a < b) :
  HasDerivAt (fun ε => action L (perturb q η ε) a b)
    (boundary L q η a b - bulk L q η a b) 0 := by
  rw [← density_integral_eq_boundary_sub_bulk L q η hL hq hη a b]
  exact action_hasDerivAt_integral L q η hL hq hη a b hab

theorem action_deriv_firstVariation (L : Lagrangian) (q η : ℝ → ℝ)
  (hL : SmoothL L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η)
  (a b : ℝ) (hab : a < b) :
  deriv (fun ε => action L (perturb q η ε) a b) 0 = boundary L q η a b - bulk L q η a b := by
  exact (integrated_firstVariation L q η hL hq hη a b hab).deriv

theorem action_free_bridge (m : ℝ) (q : ℝ → ℝ) (a b : ℝ) :
  action (freeL m) q a b = QFTStrings.ClassicalMechanics.FreeParticleAction.action m q a b := by
  rfl

private theorem freeL_smooth (m : ℝ) : SmoothL (freeL m) := by
  change ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) => m * z.2.2 ^ 2 / 2)
  simpa only [div_eq_mul_inv] using!
    (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).mul contDiff_const

private theorem examplePath_contDiff : ContDiff ℝ 2 examplePath := by
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

theorem free_arbitrary_interval (m a b : ℝ) (hab : a < b) :
  HasDerivAt (fun ε => action (freeL m) (perturb examplePath id ε) a b)
    (2 * m * (b - a)) 0 ∧ boundary (freeL m) examplePath id a b = 2 * m * (b - a) ∧
    bulk (freeL m) examplePath id a b = 0 := by
  have hp : momentum (freeL m) examplePath = fun _ => 2 * m := by
    funext t
    simp [momentum, mul_comm]
  have hb : boundary (freeL m) examplePath id a b = 2 * m * (b - a) := by
    simp only [boundary, hp, id_eq]
    ring
  have hk : bulk (freeL m) examplePath id a b = 0 := by
    simp [bulk, residual, hp]
  have hd := integrated_firstVariation (freeL m) examplePath id (freeL_smooth m)
    examplePath_contDiff contDiff_id a b hab
  rw [hb, hk, sub_zero] at hd
  exact ⟨hd, hb, hk⟩

theorem free_arbitrary_nonzero (m a b : ℝ) (hm : m ≠ 0) (hab : a < b) :
  deriv (fun ε => action (freeL m) (perturb examplePath id ε) a b) 0 ≠ 0 := by
  rw [(free_arbitrary_interval m a b hab).1.deriv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hm) (ne_of_gt (sub_pos.mpr hab))

theorem old_nonzero_call :
  HasDerivAt (fun ε => action (freeL 3) (perturb examplePath id ε) 0 1) 6 0 ∧
    momentum (freeL 3) examplePath 1 = 6 ∧ boundary (freeL 3) examplePath id 0 1 = 6 ∧
    bulk (freeL 3) examplePath id 0 1 = 0 := by
  have h := free_arbitrary_interval 3 0 1 (by norm_num)
  norm_num at h
  exact ⟨h.1, examplePath_momentum 1, h.2⟩

theorem changed_mass_interval_call :
  HasDerivAt (fun ε => action (freeL 2) (perturb examplePath id ε) 1 3) 8 0 ∧
    boundary (freeL 2) examplePath id 1 3 = 8 ∧ bulk (freeL 2) examplePath id 1 3 = 0 := by
  have h := free_arbitrary_interval 2 1 3 (by norm_num)
  norm_num at h
  exact h

theorem quartic_smooth : SmoothL quarticL := by
  change ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) => z.2.2 ^ 2 / 2 - z.2.1 ^ 4 / 4)
  simpa only [div_eq_mul_inv] using!
    (((contDiff_snd.comp contDiff_snd).pow 2).mul contDiff_const).sub
    (((contDiff_fst.comp contDiff_snd).pow 4).mul contDiff_const)

theorem quartic_slices (t x v : ℝ) : Lq quarticL t x v = -x ^ 3 ∧ Lv quarticL t x v = v := by
  constructor
  · have hd : HasDerivAt (fun y => quarticL t y v) (-x ^ 3) x := by
      convert (hasDerivAt_const x (v ^ 2 / 2)).sub
        (((hasDerivAt_id x).pow 4).div_const 4) using 1
      · rfl
      · dsimp; ring
    exact hd.deriv
  · have hd : HasDerivAt (quarticL t x) v v := by
      convert (((hasDerivAt_id v).pow 2).div_const 2).sub
        (hasDerivAt_const v (x ^ 4 / 4)) using 1
      · rfl
      · dsimp; ring
    exact hd.deriv

theorem quartic_momentum_residual (t : ℝ) : momentum quarticL id t = 1 ∧ residual quarticL id t = t ^ 3 := by
  have hp : momentum quarticL id = fun _ => (1 : ℝ) := by
    funext s
    simp only [momentum, velocity, deriv_id, id_eq]
    exact (quartic_slices s s 1).2
  constructor
  · exact congrFun hp t
  · simp [residual, hp, velocity, (quartic_slices t t 1).1]

theorem quartic_call :
  HasDerivAt (fun ε => action quarticL (perturb id id ε) 0 1) (4 / 5 : ℝ) 0 ∧
    boundary quarticL id id 0 1 = 1 ∧ bulk quarticL id id 0 1 = (1 / 5 : ℝ) := by
  have hp : momentum quarticL id = fun _ => (1 : ℝ) :=
    funext (fun t => (quartic_momentum_residual t).1)
  have hb : boundary quarticL id id 0 1 = 1 := by norm_num [boundary, hp]
  have hk : bulk quarticL id id 0 1 = (1 / 5 : ℝ) := by
    have he : (fun t => residual quarticL id t * id t) = (fun t => t ^ 4) := by
      funext t
      rw [(quartic_momentum_residual t).2]
      dsimp; ring
    have hd : ∀ t : ℝ, HasDerivAt (fun s => s ^ 5 / 5) (t ^ 4) t := by
      intro t
      convert ((hasDerivAt_id t).pow 5).div_const 5 using 1
      · rfl
      · dsimp; ring
    unfold bulk
    rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) ((continuous_id.pow 4).intervalIntegrable 0 1)]
    norm_num
  have hd := integrated_firstVariation quarticL id id quartic_smooth contDiff_id contDiff_id
    0 1 (by norm_num)
  rw [hb, hk] at hd
  norm_num at hd
  exact ⟨hd, hb, hk⟩

theorem timeDependent_smooth : SmoothL timeDependentL := by
  change ContDiff ℝ 2 (fun z : ℝ × (ℝ × ℝ) =>
    (1 + z.1 ^ 2) * z.2.2 ^ 2 / 2 - z.2.1 ^ 4 / 4)
  simpa only [div_eq_mul_inv] using!
    (((contDiff_const.add (contDiff_fst.pow 2)).mul
      ((contDiff_snd.comp contDiff_snd).pow 2)).mul contDiff_const).sub
    (((contDiff_fst.comp contDiff_snd).pow 4).mul contDiff_const)

theorem timeDependent_slices (t x v : ℝ) :
  Lq timeDependentL t x v = -x ^ 3 ∧ Lv timeDependentL t x v = (1 + t ^ 2) * v := by
  constructor
  · have hd : HasDerivAt (fun y => timeDependentL t y v) (-x ^ 3) x := by
      convert (hasDerivAt_const x ((1 + t ^ 2) * v ^ 2 / 2)).sub
        (((hasDerivAt_id x).pow 4).div_const 4) using 1
      · rfl
      · dsimp; ring
    exact hd.deriv
  · have hd : HasDerivAt (timeDependentL t x) ((1 + t ^ 2) * v) v := by
      convert ((((hasDerivAt_id v).pow 2).const_mul (1 + t ^ 2)).div_const 2).sub
        (hasDerivAt_const v (x ^ 4 / 4)) using 1
      · rfl
      · dsimp; ring
    exact hd.deriv

theorem timeDependent_call :
  HasDerivAt (fun ε => action timeDependentL (perturb id id ε) 1 2) (-43 / 15 : ℝ) 0 ∧
    boundary timeDependentL id id 1 2 = 8 ∧ bulk timeDependentL id id 1 2 = (163 / 15 : ℝ) := by
  have hp : momentum timeDependentL id = fun t => 1 + t ^ 2 := by
    funext t
    simpa [momentum, velocity] using (timeDependent_slices t t 1).2
  have hpd : ∀ t : ℝ, deriv (momentum timeDependentL id) t = 2 * t := by
    intro t
    rw [hp]
    have hd : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2) using 1
      · rfl
      · dsimp; ring
    exact hd.deriv
  have hr : ∀ t : ℝ, residual timeDependentL id t = 2 * t + t ^ 3 := by
    intro t
    simp [residual, hpd, velocity, (timeDependent_slices t t 1).1]
  have hb : boundary timeDependentL id id 1 2 = 8 := by norm_num [boundary, hp]
  have hk : bulk timeDependentL id id 1 2 = (163 / 15 : ℝ) := by
    have he : (fun t => residual timeDependentL id t * id t) =
        (fun t => 2 * t ^ 2 + t ^ 4) := by
      funext t
      rw [hr]
      dsimp; ring
    have hd : ∀ t : ℝ, HasDerivAt (fun s => (2 / 3 : ℝ) * s ^ 3 + s ^ 5 / 5)
        (2 * t ^ 2 + t ^ 4) t := by
      intro t
      convert (((hasDerivAt_id t).pow 3).const_mul (2 / 3 : ℝ)).add
        (((hasDerivAt_id t).pow 5).div_const 5) using 1
      · rfl
      · dsimp; ring
    unfold bulk
    rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((continuous_id.pow 2).const_mul 2).add (continuous_id.pow 4) |>.intervalIntegrable 1 2)]
    norm_num
  have hd := integrated_firstVariation timeDependentL id id timeDependent_smooth
    contDiff_id contDiff_id 1 2 (by norm_num)
  rw [hb, hk] at hd
  norm_num at hd
  refine ⟨?_, hb, hk⟩
  convert hd using 1 <;> ring

end QFTStrings.ClassicalMechanics.FirstVariationBoundary
