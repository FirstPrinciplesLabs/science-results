import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped Real

namespace Cond.D17

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Direction := sphere (0 : Space) 1
noncomputable abbrev area : Measure Direction := (volume : Measure Space).toSphere
noncomputable abbrev radial : Measure (Ioi (0:ℝ)) := Measure.volumeIoiPow 2

/-- Newton integral after pulling the pair separation back to the reference body.
The function g is its assumed radial pair-separation density. -/
noncomputable def newton (A : Space →ₗ[ℝ] Space) (g : ℝ → ℝ) : ℝ :=
  ∫ z, g ‖z‖ / ‖A z‖

set_option maxHeartbeats 800000 in
private theorem polar_newton (A : Space →ₗ[ℝ] Space) (g : ℝ → ℝ) :
    newton A g = (∫ n : Direction, ‖A n.val‖⁻¹ ∂area) *
      ∫ r : Ioi (0:ℝ), g r / r ∂radial := by
  let μ := (volume : Measure Space)
  let e := homeomorphUnitSphereProd Space
  let kernel (s : Direction × Ioi (0:ℝ)) := ‖A s.1.val‖⁻¹ * (g s.2 / s.2)
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) kernel
  calc
    newton A g = ∫ z : ({0}ᶜ : Set Space), g ‖z.val‖ / ‖A z.val‖ ∂μ.comap (↑) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun z => g ‖z‖ / ‖A z‖), restrict_compl_singleton]; rfl
    _ = ∫ z : ({0}ᶜ : Set Space), kernel (e z) ∂μ.comap (↑) := by
      apply integral_congr_ae
      filter_upwards with z
      have hn : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
      simp only [kernel, e, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, map_smul, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg (norm_nonneg _), mul_inv_rev, inv_inv]
      field_simp [hn]
    _ = ∫ s, kernel s ∂area.prod radial := by simpa [e, μ] using h
    _ = _ := integral_prod_mul (μ := area) (ν := radial)
      (fun n : Direction => ‖A n.val‖⁻¹) (fun r : Ioi (0:ℝ) => g r / r)

private theorem area_sphere : area.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  simp [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Undivided polar identity, also valid for the zero density. -/
theorem affine_undivided (A : Space →ₗ[ℝ] Space) (g : ℝ → ℝ) :
    newton A g = newton LinearMap.id g *
      ((∫ n : Direction, ‖A n.val‖⁻¹ ∂area) / (4*Real.pi)) := by
  have unit (n : Direction) : ‖n.val‖ = 1 := by simp
  rw [polar_newton A, polar_newton LinearMap.id]
  simp only [LinearMap.id_apply, unit, inv_one, integral_const, smul_eq_mul, mul_one, area_sphere]
  field_simp

/-- Finite zero reference energy cannot justify division, even at the identity. -/
theorem zero_reference_counterexample :
    newton LinearMap.id (fun _ => 0) / newton LinearMap.id (fun _ => 0) ≠
      (∫ n : Direction, ‖n.val‖⁻¹ ∂area) / (4*Real.pi) := by
  have unit (n : Direction) : ‖n.val‖ = 1 := by simp
  simp only [newton, zero_div, integral_zero, unit, inv_one, integral_const, smul_eq_mul,
    mul_one, area_sphere]
  rw [div_self (by positivity : (4:ℝ)*Real.pi ≠ 0)]
  norm_num

/-- Supplied pair density of a ball of radius R and constant density ρ.
The overlap volume of two balls a distance r apart is π(4R+r)(2R−r)²/12
on the interval 0 ≤ r ≤ 2R. The formula is only evaluated at norms. -/
noncomputable def homogeneousPairs (ρ R r : ℝ) : ℝ :=
  if r ≤ 2*R then ρ^2 * Real.pi * (4*R+r) * (2*R-r)^2 / 12 else 0

theorem homogeneous_shape (A : Space →ₗ[ℝ] Space) (ρ R : ℝ) :
    newton A (homogeneousPairs ρ R) = newton LinearMap.id (homogeneousPairs ρ R) *
      ((∫ n : Direction, ‖A n.val‖⁻¹ ∂area) / (4*Real.pi)) :=
  affine_undivided A _

/-- Invertibility of A transfers actual integrability of the singular Newton
kernel. At the origin both totalized integrands are zero; elsewhere the
pointwise majorant has factor ‖A⁻¹‖. -/
theorem deformed_integrable (A : Space ≃L[ℝ] Space) (g : ℝ → ℝ)
    (finite : Integrable (fun z : Space => g ‖z‖ / ‖z‖)) :
    Integrable (fun z : Space => g ‖z‖ / ‖A z‖) := by
  let ratio (z : Space) := ‖z‖ / ‖A z‖
  have rep (z : Space) : g ‖z‖ / ‖A z‖ = (g ‖z‖ / ‖z‖) * ratio z := by
    by_cases h : z = 0
    · simp [h, ratio]
    · unfold ratio
      field_simp [norm_ne_zero_iff.mpr h]
  have bound (z : Space) : ratio z ≤ ‖A.symm.toContinuousLinearMap‖ := by
    by_cases h : z = 0
    · simp [h, ratio]
    · have hn : 0 < ‖A z‖ := norm_pos_iff.mpr (by simpa using h)
      apply (div_le_iff₀ hn).mpr
      simpa using A.symm.toContinuousLinearMap.le_opNorm (A z)
  simp_rw [rep]
  refine (finite.norm.const_mul ‖A.symm.toContinuousLinearMap‖).mono' ?_ ?_
  · exact finite.aestronglyMeasurable.mul ((continuous_norm.measurable.div
      (continuous_norm.comp A.continuous).measurable).aestronglyMeasurable)
  · filter_upwards with z
    have hr : 0 ≤ ratio z := div_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [norm_mul, Real.norm_eq_abs (ratio z), abs_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)

/-- A finite nonzero reference energy and radial pair density give a shape-only
ratio. The assumption of local barotropic advection is written in material
coordinates, with A preserving volume. -/
theorem affine_factor (A : Space ≃L[ℝ] Space) (g : ℝ → ℝ)
    (finite : Integrable (fun z : Space => g ‖z‖ / ‖z‖))
    (nonzeroReference : newton LinearMap.id g ≠ 0)
    (advectsVolume : MeasurePreserving A volume volume)
    (ρ₀ ρ₁ : Space → ℝ) (advectsDensity : ∀ x, ρ₁ (A x) = ρ₀ x)
    (internal : ℝ → ℝ) :
    newton A.toLinearEquiv.toLinearMap g / newton LinearMap.id g =
      (∫ n : Direction, ‖A n.val‖⁻¹ ∂area) / (4*Real.pi) ∧
    Integrable (fun z : Space => g ‖z‖ / ‖A z‖) ∧
    (∫ x, internal (ρ₁ x)) = ∫ x, internal (ρ₀ x) := by
  constructor
  · rw [affine_undivided]
    field_simp
    rfl
  · refine ⟨deformed_integrable A g finite, ?_⟩
    calc
      _ = ∫ x, internal (ρ₁ (A x)) :=
        (advectsVolume.integral_comp A.toHomeomorph.measurableEmbedding
          (fun x => internal (ρ₁ x))).symm
      _ = _ := by simp [advectsDensity]

/-- Radial density makes all three diagonal second moments equal, by
permuting the actual Euclidean integration variables. In particular the
advected de Sitter potential is −H²I tr(AᵀA)/6 on a diagonal affine path.
The finite coordinate moments are the finite reference moment in coordinates. -/
theorem diagonal_inertia (ρ : ℝ → ℝ) (a : Fin 3 → ℝ)
    (finite : ∀ i : Fin 3, Integrable (fun x : Space => ρ ‖x‖*(x i)^2)) :
    (∫ x : Space, ρ ‖x‖ * ∑ i, (a i * x i)^2) =
    ((∑ i, (a i)^2)/3) * ∫ x : Space, ρ ‖x‖ * ‖x‖^2 := by
  let J := fun i : Fin 3 => ∫ x : Space, ρ ‖x‖*(x i)^2
  have eqJ (i : Fin 3) : J i = J 0 := by
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)
    have hp := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun x : Space => ρ ‖x‖*(x i)^2)
    have perm (x : Space) : T x i = x 0 := by
      change x ((Equiv.swap i (0:Fin 3)).symm i) = x 0
      simp
    simpa only [J, T.norm_map, perm] using hp.symm
  have moment : (∫ x : Space, ρ ‖x‖ * ‖x‖^2) = 3*J 0 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => finite i)]
    change (∑ i, J i) = _
    simp [eqJ]
  rw [moment]
  have split (x : Space) : ρ ‖x‖ * ∑ i, (a i*x i)^2 =
      ∑ i, (a i)^2 * (ρ ‖x‖*(x i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [split]
  rw [integral_finsetSum _ (fun i _ => (finite i).const_mul ((a i)^2))]
  simp_rw [integral_const_mul]
  change (∑ i, (a i)^2 * J i) = _
  simp_rw [eqJ]
  rw [← Finset.sum_mul]
  ring

/-- For the physical normalized energy the angular factor is nonnegative.
Thus the prolate runaway follows directly for the *angular integral*,
without evaluating it in a special-function coordinate. -/
theorem prolate_angular_runaway (χ : ℝ) (hχ : 0 < χ) (A : ℝ → Space →ₗ[ℝ] Space) :
    Filter.Tendsto (fun t : ℝ => 1 -
      ((∫ n : Direction, ‖A t n.val‖⁻¹ ∂area)/(4*Real.pi)) -
      χ*((1/t)^2+(1/t)^2+(t^2)^2-3)/6) Filter.atTop Filter.atBot := by
  apply Filter.tendsto_atBot.mpr
  intro b
  have hg : Filter.Tendsto (fun t : ℝ => t^4) Filter.atTop Filter.atTop := Filter.tendsto_pow_atTop (by decide)
  filter_upwards [hg.eventually_ge_atTop (3+6*(1-b)/χ)] with t ht
  have hF : 0 ≤ (∫ n : Direction, ‖A t n.val‖⁻¹ ∂area)/(4*Real.pi) :=
    div_nonneg (integral_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hb : 6*(1-b)/χ ≤ (1/t)^2+(1/t)^2+(t^2)^2-3 := by
    nlinarith [sq_nonneg (1/t)]
  have := (div_le_iff₀ hχ).mp hb
  linarith

#print axioms deformed_integrable
#print axioms zero_reference_counterexample
#print axioms diagonal_inertia
#print axioms prolate_angular_runaway
#print axioms affine_undivided
#print axioms homogeneous_shape
#print axioms affine_factor
end Cond.D17
