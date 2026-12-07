import Vendor.Physlib.Alpha.Mathematics.TauCeti.Analysis.Fourier.Pontryagin.StronglyContinuous
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DeSitter.M2.Mixing

open MeasureTheory Filter Finset Set
open scoped Topology InnerProductSpace
namespace DeSitter.M2
noncomputable section
private def average (z : ℂ) (n : ℕ) := (n:ℝ)⁻¹ • ∑ k ∈ range n, z^k

private lemma average_bound {z : ℂ} (hz : ‖z‖=1) (n : ℕ) : ‖average z n‖ ≤ 1 := by
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n:ℝ)⁻¹ * ∑ k ∈ range n, ‖z^k‖ := by gcongr; apply norm_sum_le
    _ ≤ 1 := by simp [norm_pow,hz]; by_cases hn : n=0 <;> simp [hn]

private lemma average_limit {z : ℂ} (hz : ‖z‖=1) :
    Tendsto (average z) atTop (𝓝 (if z=1 then 1 else 0)) := by
  split_ifs with he
  · subst z
    unfold average
    simpa using (tendsto_const_nhds (x := (1:ℂ)) (f := atTop (α := ℕ))).cesaro_smul
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have lim := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2/‖z-1‖)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using lim)
    rw [average,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),geom_sum_eq he,norm_div]
    gcongr
    exact (norm_sub_le _ _).trans_eq (by simp [norm_pow,hz]; norm_num)

abbrev TimeDual := PontryaginDual (Multiplicative ℝ)
variable [MeasurableSpace TimeDual] [BorelSpace TimeDual]

/-- Integer-time Cesàro averages localize on an entire equal-phase fiber.
Each singleton lies in one such null fiber, even when frequencies alias. -/
theorem noAtoms_of_transform_decay (μ : FiniteMeasure TimeDual)
    (decay : Tendsto μ.pontryaginMeasureTransform atTop (𝓝 0)) :
    NullSingletonClass μ.toMeasure := by
  classical
  constructor
  intro η
  let φ (χ : TimeDual) : ℂ := χ (.ofAdd (1:ℝ))
  let z (χ : TimeDual) := φ χ / φ η
  have unit (χ : TimeDual) : ‖φ χ‖=1 := Circle.norm_coe _
  have unitZ χ : ‖z χ‖=1 := by simp [z,unit]
  have cz : Continuous z := (TauCeti.PontryaginDual.continuous_coe_eval_const _).div_const _
  let S := {χ | z χ=1}
  have hS : MeasurableSet S := measurableSet_eq_fun cz.measurable measurable_const
  have dct := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n χ => average (z χ) n) (f := S.indicator (fun _ => (1:ℂ))) (fun _ => 1)
    (fun n => (show Continuous (fun χ => average (z χ) n) by unfold average; fun_prop).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun χ => average_bound (unitZ χ) n)
    (ae_of_all _ fun χ => by simpa [S,Set.indicator_apply] using average_limit (unitZ χ))
  have character (χ : TimeDual) (k : ℕ) :
      φ χ ^ k = (χ (.ofAdd (k:ℝ)) : ℂ) := by
    change ((χ (.ofAdd (1:ℝ)) : Circle) : ℂ)^k = _
    rw [← Circle.coe_pow,← map_pow,← ofAdd_nsmul]
    simp
  have coef (k : ℕ) : (∫ χ, z χ ^ k ∂μ.toMeasure) =
      μ.pontryaginMeasureTransform (k:ℝ) / φ η ^ k := by
    simp_rw [z,div_pow,character]
    rw [integral_div]
    rfl
  have moments : Tendsto (fun k : ℕ => ∫ χ, z χ^k ∂μ.toMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [coef,norm_div,norm_pow,unit,one_pow,div_one]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (decay.comp tendsto_natCast_atTop_atTop)
  have eq (n : ℕ) : (∫ χ, average (z χ) n ∂μ.toMeasure) =
      (n:ℝ)⁻¹ • ∑ k ∈ range n, ∫ χ, z χ^k ∂μ.toMeasure := by
    simp only [average,integral_smul]
    rw [integral_finsetSum]
    intro k _
    apply (integrable_const (1:ℝ)).mono' (cz.pow _).aestronglyMeasurable
    exact ae_of_all _ fun χ => by simp [norm_pow,unitZ]
  simp_rw [eq] at dct
  have zero := tendsto_nhds_unique dct moments.cesaro_smul
  rw [integral_indicator hS,setIntegral_const] at zero
  have null : μ.toMeasure S=0 := by simpa [Measure.real,ENNReal.toReal_eq_zero_iff,
    measure_ne_top] using zero
  apply measure_mono_null _ null
  simp [S,z,div_self (show φ η ≠ 0 by intro h; simpa [h] using unit η)]

/-- The cyclic spectral theorem constructs the scalar measure. Mixing of the
representation on the fixed-space complement is the physical input. -/
theorem mixing_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ (Multiplicative ℝ) H)
    (hc : ∀ v, Continuous fun t : ℝ => U (.ofAdd t) v) (hu : U.IsUnitary)
    (v : H) (mix : Tendsto (fun t : ℝ => ⟪v,U (.ofAdd t) v⟫_ℂ) (cocompact ℝ) (𝓝 0)) :
    ∃ μ : FiniteMeasure TimeDual, (∀ t, μ.pontryaginMeasureTransform t=⟪v,U (.ofAdd t) v⟫_ℂ) ∧
      Tendsto μ.pontryaginMeasureTransform (cocompact ℝ) (𝓝 0) ∧ NullSingletonClass μ.toMeasure := by
  obtain ⟨μ,_,hμ⟩ := U.exists_pontryaginMeasureTransform_eq_inner hc hu v
  have dec := mix.congr fun t => (hμ t).symm
  exact ⟨μ,hμ,dec,noAtoms_of_transform_decay μ (dec.mono_left atTop_le_cocompact)⟩

#print axioms noAtoms_of_transform_decay
#print axioms mixing_spectrum
#print axioms ContRepresentation.exists_pontryaginMeasureTransform_eq_inner
end
end DeSitter.M2
