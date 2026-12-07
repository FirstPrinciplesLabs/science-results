import Vendor.Physlib.Cond.Analysis.Fourier.Pontryagin.StronglyContinuous
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! C19. Physlib 4.35's cyclic spectral theorem is ported in the imported local
module, with its integrated-operator proof. The atom argument below averages the
coefficient against one character at integer times. This bounds the mass of the
entire alias class of that character, hence in particular its singleton. -/
noncomputable section
namespace Cond.C19
open Filter MeasureTheory Topology
open scoped InnerProductSpace

private def mean (n : ℕ) (z : ℂ) : ℂ := (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n, z ^ i

private theorem mean_bound (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖mean n z‖ ≤ 1 := by
  unfold mean
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖z ^ i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ 1 := by
      simp only [norm_pow, hz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      by_cases hn : n = 0 <;> simp [hn]

private theorem mean_limit (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun n ↦ mean n z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  split_ifs with h
  · subst z
    simpa [mean] using (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop (α := ℕ))).cesaro_smul
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 / ‖z - 1‖)) (fun n : ℕ ↦ norm_nonneg (mean n z)) ?_ ?_
    · intro n
      rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        geom_sum_eq h, norm_div]
      gcongr
      simpa [hz, one_add_one_eq_two] using norm_sub_le (z ^ n) (1 : ℂ)
    · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        (2 / ‖z - 1‖)

abbrev Dual := PontryaginDual (Multiplicative ℝ)
local instance : MeasurableSpace Dual := borel _
local instance : BorelSpace Dual := ⟨rfl⟩

private def evalOne (χ : Dual) : ℂ := χ (Multiplicative.ofAdd (1 : ℝ))

private theorem eval_nat (χ : Dual) (n : ℕ) :
    (χ (Multiplicative.ofAdd (n : ℝ)) : ℂ) = evalOne χ ^ n := by
  rw [show (n : ℝ) = n • (1 : ℝ) by simp, ofAdd_nsmul, map_pow, Circle.coe_pow]
  rfl

/-- A finite positive measure with decaying transform gives every singleton mass zero.
At integer times, weighted geometric means detect the whole class with a common
time-one phase. Positivity bounds the mass of the given character by that class. -/
theorem noAtoms_of_transform_decay (μ : FiniteMeasure Dual)
    (hdecay : Tendsto μ.pontryaginMeasureTransform atTop (𝓝 0)) : NullSingletonClass μ.toMeasure := by
  classical
  constructor
  intro θ
  let z (χ : Dual) := evalOne χ / evalOne θ
  have hnorm (χ : Dual) : ‖z χ‖ = 1 := by simp [z, evalOne]
  have hc : Continuous z :=
    (TauCeti.PontryaginDual.continuous_coe_eval_const _).div_const _
  let s : Set Dual := {χ | z χ = 1}
  have hs : MeasurableSet s := (isClosed_eq hc continuous_const).measurableSet
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n χ ↦ mean n (z χ)) (f := s.indicator (fun _ ↦ (1 : ℂ))) (fun _ ↦ (1 : ℝ))
    (fun n ↦ by
      apply Continuous.aestronglyMeasurable
      unfold mean
      fun_prop)
    (integrable_const _) (fun n ↦ .of_forall fun χ ↦ mean_bound n _ (hnorm χ))
    (.of_forall fun χ ↦ by simpa [s, Set.indicator_apply] using mean_limit (z χ) (hnorm χ))
  rw [integral_indicator_const _ hs] at hlim
  have hint (n : ℕ) : Integrable (fun χ ↦ z χ ^ n) μ.toMeasure :=
    .of_bound ((hc.pow n).aestronglyMeasurable) 1 (.of_forall fun χ ↦ by simp [hnorm])
  have hphase (n : ℕ) :
      (∫ χ, z χ ^ n ∂μ.toMeasure) = μ.pontryaginMeasureTransform (n : ℝ) / evalOne θ ^ n := by
    simp only [z, div_pow, integral_div, FiniteMeasure.pontryaginMeasureTransform_apply, eval_nat]
  have hphaseLim : Tendsto (fun n : ℕ ↦ μ.pontryaginMeasureTransform (n : ℝ) / evalOne θ ^ n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div, evalOne] using (hdecay.comp tendsto_natCast_atTop_atTop).norm
  have havg : Tendsto (fun n ↦ ∫ χ, mean n (z χ) ∂μ.toMeasure) atTop (𝓝 0) := by
    simpa only [mean, integral_smul, integral_finsetSum _ (fun n _ ↦ hint n), hphase] using
      hphaseLim.cesaro_smul
  have heq := tendsto_nhds_unique hlim havg
  have hzero : μ.toMeasure.real s = 0 := by simpa using congrArg Complex.re heq
  have hmem : θ ∈ s := by simp [s, z, evalOne, Circle.coe_ne_zero]
  exact measure_mono_null (Set.singleton_subset_iff.mpr hmem) ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero)

/-- For an inner-regular finite spectral measure, absence of point masses also
excludes measure-theoretic atoms: every positive Borel set has a smaller
positive Borel subset. -/
theorem split_positive_set (μ : FiniteMeasure Dual) (hreg : μ.toMeasure.InnerRegular)
    (hpoint : NullSingletonClass μ.toMeasure) (s : Set Dual) (hs : MeasurableSet s)
    (hpos : 0 < μ.toMeasure s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.toMeasure t ∧ μ.toMeasure t < μ.toMeasure s := by
  obtain ⟨K, hKs, hK, hKpos⟩ := hs.exists_lt_isCompact hpos
  by_contra hnone
  apply hKpos.ne'
  apply hK.measure_zero_of_nhdsWithin
  intro x hx
  obtain ⟨U, hxU, hopen, hsmall⟩ := (isCompact_singleton (x := x)).exists_isOpen_lt_of_lt
    (μ := μ.toMeasure) (μ.toMeasure s) (by simpa using hpos)
  have hn : U ∩ s ∈ nhdsWithin x K :=
    inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds (Set.singleton_subset_iff.mp hxU)))
      (Filter.mem_of_superset self_mem_nhdsWithin hKs)
  refine ⟨U ∩ s, hn, ?_⟩
  by_contra hnonzero
  exact hnone ⟨U ∩ s, Set.inter_subset_right, hopen.measurableSet.inter hs,
    pos_iff_ne_zero.mpr hnonzero, (measure_mono Set.inter_subset_left).trans_lt hsmall⟩

/-- Positive-time decay suffices for two-sided Rajchman decay because the spectral
measure is positive and every negative-time character value is the conjugate. -/
theorem rajchman_of_positive_time (μ : FiniteMeasure Dual)
    (hdecay : Tendsto μ.pontryaginMeasureTransform atTop (𝓝 0)) :
    Tendsto μ.pontryaginMeasureTransform (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, hdecay⟩
  have hsym (t : ℝ) : μ.pontryaginMeasureTransform (-t) =
      starRingEnd ℂ (μ.pontryaginMeasureTransform t) := by
    simp only [FiniteMeasure.pontryaginMeasureTransform_apply, ← integral_conj, ofAdd_neg,
      map_inv, Circle.coe_inv_eq_conj]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (hdecay.comp tendsto_neg_atBot_atTop).norm
  simpa [Function.comp_def, hsym] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Apply to any vector on the mixing complement. The Fourier decay (Rajchman
property at both ends of the real line) and atomless measure are attached to its actual coefficient. -/
theorem mixing_spectral_measure (U : ContRepresentation ℂ (Multiplicative ℝ) H)
    (hcont : ∀ v, Continuous fun t : ℝ ↦ U (.ofAdd t) v) (hU : U.IsUnitary) (v : H)
    (hmix : Tendsto (fun t : ℝ ↦ ⟪v, U (.ofAdd t) v⟫_ℂ) atTop (𝓝 0)) :
    ∃ μ : FiniteMeasure Dual, μ.toMeasure.InnerRegular ∧
      (∀ t, μ.pontryaginMeasureTransform t = ⟪v, U (.ofAdd t) v⟫_ℂ) ∧
      Tendsto μ.pontryaginMeasureTransform (cocompact ℝ) (𝓝 0) ∧ NullSingletonClass μ.toMeasure := by
  obtain ⟨μ, hreg, hrep⟩ := U.exists_pontryaginMeasureTransform_eq_inner hcont hU v
  have hd := hmix.congr (fun t ↦ (hrep t).symm)
  exact ⟨μ, hreg, hrep, rajchman_of_positive_time μ hd, noAtoms_of_transform_decay μ hd⟩

omit [CompleteSpace H] in
theorem mixing_eigenvector_zero (U : ContRepresentation ℂ (Multiplicative ℝ) H)
    (v : H) (hmix : Tendsto (fun t : ℝ ↦ ⟪v, U (.ofAdd t) v⟫_ℂ) atTop (𝓝 0))
    (χ : Dual) (heig : ∀ t, U (.ofAdd t) v = (χ (.ofAdd t) : ℂ) • v) : v = 0 := by
  have h := hmix.norm
  simp only [heig, inner_smul_right, norm_mul, Circle.norm_coe, one_mul, norm_zero] at h
  have heq := tendsto_nhds_unique tendsto_const_nhds h
  simpa using heq

/-- Paper form: take the orthogonal complement of the actual invariant submodule
and assume mixing of matrix coefficients there. -/
theorem mixing_complement (U : ContRepresentation ℂ (Multiplicative ℝ) H)
    (hcont : ∀ v, Continuous fun t : ℝ ↦ U (.ofAdd t) v) (hU : U.IsUnitary)
    (hmix : ∀ u ∈ U.invariantsᗮ, ∀ v ∈ U.invariantsᗮ,
      Tendsto (fun t : ℝ ↦ ⟪u, U (.ofAdd t) v⟫_ℂ) atTop (𝓝 0))
    (v : H) (hv : v ∈ U.invariantsᗮ) :
    (∃ μ : FiniteMeasure Dual, μ.toMeasure.InnerRegular ∧
      (∀ t, μ.pontryaginMeasureTransform t = ⟪v, U (.ofAdd t) v⟫_ℂ) ∧
      Tendsto μ.pontryaginMeasureTransform (cocompact ℝ) (𝓝 0) ∧ NullSingletonClass μ.toMeasure ∧
      ∀ s, MeasurableSet s → 0 < μ.toMeasure s →
        ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.toMeasure t ∧ μ.toMeasure t < μ.toMeasure s) ∧
    (∀ χ : Dual, (∀ t, U (.ofAdd t) v = (χ (.ofAdd t) : ℂ) • v) → v = 0) := by
  obtain ⟨μ, hreg, hcoeff, hdec, hnull⟩ := mixing_spectral_measure U hcont hU v (hmix v hv v hv)
  exact ⟨⟨μ, hreg, hcoeff, hdec, hnull, split_positive_set μ hreg hnull⟩,
    mixing_eigenvector_zero U v (hmix v hv v hv)⟩

#print axioms split_positive_set
#print axioms mixing_complement
#print axioms ContRepresentation.exists_pontryaginMeasureTransform_eq_inner
#print axioms rajchman_of_positive_time
#print axioms noAtoms_of_transform_decay
#print axioms mixing_spectral_measure
#print axioms mixing_eigenvector_zero
end Cond.C19
