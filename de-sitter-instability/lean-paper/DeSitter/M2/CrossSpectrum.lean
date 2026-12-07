import DeSitter.M2.Spectrum
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.Integral

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace DeSitter.M2
noncomputable section
variable [MeasurableSpace TimeDual] [BorelSpace TimeDual]

/-- Fourier–Stieltjes transform of a complex measure by integration against
its real and imaginary signed measures. -/
def crossTransform (ν : ComplexMeasure TimeDual) (t : ℝ) : ℂ :=
  (∫ᵛ χ, (χ (Multiplicative.ofAdd t) : ℂ) ∂<•ν.re) +
    Complex.I * (∫ᵛ χ, (χ (Multiplicative.ofAdd t) : ℂ) ∂<•ν.im)

private def difference (μ ν : FiniteMeasure TimeDual) : SignedMeasure TimeDual :=
  (1/4:ℝ) • (μ.toMeasure.toSignedMeasure-ν.toMeasure.toSignedMeasure)

private lemma transform_difference (μ ν : FiniteMeasure TimeDual) (t : ℝ) :
    (∫ᵛ χ, (χ (Multiplicative.ofAdd t) : ℂ) ∂<•(difference μ ν)) =
      (μ.pontryaginMeasureTransform t-ν.pontryaginMeasureTransform t)/4 := by
  have hi (m : FiniteMeasure TimeDual) : m.toMeasure.toSignedMeasure.Integrable
      (fun χ => (χ (Multiplicative.ofAdd t) : ℂ)) := by
    simpa only [VectorMeasure.Integrable,Measure.variation_toSignedMeasure] using
      TauCeti.PontryaginDual.integrable_coe_eval (μ := m.toMeasure) (.ofAdd t)
  rw [difference,VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_sub_vectorMeasure (hi μ) (hi ν)]
  simp only [VectorMeasure.integral_toSignedMeasure,FiniteMeasure.pontryaginMeasureTransform_apply,
    Complex.real_smul]
  push_cast
  ring

/-- Polarization also constructs the off-diagonal finite complex spectral
measures on the mixing subspace. Each singleton has zero complex mass. -/
theorem mixing_cross_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ContRepresentation ℂ (Multiplicative ℝ) H)
    (hc : ∀ v, Continuous fun t : ℝ => U (.ofAdd t) v) (hu : U.IsUnitary)
    (mix : ∀ v w : H, Tendsto (fun t : ℝ => ⟪v,U (.ofAdd t) w⟫_ℂ) (cocompact ℝ) (𝓝 0))
    (v w : H) :
    ∃ ν : ComplexMeasure TimeDual, (∀ t, crossTransform ν t=⟪v,U (.ofAdd t) w⟫_ℂ) ∧
      Tendsto (crossTransform ν) (cocompact ℝ) (𝓝 0) ∧ ∀ χ, ν {χ}=0 := by
  choose m ident _ null using fun z : H => mixing_spectrum U hc hu z (mix z z)
  let ν := (difference (m (v+w)) (m (v-w))).toComplexMeasure
    (difference (m (v-Complex.I • w)) (m (v+Complex.I • w)))
  have eq t : crossTransform ν t=⟪v,U (.ofAdd t) w⟫_ℂ := by
    simp only [crossTransform,ν,SignedMeasure.re_toComplexMeasure,SignedMeasure.im_toComplexMeasure,
      transform_difference,ident,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_I]
    linear_combination (norm := ring_nf) ((⟪w,U (.ofAdd t) v⟫_ℂ-⟪v,U (.ofAdd t) w⟫_ℂ)/2)*Complex.I_sq
  refine ⟨ν,eq,(mix v w).congr (fun t => (eq t).symm),fun χ => ?_⟩
  have h (z : H) : (m z).toMeasure.toSignedMeasure {χ}=0 := by
    let := null z
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)]
    simp [Measure.real]
  simp [ν,SignedMeasure.toComplexMeasure_apply,difference,h]
  rfl

#print axioms mixing_cross_spectrum
end
end DeSitter.M2
