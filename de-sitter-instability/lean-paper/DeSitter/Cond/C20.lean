import Vendor.Physlib.Cond.Alpha.ProbabilisticTheory.Measurement.BornRule

/-! C20. Local 4.34 ports of PhyslibAlpha's Measurement/Pushforward.lean and
Measurement/BornRule.lean, with their local dependencies, construct the normalized
countably additive POVM and its Born laws. For the physical application one supplies
the spectral effects, normal compression/preparations, and bounded-record return. -/

namespace Cond.C20
open ProbabilisticTheory MeasureTheory Filter Topology

/-- Pointwise bounded-record return evaluated at one compressed spectral effect gives
convergence of the event probabilities of the resulting countably additive Born laws. -/
theorem fixed_bin_return {Ω E F : Type*} [MeasurableSpace Ω]
    [OrderUnitSpace E] [OrderUnitSpace F]
    (P : EffectValuedMeasure Ω E) (φ : Channel E F) (hφ : φ.IsNormal)
    (ω : ℝ → 𝓢[ℝ, F]) (ω₀ : 𝓢[ℝ, F]) (hω : ∀ t, (ω t).IsNormal)
    (hω₀ : ω₀.IsNormal)
    (hreturn : ∀ e : Effect F, Tendsto (fun t ↦ ω t (e : F)) atTop (𝓝 (ω₀ (e : F))))
    (s : Set Ω) (hs : MeasurableSet s) :
    Tendsto (fun t ↦ (((P.map φ hφ).probabilityLaw (ω t) (hω t) : Measure Ω) s))
      atTop (𝓝 (((P.map φ hφ).probabilityLaw ω₀ hω₀ : Measure Ω) s)) := by
  simp only [EffectValuedMeasure.probabilityLaw_apply _ _ _ _ hs]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hreturn ((P.map φ hφ) s hs))

#print axioms ProbabilisticTheory.EffectValuedMeasure.map
#print axioms ProbabilisticTheory.EffectValuedMeasure.coe_map_apply
#print axioms ProbabilisticTheory.EffectValuedMeasure.probabilityLaw_apply
#print axioms fixed_bin_return
end Cond.C20
