import Vendor.Physlib.Alpha.ProbabilisticTheory.Measurement.BornRule
import Mathlib.Topology.Instances.ENNReal.Lemmas

open ProbabilisticTheory Filter MeasureTheory
open scoped Topology
namespace DeSitter.M2
variable {Ω E F T : Type*} [MeasurableSpace Ω] [OrderUnitSpace E] [OrderUnitSpace F]

/-- Spectral effects and normal unital positive compression are the physical
inputs. The returned POVM carries normalization and countable order-additivity.
The normal preparations define genuine probability measures on all bins. -/
theorem fixed_bin_return (P : EffectValuedMeasure Ω E) (φ : Channel E F)
    (hφ : φ.IsNormal) (ρ : T → 𝓢[ℝ, F]) (ρ₀ : 𝓢[ℝ, F])
    (hn : ∀ t, (ρ t).IsNormal) (hn₀ : ρ₀.IsNormal) (l : Filter T)
    (ret : ∀ e : Effect F, Tendsto (fun t => ρ t (e : F)) l (𝓝 (ρ₀ e))) :
    ∃ Q : EffectValuedMeasure Ω F, (∀ s hs, (Q s hs : F) = φ (P s hs)) ∧
      ∀ s : Set Ω, MeasurableSet s →
        Tendsto (fun t => (Q.probabilityLaw (ρ t) (hn t) : Measure Ω) s) l
          (𝓝 ((Q.probabilityLaw ρ₀ hn₀ : Measure Ω) s)) := by
  refine ⟨P.map φ hφ, fun _ _ => rfl, fun s hs => ?_⟩
  simp only [EffectValuedMeasure.probabilityLaw_apply _ _ _ s hs]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ret _)

#print axioms fixed_bin_return
#print axioms EffectValuedMeasure.map
#print axioms EffectValuedMeasure.probabilityLaw_apply
end DeSitter.M2
