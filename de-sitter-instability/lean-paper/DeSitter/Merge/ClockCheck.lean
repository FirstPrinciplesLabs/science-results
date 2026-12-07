import DeSitter.Base.Level2Clocks

namespace DeSitter.Merge
open MeasureTheory intervalIntegral
noncomputable section

/-- The positive-frequency survival weight is extended across 0 for taking a
right derivative. On the physical half-line it is the normalized remaining mass. -/
def survivor (w : ℝ → ℝ) (x : ℝ) := 1 - ∫ q in (0 : ℝ)..x, w q

/-- Differentiating the folded spectrum cancels the matter slopes from ±x. -/
theorem operation_endpoint {w S : ℝ → ℝ} (hw : Continuous w) {slope : ℝ}
    (hS : HasDerivAt S slope 0) :
    HasDerivAt (fun x => 2 * (survivor w x * S x + S (-x))) (-2*w 0*S 0) 0 := by
  have hsurv : HasDerivAt (survivor w) (-w 0) 0 := by
    unfold survivor
    exact (integral_hasDerivAt_right (hw.intervalIntegrable 0 0)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_sub 1
  have hneg : HasDerivAt S slope (-0) := by simpa using hS
  have href := hneg.comp 0 (hasDerivAt_neg (0 : ℝ))
  convert (((hsurv.mul hS).add href).const_mul 2) using 1
  · simp [Function.comp_def]
  · simp [survivor]; ring

#print axioms operation_endpoint
#print axioms DeSitter.Clock.dressed_tails
end
end DeSitter.Merge
