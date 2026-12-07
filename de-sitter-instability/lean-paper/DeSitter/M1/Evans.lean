import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace DeSitter.M1
open Filter
open scoped Topology
open ContinuousLinearMap

/-- Scalar implicit zero, including local uniqueness, over either scalar field.
Coordinates are (control parameter, spectral parameter). -/
theorem implicit_zero {𝕜 : Type*} [RCLike 𝕜] (E : 𝕜 × 𝕜 → 𝕜) (a b : 𝕜)
    (d : (𝕜 × 𝕜) →L[𝕜] 𝕜) (hstrict : HasStrictFDerivAt E d (a,b))
    (hzero : E (a,b) = 0) (hs : d (0,1) ≠ 0) :
    ∃ s : 𝕜 → 𝕜, s a = b ∧ (∀ᶠ p in 𝓝 (a,b), E p = 0 ↔ s p.1 = p.2) ∧
      HasDerivAt s (-d (1,0) / d (0,1)) a := by
  let ds := d ∘L inr 𝕜 𝕜 𝕜
  have scale (z : 𝕜) : ds z = z * d (0,1) := by
    change d (0,z) = _
    simpa using d.map_smul z ((0,1) : 𝕜 × 𝕜)
  have hinv : ds.IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 _ hs), by apply ContinuousLinearMap.ext; intro z; exact (scale z).symm⟩
  let s := hstrict.implicitFunctionOfProdDomain hinv
  have graph := hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  rw [hzero] at graph
  refine ⟨s,graph.self_of_nhds.mp hzero, graph, ?_⟩
  have deriv := (hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
  convert deriv using 1
  change -d (1,0) / d (0,1) = -(ds.inverse (d (1,0)))
  rw [neg_div, neg_inj, eq_comm, hinv.inverse_apply_eq, scale, div_mul_cancel₀ _ hs]

theorem evans_branch {𝕜 : Type*} [RCLike 𝕜] (E : 𝕜 × 𝕜 → 𝕜) (xc : 𝕜)
    (ha : AnalyticAt 𝕜 E (xc,0)) (hzero : E (xc,0) = 0)
    (d : (𝕜 × 𝕜) →L[𝕜] 𝕜) (hd : HasFDerivAt E d (xc,0))
    (hs : d (0,1) ≠ 0) :
    ∃ s : 𝕜 → 𝕜, s xc = 0 ∧ (∀ᶠ p in 𝓝 (xc,(0:𝕜)), E p = 0 ↔ s p.1 = p.2) ∧
      HasDerivAt s (-d (1,0) / d (0,1)) xc :=
  implicit_zero E xc 0 d ((ha.contDiffAt (n := 1)).hasStrictFDerivAt' hd one_ne_zero) hzero hs

/-- For a real branch, a positive derivative puts the two nearby sides on
opposite sides of the imaginary axis. -/
theorem evans_crossing_direction {s : ℝ → ℝ} {a q : ℝ} (hz : s a = 0)
    (hd : HasDerivAt s q a) (hq : 0 < q) :
    ∀ᶠ x in 𝓝[≠] a, 0 < s x / (x-a) := by
  have h : ∀ᶠ x in 𝓝[≠] a, 0 < slope s a x := hd.tendsto_slope (Ioi_mem_nhds hq)
  simpa [slope, hz, div_eq_inv_mul] using h

theorem evans_half_planes {s : ℂ → ℂ} {a : ℝ} {q : ℂ} (hz : s a = 0)
    (hd : HasDerivAt s q (a : ℂ)) (hq : 0 < q.re) :
    ∀ᶠ (x : ℝ) in 𝓝[≠] a, 0 < (s (x:ℂ)).re / (x-a) :=
  evans_crossing_direction (by simp [hz]) hd.real_of_complex hq

#print axioms evans_half_planes
#print axioms implicit_zero
#print axioms evans_branch
#print axioms evans_crossing_direction
end DeSitter.M1
