import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace DeSitter.Merge
open MeasureTheory Real
noncomputable section

def eta (H t : ℝ) := H⁻¹ * exp (-H*t)

/-- The geometric mean and the two energy arguments on the central geodesic. -/
theorem midpoint_scales {H : ℝ} (hH : 0 < H) (T s : ℝ) :
    let b := eta H T
    sqrt (eta H (T+s/2) * eta H (T-s/2)) = b ∧
    eta H (T+s/2) = exp (-H*s/2)*b ∧ eta H (T-s/2) = exp (H*s/2)*b := by
  dsimp only
  have hp : 0 < eta H T := mul_pos (inv_pos.mpr hH) (exp_pos _)
  have plus : eta H (T+s/2) = exp (-H*s/2)*eta H T := by
    unfold eta
    rw [show -H*(T+s/2) = -H*s/2 + -H*T by ring, exp_add]; ring
  have minus : eta H (T-s/2) = exp (H*s/2)*eta H T := by
    unfold eta
    rw [show -H*(T-s/2) = H*s/2 + -H*T by ring, exp_add]; ring
  refine ⟨?_, plus, minus⟩
  rw [plus, minus, show exp (-H*s/2)*eta H T*(exp (H*s/2)*eta H T) =
    exp (-H*s/2)*exp (H*s/2)*(eta H T)^2 by ring, ← exp_add,
    show -H*s/2 + H*s/2 = 0 by ring, exp_zero, one_mul, sqrt_sq hp.le]

/-- F takes the two scaled momenta and the physical momentum label (which can
carry n and κ). Lebesgue-integrable completion on the entire momentum space. -/
theorem worldline_stationary {d : ℕ} {H : ℝ} (hH : 0 < H) (T s : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Integrable (fun q => F (exp (-H*s/2) • q) (exp (H*s/2) • q) q)) :
    let b := sqrt (eta H (T+s/2) * eta H (T-s/2))
    let D := fun p => b^d • F (eta H (T+s/2) • p) (eta H (T-s/2) • p) (b • p)
    Integrable D ∧ (∫ p, D p) = ∫ q, F (exp (-H*s/2) • q) (exp (H*s/2) • q) q := by
  obtain ⟨hb, hp, hm⟩ := midpoint_scales hH T s
  dsimp only
  rw [hb, hp, hm]
  simp only [mul_smul]
  let b := eta H T
  have hpos : 0 < b := mul_pos (inv_pos.mpr hH) (exp_pos _)
  let f := fun q => F (exp (-H*s/2) • q) (exp (H*s/2) • q) q
  change Integrable (fun p => b^d • f (b • p)) ∧
    (∫ p, b^d • f (b • p)) = ∫ q, f q
  refine ⟨((integrable_comp_smul_iff volume f hpos.ne').mpr hF).smul (b^d), ?_⟩
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume f b (hR := hpos.le),
    Module.finrank_pi, Fintype.card_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero d hpos.ne'),
    one_smul]

#print axioms midpoint_scales
#print axioms worldline_stationary
end
end DeSitter.Merge
