import Vendor.QFTStrings.ClassicalMechanics.NoetherCharge
import Vendor.QFTStrings.ClassicalMechanics.FirstVariationBoundary
import Vendor.QFTStrings.ClassicalMechanics.CanonicalEnergyBalance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! One real coordinate with a quadratic Lagrangian and Rayleigh force `-c q̇`. -/

namespace DeSitter.Damping

open QFTStrings.ClassicalMechanics.NoetherCharge
open QFTStrings.ClassicalMechanics.FirstVariationBoundary
open QFTStrings.ClassicalMechanics.CanonicalEnergyBalance

noncomputable section

def oscillatorL (m k : ℝ) : Lagrangian := fun _ x v => m * v ^ 2 / 2 - k * x ^ 2 / 2

/-- Classical solutions of the damped oscillator equation on the whole real line. -/
def IsSolution (m c k : ℝ) (q : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 q ∧ ∀ t, m * deriv (velocity q) t + c * velocity q t + k * q t = 0

private theorem partials (m k t x v : ℝ) :
    Lq (oscillatorL m k) t x v = -(k * x) ∧ Lv (oscillatorL m k) t x v = m * v := by
  constructor
  · have h := (hasDerivAt_const x (m * v ^ 2 / 2)).sub
        ((((hasDerivAt_id x).pow 2).const_mul k).div_const 2)
    convert h.deriv using 1 <;> first | rfl | (dsimp; ring)
  · have h := ((((hasDerivAt_id v).pow 2).const_mul m).div_const 2).sub
        (hasDerivAt_const v (k * x ^ 2 / 2))
    convert h.deriv using 1 <;> first | rfl | (dsimp; ring)

/-- The canonical energy in the balance law is the mechanical energy, even for negative k. -/
theorem oscillator_energy (m k : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    canonicalEnergy (oscillatorL m k) q t = m * velocity q t ^ 2 / 2 + k * q t ^ 2 / 2 := by
  unfold canonicalEnergy momentum density
  rw [(partials m k t _ _).2]
  unfold oscillatorL
  ring

/-- The off-shell canonical balance evaluated on the damped equation of motion. -/
theorem damped_energy_balance {m c k : ℝ} {q : ℝ → ℝ} (hq : IsSolution m c k q) (t : ℝ) :
    HasDerivAt (canonicalEnergy (oscillatorL m k) q) (-c * velocity q t ^ 2) t := by
  have hL : SmoothL (oscillatorL m k) := by unfold SmoothL oscillatorL; fun_prop
  have hv : ContDiff ℝ 1 (velocity q) := hq.1.deriv'
  have hp : momentum (oscillatorL m k) q = fun u => m * velocity q u :=
    funext fun u => (partials m k u _ _).2
  have hr : residual (oscillatorL m k) q t = -c * velocity q t := by
    unfold QFTStrings.ClassicalMechanics.FirstVariationBoundary.residual
    rw [hp, ((hv.differentiable one_ne_zero t).hasDerivAt.const_mul m).deriv,
      (partials m k t _ _).1]
    linarith [hq.2 t]
  have h := energy_balance_hasDerivAt (oscillatorL m k) q hL hq.1 t
  simpa [hr, Lt, oscillatorL, pow_two, mul_assoc] using h

/-- Passive damping gives a nonpositive time derivative at every time. -/
theorem damped_energy_nonincreasing {m c k : ℝ} {q : ℝ → ℝ}
    (hc : 0 ≤ c) (hq : IsSolution m c k q) : Antitone (canonicalEnergy (oscillatorL m k) q) := by
  apply antitone_of_deriv_nonpos (fun t => (damped_energy_balance hq t).differentiableAt)
  intro t
  rw [(damped_energy_balance hq t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)

/-- A positive characteristic root yields an actual strictly increasing exponential solution. -/
theorem negative_stiffness_growing_solution (m c k : ℝ) (hm : 0 < m) (hc : 0 ≤ c) (hk : k < 0) :
    ∃ s : ℝ, 0 < s ∧ IsSolution m c k (fun t => Real.exp (s * t)) ∧
      StrictMono (fun t : ℝ => Real.exp (s * t)) := by
  -- Positive-root argument from report-plan/verification/IndexDamping.lean.
  let D := c ^ 2 - 4 * m * k
  have hD : c ^ 2 < D := by dsimp [D]; nlinarith [mul_neg_of_pos_of_neg hm hk]
  have hsq := Real.sq_sqrt ((sq_nonneg c).trans hD.le)
  have hgt : c < Real.sqrt D := by
    simpa only [Real.sqrt_sq hc] using Real.sqrt_lt_sqrt (sq_nonneg c) hD
  let s := (-c + Real.sqrt D) / (2 * m)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hroot : m * s ^ 2 + c * s + k = 0 := by
    dsimp [s]
    field_simp
    dsimp [D] at hsq
    nlinarith [hsq]
  have hd (t : ℝ) : HasDerivAt (fun u => Real.exp (s * u)) (s * Real.exp (s * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul s).exp
  have hv : velocity (fun u => Real.exp (s * u)) = fun t => s * Real.exp (s * t) :=
    funext fun t => (hd t).deriv
  refine ⟨s, hs, ⟨by fun_prop, ?_⟩, fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hs)⟩
  intro t
  rw [hv, ((hd t).const_mul s).deriv]
  linear_combination Real.exp (s * t) * hroot

#print axioms oscillator_energy
#print axioms damped_energy_balance
#print axioms damped_energy_nonincreasing
#print axioms negative_stiffness_growing_solution

end
end DeSitter.Damping
