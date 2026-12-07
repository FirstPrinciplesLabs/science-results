import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
namespace DeSitter.Top10
noncomputable section

/-- Lower orthonormal indices, with signature (-,+,+,+).
The radial component of the four-velocity is -y/√f. -/
theorem thermal_flux (C y : ℝ) (hf : 0 < 1-y^2) :
    let f := 1-y^2
    let ρ := C/f^2
    let p := ρ/3
    (ρ+p)*(-y/Real.sqrt f)*(-1/Real.sqrt f) = 4*C*y/(3*f^3) := by
  dsimp only
  field_simp [hf.ne', (Real.sqrt_pos.mpr hf).ne']
  rw [Real.sq_sqrt hf.le]
  ring

def radialFlux (C H r : ℝ) := 4*C*(H*r)/(3*(1-(H*r)^2)^3)

/-- Each Cartesian diagonal partial at the origin is the signed-axis derivative.
The divergence is the trace of those three partials in physical coordinates. -/
theorem central_flux_balance (C H : ℝ) :
    radialFlux C H 0 = 0 ∧ HasDerivAt (radialFlux C H) (4*C*H/3) 0 ∧
    (∑ _i : Fin 3, deriv (radialFlux C H) 0) = 4*H*C ∧
    3*H*(C+C/3) - (∑ _i : Fin 3, deriv (radialFlux C H) 0) = 0 := by
  have hy := (hasDerivAt_id (0:ℝ)).const_mul H
  have h := (hy.const_mul (4*C)).div ((((hy.pow 2).const_sub 1).pow 3).const_mul 3) (by norm_num)
  have hd : HasDerivAt (radialFlux C H) (4*C*H/3) 0 := by
    convert h using 1 <;> first | rfl | simp; ring
  refine ⟨by simp [radialFlux],hd,?_,?_⟩ <;> simp [hd.deriv] <;> ring

/-- Covariant time-radial flux in physical Cartesian coordinates. -/
def cartesianFlux (C H : ℝ) (R : Fin 3 → ℝ) (i : Fin 3) :=
  4*C*H*R i/(3*(1-H^2*(∑ j, (R j)^2))^3)

theorem divergence_at_centre (C H : ℝ) :
    cartesianFlux C H 0 = 0 ∧
    (∑ i : Fin 3, deriv (fun r => cartesianFlux C H (Pi.single i r) i) 0) = 4*H*C := by
  have haxis (i : Fin 3) : (fun r => cartesianFlux C H (Pi.single i r) i) = radialFlux C H := by
    funext r
    simp [cartesianFlux,radialFlux,Pi.single_apply,ite_pow,
      ← mul_pow,mul_assoc]
  constructor
  · ext i; simp [cartesianFlux]
  · simpa only [haxis] using (central_flux_balance C H).2.2.1

#print axioms divergence_at_centre
#print axioms thermal_flux
#print axioms central_flux_balance
end
end DeSitter.Top10
