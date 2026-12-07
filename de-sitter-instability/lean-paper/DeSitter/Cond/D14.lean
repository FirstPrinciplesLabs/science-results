import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped InnerProductSpace

namespace Cond.D14

/-- Polarization of the angular integral of r² e(u):e(v) for two
homogeneous radial powers r^d,r^e multiplying a unit L² scalar harmonic.
The terms are respectively rr, twice rA, and AB. The AB Hessian term
uses ∫|Hess Y|²=λ(λ−1), λ=ℓ(ℓ+1), on the unit two-sphere. -/
noncomputable def strainPair (lam d e U V S T : ℝ) : ℝ :=
  d*e*U*S + lam/2*((d-1)*V+U)*((e-1)*T+S)
  + 2*U*S - lam*(U*T+S*V) + lam*(lam-1)*V*T

/-- Dimensionless Stokes profile has radial and tangential coefficients
(A,B) q^(ℓ−1) + (C,D) q^(ℓ+1), multiplied by f/(2ℓ+1).
The factor R restores the dimension of the strain integral. -/
noncomputable def stokesEnergy (k : ℕ) (R f : ℝ) : ℝ :=
  let l : ℝ := k+2
  let lam := l*(l+1)
  let A := l*(l+2)
  let B := l+2
  let C := -(l-1)*(l+1)
  let D := -(l-1)*(l+3)/l
  R*(f/(2*l+1))^2 *
    ∫ q in (0:ℝ)..1,
      strainPair lam (l-1) (l-1) A B A B * q^(2*k+2) +
      2*strainPair lam (l-1) (l+1) A B C D * q^(2*k+4) +
      strainPair lam (l+1) (l+1) C D C D * q^(2*k+6)

noncomputable def alpha (l : ℝ) : ℝ := (l-1)*(2*l^2+4*l+3)/(l*(2*l+1))

private theorem moment (a : ℝ) (n : ℕ) :
    (∫ q in (0:ℝ)..1, a * q^n) = a / (n+1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

theorem stokes_energy (k : ℕ) (R f : ℝ) :
    stokesEnergy k R f = R * alpha (k+2) * f^2 := by
  unfold stokesEnergy
  dsimp only
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, moment, moment, moment]
  · unfold strainPair alpha
    push_cast
    field_simp
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- Coded on the full admissible strain space. Identify the Stokes
extension S by the radial profile above. Green orthogonality is required
against each element of the solenoidal zero-normal-trace variation space W.
No condition of affine dependence or finite-dimensionality is imposed. -/
theorem green_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E) (W : Submodule ℝ E)
    (green : ∀ w ∈ W, inner ℝ S w = 0) :
    IsLeast ((fun w : E => ‖S+w‖^2) '' (W : Set E)) (‖S‖^2) := by
  constructor
  · exact ⟨0, W.zero_mem, by simp⟩
  · rintro e ⟨w, hw, rfl⟩
    change ‖S‖^2 ≤ ‖S+w‖^2
    rw [norm_add_sq_real, green w hw]
    nlinarith [sq_nonneg ‖w‖]

/-- In the angular strain coordinates (rr, rA, mean AB, trace-free AB),
r²|e|² is the following nonnegative weighted sum of squares. The last
channel is the coefficient of the trace-free angular Hessian. -/
noncomputable def angularPair (lam : ℝ) (a b : Fin 4 → ℝ) : ℝ :=
  a 0*b 0 + lam/2*a 1*b 1 + 2*a 2*b 2 + lam*(lam-2)/2*a 3*b 3

noncomputable def channels (lam d U V : ℝ) : Fin 4 → ℝ :=
  ![d*U, (d-1)*V+U, U-lam*V/2, V]

private theorem channel_pair (lam d e U V S T : ℝ) :
    angularPair lam (channels lam d U V) (channels lam e S T) =
    strainPair lam d e U V S T := by
  simp [angularPair, channels, strainPair]
  ring

noncomputable def stokesChannels (k : ℕ) (f q : ℝ) : Fin 4 → ℝ :=
  let l : ℝ := k+2
  let lam := l*(l+1)
  fun i => f/(2*l+1) *
    (q^(k+1) * channels lam (l-1) (l*(l+2)) (l+2) i +
      q^(k+3) * channels lam (l+1) (-(l-1)*(l+1)) (-(l-1)*(l+3)/l) i)

private theorem square_pair (lam u a b : ℝ) (A B : Fin 4 → ℝ) :
    angularPair lam (fun i => u*(a*A i+b*B i)) (fun i => u*(a*A i+b*B i)) =
    u^2*(angularPair lam A A*a^2 + 2*angularPair lam A B*(a*b) +
      angularPair lam B B*b^2) := by
  unfold angularPair
  ring

theorem trace_energy (k : ℕ) (R f : ℝ) :
    R * (∫ q in (0:ℝ)..1, angularPair ((k+2:ℝ)*(k+3)) (stokesChannels k f q)
      (stokesChannels k f q)) = R * alpha (k+2) * f^2 := by
  rw [← stokes_energy, stokesEnergy, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only [stokesChannels]
  rw [show (k+3:ℝ) = k+2+1 by ring, square_pair, channel_pair, channel_pair, channel_pair]
  rw [← pow_mul, ← pow_add, ← pow_mul]
  congr 3 <;> ring_nf

/-- Competitors may have arbitrary strain in all other angular components:
Z is the angular L²-orthogonal complement, represented by its norm. The
functions below are the q-integrable angular strains of admissible fields.
The assumed Green identity is imposed on the entire supplied variation class. -/
theorem relaxed_minimum {Z : Type*} [NormedAddCommGroup Z]
    (k : ℕ) (R f : ℝ) (hR : 0 ≤ R)
    (W : Set ((ℝ → Fin 4 → ℝ) × (ℝ → Z))) (zero_admissible : (0,0) ∈ W)
    (finiteCross : ∀ w ∈ W, IntervalIntegrable
      (fun q => angularPair ((k+2:ℝ)*(k+3)) (stokesChannels k f q) (w.1 q)) volume 0 1)
    (finiteStrain : ∀ w ∈ W, IntervalIntegrable
      (fun q => angularPair ((k+2:ℝ)*(k+3)) (w.1 q) (w.1 q) + ‖w.2 q‖^2) volume 0 1)
    (green : ∀ w ∈ W, (∫ q in (0:ℝ)..1,
      angularPair ((k+2:ℝ)*(k+3)) (stokesChannels k f q) (w.1 q)) = 0) :
    IsLeast ((fun w : (ℝ → Fin 4 → ℝ) × (ℝ → Z) =>
      R * (∫ q in (0:ℝ)..1, angularPair ((k+2:ℝ)*(k+3))
        (stokesChannels k f q + w.1 q) (stokesChannels k f q + w.1 q) + ‖w.2 q‖^2)) '' W)
      (R * alpha (k+2) * f^2) := by
  let lam : ℝ := (k+2:ℝ)*(k+3)
  have pos : 2 ≤ lam := by dsimp [lam]; nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
  have continuousSquare : Continuous (fun q => angularPair lam
      (stokesChannels k f q) (stokesChannels k f q)) := by
    unfold angularPair stokesChannels
    fun_prop
  constructor
  · refine ⟨(0,0), zero_admissible, ?_⟩
    simpa using trace_energy k R f
  · rintro e ⟨w, hw, rfl⟩
    rw [← trace_energy]
    apply mul_le_mul_of_nonneg_left _ hR
    change _ ≤ ∫ q in (0:ℝ)..1, angularPair lam _ _ + _
    have splitQ (q : ℝ) : angularPair lam (stokesChannels k f q + w.1 q)
        (stokesChannels k f q + w.1 q) + ‖w.2 q‖^2 =
        angularPair lam (stokesChannels k f q) (stokesChannels k f q) +
        2*angularPair lam (stokesChannels k f q) (w.1 q) +
        (angularPair lam (w.1 q) (w.1 q) + ‖w.2 q‖^2) := by
      simp [angularPair]
      ring
    simp_rw [splitQ]
    have hi := continuousSquare.intervalIntegrable (μ := volume) 0 1
    have hc := (finiteCross w hw).const_mul 2
    rw [intervalIntegral.integral_add (hi.add hc) (finiteStrain w hw),
      intervalIntegral.integral_add hi hc, intervalIntegral.integral_const_mul, green w hw]
    simp only [mul_zero, add_zero]
    apply le_add_of_nonneg_right
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro q _
    change 0 ≤ angularPair lam (w.1 q) (w.1 q) + ‖w.2 q‖^2
    unfold angularPair
    nlinarith [sq_nonneg ((w.1 q) 0), sq_nonneg ((w.1 q) 2), sq_nonneg ‖w.2 q‖,
      mul_nonneg (by linarith : 0 ≤ lam) (sq_nonneg ((w.1 q) 1)),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ lam) (by linarith : 0 ≤ lam-2))
        (sq_nonneg ((w.1 q) 3))]

theorem quadrupole : alpha 2 = 19/10 ∧ 5*(2*alpha 2) = 19 := by
  norm_num [alpha]

#print axioms stokes_energy
#print axioms green_minimum
#print axioms trace_energy
#print axioms relaxed_minimum
#print axioms quadrupole
end Cond.D14
