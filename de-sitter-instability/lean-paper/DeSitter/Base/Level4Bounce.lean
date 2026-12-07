import DeSitter.Base.VerifiedAlgebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Evolution in the regular coordinate x = a². Continue x by its linear equation
even when a physical contracting solution ends at x = 0. Only x > 0 describes a radius. -/
namespace DeSitter.Bounce

open Real Set
noncomputable section

/-- The Friedmann constraint and acceleration law give x'' = 4x − 2. -/
theorem square_evolution {a v : ℝ → ℝ} {t k : ℝ} (ha : 0 < a t)
    (hav : HasDerivAt a (v t) t) (hacc : HasDerivAt v (a t - k / a t ^ 3) t)
    (henergy : v t ^ 2 = a t ^ 2 - 1 + k / a t ^ 2) :
    HasDerivAt (fun u => a u ^ 2) (2*a t*v t) t ∧
    HasDerivAt (fun u => 2*a u*v u) (4*a t^2 - 2) t := by
  constructor
  · convert hav.pow 2 using 1; ring
  · convert (hav.const_mul 2).mul hacc using 1
    field_simp [ha.ne'] at henergy ⊢
    nlinarith [henergy]

def radiusSq (A B t : ℝ) := 1/2 + A * exp (2*t) + B * exp (-2*t)
def speed (A B t : ℝ) := 2 * (A * exp (2*t) - B * exp (-2*t))

theorem explicit_evolution (A B t : ℝ) :
    HasDerivAt (radiusSq A B) (speed A B t) t ∧
    HasDerivAt (speed A B) (4 * radiusSq A B t - 2) t := by
  have hp := (((hasDerivAt_id t).const_mul 2).exp).const_mul A
  have hm := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul B
  constructor
  · convert ((hp.const_add (1/2)).add hm) using 1 <;> first | rfl | simp only [speed, id_eq]; ring
  · convert ((hp.sub hm).const_mul 2) using 1 <;> first | rfl | simp only [radiusSq, id_eq]; ring

/-- In the physical region the square root has velocity of the same sign as
the squared-radius velocity and obeys both FRW equations, including at a turn. -/
theorem radius_evolution {A B k t : ℝ} (hAB : 16*A*B = 1 - 4*k)
    (hx : 0 < radiusSq A B t) :
    let x := radiusSq A B t
    let v := speed A B t / (2 * sqrt x)
    HasDerivAt (fun u => sqrt (radiusSq A B u)) v t ∧
      v^2 = x - 1 + k / x ∧
      HasDerivAt (fun u => speed A B u / (2 * sqrt (radiusSq A B u)))
        (sqrt x - k / (sqrt x)^3) t := by
  have ha := (explicit_evolution A B t).1.sqrt hx.ne'
  refine ⟨ha, ?_⟩
  have he : exp (2*t) * exp (-2*t) = 1 := by rw [← exp_add]; ring_nf; simp
  have energy : (speed A B t)^2 = 4*((radiusSq A B t)^2 - radiusSq A B t + k) := by
    unfold speed radiusSq
    linear_combination -16*A*B*he - hAB
  constructor
  · rw [div_pow, mul_pow, sq_sqrt hx.le, energy]
    field_simp [hx.ne']
    ring
  · have hs := sqrt_pos.mpr hx
    have hden : 2 * sqrt (radiusSq A B t) ≠ 0 := by positivity
    convert (explicit_evolution A B t).2.div (ha.const_mul 2) hden using 1
    rw [← sq_sqrt hx.le] at energy
    field_simp [hs.ne']
    nlinarith [sq_sqrt hx.le, energy,
      congrArg (fun r : ℝ => r^2) (sq_sqrt hx.le)]

/-- Every solution agrees with the explicit continuation on its interval of existence.
A and B are fixed by the initial squared radius and its initial time derivative. -/
theorem solution_on_interval {U : Set ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (h0 : 0 ∈ U) {x v : ℝ → ℝ}
    (hx : ∀ t ∈ U, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ U, HasDerivAt v (4*x t-2) t) {t : ℝ} (ht : t ∈ U) :
    let A := (2*x 0 - 1 + v 0)/4
    let B := (2*x 0 - 1 - v 0)/4
    x t = radiusSq A B t ∧ v t = speed A B t := by
  have invariant (sign : ℝ) (hs : sign^2 = 1) :
      (2*x t - 1 + sign*v t) * exp (-(2*sign)*t) = 2*x 0 - 1 + sign*v 0 := by
    let F := fun u => (2*x u - 1 + sign*v u) * exp (-(2*sign)*u)
    have hF (u : ℝ) (hu : u ∈ U) : HasDerivAt F 0 u := by
      have h := ((((hx u hu).const_mul 2).sub_const 1).add ((hv u hu).const_mul sign)).mul
        (((hasDerivAt_id u).const_mul (-(2*sign))).exp)
      convert h using 1
      · rfl
      · simp only [id_eq, Pi.add_apply]
        linear_combination (2 * v u * exp (-(2*sign)*u)) * hs
    simpa [F] using ho.is_const_of_deriv_eq_zero hc
      (fun u hu => (hF u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hF u hu).deriv) ht h0
  have hp := invariant 1 (by norm_num)
  have hm := invariant (-1) (by norm_num)
  norm_num at hp hm
  rw [← neg_mul] at hp
  have hinv : exp (-2*t) * exp (2*t) = 1 := by rw [← exp_add]; ring_nf; simp
  dsimp [radiusSq, speed]
  constructor
  · linear_combination (exp (2*t)/4)*hp + (exp (-2*t)/4)*hm -
      (x t - 1/2)*hinv
  · linear_combination (exp (2*t)/2)*hp - (exp (-2*t)/2)*hm - v t*hinv

private lemma speed_scaled (A B t : ℝ) :
    speed A B t * exp (2*t) = 2*(A*exp (4*t) - B) := by
  have h1 : exp (-2*t) * exp (2*t) = 1 := by rw [← exp_add]; ring_nf; simp
  have h2 : exp (2*t) * exp (2*t) = exp (4*t) := by rw [← exp_add]; congr 1; ring
  unfold speed
  linear_combination 2*A*h2 - 2*B*h1

/-- Start at x₀ > 1/2 with negative squared-radius velocity satisfying the
constraint. Below threshold there is a finite future time with positive radius,
zero velocity, strict contraction before and expansion after. At and above
threshold the continued squared radius never has a stationary point. -/
theorem contracting_bounce {x₀ v₀ k : ℝ} (hx : 1/2 < x₀) (hv : v₀ < 0)
    (he : v₀^2 = 4*(x₀^2-x₀+k)) :
    let A := (2*x₀ - 1 + v₀)/4
    let B := (2*x₀ - 1 - v₀)/4
    (k < 1/4 ↔ ∃ T : ℝ, 0 < T ∧ (∀ t, 0 < radiusSq A B t) ∧
      speed A B T = 0 ∧ (∀ t < T, speed A B t < 0) ∧ (∀ t > T, 0 < speed A B t)) ∧
    (1/4 ≤ k → ∀ t, speed A B t < 0) := by
  let A := (2*x₀ - 1 + v₀)/4
  let B := (2*x₀ - 1 - v₀)/4
  have hB : 0 < B := by dsimp [B]; linarith
  have hAB : A < B := by dsimp [A,B]; linarith
  have hprod : 16*A*B = 1-4*k := by dsimp [A,B]; nlinarith
  have fall (hk : 1/4 ≤ k) (t : ℝ) : speed A B t < 0 := by
    have hA : A ≤ 0 := by by_contra! ha; nlinarith [mul_pos ha hB]
    have hs := speed_scaled A B t
    by_contra! hn
    have := mul_nonneg hn (exp_pos (2*t)).le
    linarith [mul_nonpos_of_nonpos_of_nonneg hA (exp_pos (4*t)).le]
  refine ⟨⟨?_, ?_⟩, fall⟩
  · intro hk
    have hA : 0 < A := by by_contra! ha; nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hB.le]
    let T := log (B/A) / 4
    have hT : 0 < T := div_pos (log_pos ((one_lt_div hA).mpr hAB)) (by norm_num)
    have hturn : A*exp (4*T) = B := by
      rw [show 4*T = log (B/A) by dsimp [T]; ring, exp_log (div_pos hB hA)]
      field_simp
    refine ⟨T, hT, fun t => by dsimp [radiusSq]; positivity, ?_, ?_, ?_⟩
    · apply (mul_eq_zero_iff_right (exp_pos (2*T)).ne').mp
      rw [speed_scaled, hturn]; ring
    · intro t ht
      change speed A B t < 0
      by_contra! hn
      have hh := mul_nonneg hn (exp_pos (2*t)).le
      rw [speed_scaled] at hh
      have h := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (show 4*t < 4*T by linarith)) hA
      linarith
    · intro t ht
      change 0 < speed A B t
      apply (mul_pos_iff_of_pos_right (exp_pos (2*t))).mp
      rw [speed_scaled]
      have h := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (show 4*T < 4*t by linarith)) hA
      linarith
  · rintro ⟨T, _, _, hz, _⟩
    by_contra! hk
    exact (fall hk T).ne hz

#print axioms square_evolution
#print axioms explicit_evolution
#print axioms radius_evolution
#print axioms solution_on_interval
#print axioms contracting_bounce
end
end DeSitter.Bounce
