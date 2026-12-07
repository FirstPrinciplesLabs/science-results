import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial Filter
open scoped Polynomial Topology
namespace DeSitter.Cond.H13
noncomputable section

/-- Bonnet's three-term recurrence in factorial normalization. -/
def bonnet : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => (2*(n:ℝ[X])+3) * X * bonnet (n+1) - ((n:ℝ[X])+1)^2 * bonnet n

/-- Ordinary Legendre polynomials, with P₀=1, P₁=X. -/
def legendre (n : ℕ) := C ((n.factorial : ℝ)⁻¹) * bonnet n

private theorem fac_cancel (k : ℕ) : (C ((k.factorial : ℝ)⁻¹) : ℝ[X]) * k.factorial = 1 := by
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  simpa only [map_mul, map_natCast, map_one] using congrArg (C : ℝ →+* ℝ[X]) (inv_mul_cancel₀ h)

theorem bonnet_recurrence (n : ℕ) :
    ((n:ℝ[X])+2) * legendre (n+2) =
    (2*(n:ℝ[X])+3)*X*legendre (n+1) - ((n:ℝ[X])+1)*legendre n := by
  apply mul_left_cancel₀ (show ((n+1).factorial : ℝ[X]) ≠ 0 by exact_mod_cast (Nat.factorial_ne_zero _))
  dsimp only [legendre]
  have hscale : ((n+1).factorial : ℝ[X]) * ((n:ℝ[X])+2) = (n+2).factorial := by
    rw [Nat.factorial_succ (n+1)]; push_cast; ring
  have hs : ((n+1).factorial : ℝ[X]) = ((n:ℝ[X])+1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc
    _ = (C (((n+2).factorial : ℝ)⁻¹) * (n+2).factorial) * bonnet (n+2) := by rw [← hscale]; ring
    _ = bonnet (n+2) := by rw [fac_cancel, one_mul]
    _ = _ := by
      rw [bonnet]
      linear_combination -(2*(n:ℝ[X])+3)*X*bonnet (n+1) * fac_cancel (n+1) +
        ((n:ℝ[X])+1)*bonnet n * C ((n.factorial:ℝ)⁻¹) * hs + ((n:ℝ[X])+1)^2*bonnet n * fac_cancel n

private theorem ladder (n : ℕ) :
    bonnet (n+1) = ((n:ℝ[X])+1)*X*bonnet n + (X^2-1)*(bonnet n).derivative ∧
    (bonnet (n+1)).derivative = ((n:ℝ[X])+1)^2*bonnet n + ((n:ℝ[X])+1)*X*(bonnet n).derivative := by
  induction n with
  | zero => simp [bonnet]
  | succ n ih =>
    obtain ⟨hr, hd⟩ := ih
    constructor
    · change (2*(n:ℝ[X])+3)*X*bonnet (n+1) - ((n:ℝ[X])+1)^2*bonnet n = _
      rw [hd]
      push_cast
      linear_combination ((n:ℝ[X])+1)*X * hr
    · change ((2*(n:ℝ[X])+3)*X*bonnet (n+1) - ((n:ℝ[X])+1)^2*bonnet n).derivative = _
      simp only [map_sub, derivative_mul, map_add, derivative_natCast, derivative_ofNat,
        derivative_X, derivative_one, derivative_pow, zero_mul, zero_add, mul_one, mul_zero, add_zero,
        Nat.cast_succ]
      rw [hd]
      linear_combination -((n:ℝ[X])+1)^2 * hr

/-- Physical input is the zero-frequency specialization of the outgoing
Darboux recurrence. No Legendre identity is assumed. -/
theorem outgoing_legendre (p : ℕ → ℝ[X]) (initial : p 0 = 1)
    (darboux : ∀ n : ℕ, p (n+1) = ((n:ℝ[X])+1)*X*p n + (X^2-1)*(p n).derivative)
    (n : ℕ) : p n = (n.factorial : ℝ[X]) * legendre n := by
  have eqn : ∀ k, p k = bonnet k := by
    intro k
    induction k with
    | zero => exact initial
    | succ k ih => rw [darboux, ih, ← (ladder k).1]
  rw [eqn, legendre, ← mul_assoc, mul_comm (n.factorial : ℝ[X]), fac_cancel, one_mul]

private def lead (n : ℕ) : ℝ := (2*n).factorial / (2^n * n.factorial)

private theorem lead_pos (n : ℕ) : 0 < lead n := by unfold lead; positivity

private theorem lead_succ (n : ℕ) : lead (n+1) = (2*n+1) * lead n := by
  unfold lead
  rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
  push_cast
  field_simp
  ring

private theorem scaled_limit (n : ℕ) :
    Tendsto (fun h : ℝ => h^n * (bonnet n).eval h⁻¹) (𝓝[>] 0) (𝓝 (lead n)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [bonnet, lead]
  | one =>
    have hone : lead 1 = 1 := by norm_num [lead, Nat.factorial]
    rw [hone]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1)).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [bonnet, ne_of_gt (show 0 < h from hh)]
  | more n ih ih' =>
    have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have lim := (ih'.const_mul (2*(n:ℝ)+3)).sub (((hz.pow 2).mul ih).const_mul (((n:ℝ)+1)^2))
    have target : lead (n+2) = (2*(n:ℝ)+3)*lead (n+1) := by rw [lead_succ (n+1)]; push_cast; ring
    rw [target]
    apply (by simpa using lim : Tendsto _ _ (𝓝 ((2*(n:ℝ)+3)*lead (n+1)))).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := ne_of_gt (show 0 < h from hh)
    simp only [bonnet, eval_sub, eval_mul, eval_pow, eval_add, eval_natCast,
      eval_ofNat, eval_X, eval_one, pow_succ]
    field_simp

/-- For each fixed multipole, Γ/h^(2ℓ) has the explicit factorial limit
along the physical positive side of h=0. -/
theorem transmission (p : ℕ → ℝ[X]) (initial : p 0 = 1)
    (darboux : ∀ n : ℕ, p (n+1) = ((n:ℝ[X])+1)*X*p n + (X^2-1)*(p n).derivative)
    (Γ : ℕ → ℝ → ℝ) (flux : ∀ n h, 0 < h → h < 1 →
      Γ n h = (n.factorial:ℝ)^2 / ((p n).eval h⁻¹)^2) (n : ℕ) :
    (∀ h, 0 < h → h < 1 → Γ n h = (((legendre n).eval h⁻¹)^2)⁻¹) ∧
    Tendsto (fun h => Γ n h / h^(2*n)) (𝓝[>] 0)
      (𝓝 (((2:ℝ)^n * (n.factorial:ℝ)^2 / (2*n).factorial)^2)) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · intro h hh h1
    rw [flux n h hh h1, outgoing_legendre p initial darboux, eval_mul, eval_natCast, mul_pow]
    field_simp
  · have eql : p n = bonnet n := by
      rw [outgoing_legendre p initial darboux, legendre, ← mul_assoc, mul_comm (n.factorial : ℝ[X]), fac_cancel, one_mul]
    have lim := (tendsto_const_nhds (x := (n.factorial:ℝ)^2)).div ((scaled_limit n).pow 2)
      (pow_ne_zero 2 (lead_pos n).ne')
    have coeff : (n.factorial:ℝ)^2 / lead n^2 =
        ((2:ℝ)^n * (n.factorial:ℝ)^2 / (2*n).factorial)^2 := by
      unfold lead; field_simp
    rw [← coeff]
    apply (lim : Tendsto (fun h : ℝ => (n.factorial:ℝ)^2 /
      (h^n * (bonnet n).eval h⁻¹)^2) _ _).congr'
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 from
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num)))] with h hh h1
    simp only [Pi.div_apply]
    rw [flux n h hh h1, eql, mul_pow, mul_comm 2 n, pow_mul, div_div, mul_comm ((bonnet n).eval h⁻¹ ^ 2)]

#print axioms bonnet_recurrence
#print axioms outgoing_legendre
#print axioms transmission
end
end DeSitter.Cond.H13
