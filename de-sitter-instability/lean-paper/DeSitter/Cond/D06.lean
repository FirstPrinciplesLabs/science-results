import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter Real MeasureTheory
open scoped Topology

namespace Cond.D06

private theorem scaledExp (a b : ℝ) (ha : 0 < a) (hb : b < a) :
    Tendsto (fun t => exp (-a*t) * ∫ u in (0:ℝ)..t, exp (b*u)) atTop (𝓝 0) := by
  have decay (c : ℝ) (hc : c < 0) :
      Tendsto (fun t => exp (c*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
  by_cases h : b = 0
  · subst b
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) a ha)
    simpa [mul_comm] using hlim
  · have hlim := ((decay (b-a) (by linarith)).sub (decay (-a) (by linarith))).div_const b
    simp only [sub_zero, zero_div] at hlim
    refine hlim.congr (fun t => ?_)
    rw [intervalIntegral.integral_comp_mul_left _ h, integral_exp]
    simp only [mul_zero, exp_zero, smul_eq_mul]
    rw [show (b-a)*t = -a*t + b*t by ring, exp_add]
    ring

/-- The printed white-noise isometry for the zero-initial-data response is
the assumed physical input. A resonance at r₊ + r₋ = 0 is included. -/
theorem variance_limit (p m M D : ℝ) (hp : 0 < p) (hm : m < 0)
    (position velocity variance : ℝ → ℝ) (_x0 : position 0 = 0) (_v0 : velocity 0 = 0)
    (isometry : ∀ t ≥ 0, variance t =
      2*D * ∫ u in 0..t, ((exp (p*u)-exp (m*u))/(M*(p-m)))^2) :
    Tendsto (fun t => exp (-(2*p)*t) * variance t) atTop
      (𝓝 (D / (M^2*(p-m)^2*p))) := by
  have h2 : 0 < 2*p := by positivity
  have main : Tendsto (fun t => exp (-(2*p)*t) * ∫ u in (0:ℝ)..t, exp ((2*p)*u))
      atTop (𝓝 (1/(2*p))) := by
    have dec := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h2))
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub dec |>.div_const (2*p)
    simp only [sub_zero] at h
    refine h.congr (fun t => ?_)
    rw [intervalIntegral.integral_comp_mul_left _ h2.ne', integral_exp]
    simp only [mul_zero, exp_zero, smul_eq_mul, Function.comp_apply, id_eq]
    have hh : exp (-(2*p)*t) * exp ((2*p)*t) = 1 := by rw [← exp_add]; ring_nf; simp
    linear_combination -(2*p)⁻¹ * hh
  have cross := scaledExp (2*p) (p+m) h2 (by linarith)
  have small := scaledExp (2*p) (2*m) h2 (by linarith)
  have lim := (((main.sub (cross.const_mul 2)).add small).div_const ((M*(p-m))^2)).const_mul (2*D)
  simp only [mul_zero, sub_zero, add_zero] at lim
  convert lim.congr' ?_ using 1
  · congr 1
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [isometry t ht]
  have hx (u:ℝ) :
      ((exp (p*u)-exp (m*u))/(M*(p-m)))^2 =
      (exp ((2*p)*u)-2*exp ((p+m)*u)+exp ((2*m)*u))/(M*(p-m))^2 := by
    rw [show 2*p*u = p*u+p*u by ring, show 2*m*u = m*u+m*u by ring,
      show (p+m)*u=p*u+m*u by ring, exp_add, exp_add, exp_add, div_pow]; ring
  simp_rw [hx]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

#print axioms variance_limit
end Cond.D06
