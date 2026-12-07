import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter MeasureTheory Set Complex
open scoped Topology

noncomputable section
namespace DeSitter.Cond.E14

private theorem phase_angle_AC (η η' : ℝ → ℝ)
    (heta : ∀ t, HasDerivAt η (η' t) t) (positive : ∀ t, 0 < η' t) (a b : ℝ) :
    AbsolutelyContinuousOnInterval η a b := by
  have mono : Monotone η :=
    (strictMono_of_deriv_pos fun t => by rw [(heta t).deriv]; exact positive t).monotone
  have hint (x : ℝ) : IntervalIntegrable η' volume a x := by
    have hd : deriv η = η' := funext fun t => (heta t).deriv
    rw [← hd]
    exact (mono.monotoneOn _).intervalIntegrable_deriv
  have hprim := (hint b).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => η a) a b :=
    (LipschitzWith.const (η a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.add hprim).congr
  intro t _
  change η a + (∫ u in a..t, η' u) = η t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => heta u) (hint t)]
  abel

private theorem cis_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*I)) (Complex.exp ((t:ℂ)*I)*I) t := by
  simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).cexp)

private theorem cis_lipschitz : LipschitzWith 1 (fun s : ℝ => Complex.exp ((s:ℂ)*I)) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (cis_derivative t).differentiableAt)
  intro t
  rw [(cis_derivative t).deriv, nnnorm_mul]
  simp

/-- For a locally AC H¹ representative h and an everywhere differentiable
increasing phase η with η′>0, modulation preserves local absolute continuity
and has the stated a.e. derivative. No continuity or bound on η′ is needed.
L² assumptions on d and η′h concern global integrability, downstream. -/
theorem modulated_AC_derivative
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H] (h d : ℝ → H) (η η' : ℝ → ℝ) (c : ℝ)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval h a b)
    (dh : ∀ᵐ t, HasDerivAt h (d t) t)
    (heta : ∀ t, HasDerivAt η (η' t) t) (positive : ∀ t, 0 < η' t) :
    (∀ a b, AbsolutelyContinuousOnInterval
      (fun t => Complex.exp (((c*η t:ℝ):ℂ)*I) • h t) a b) ∧
    ∀ᵐ t, HasDerivAt (fun u => Complex.exp (((c*η u:ℝ):ℂ)*I) • h u)
      (Complex.exp (((c*η t:ℝ):ℂ)*I) • (d t + (((c*η' t:ℝ):ℂ)*I) • h t)) t := by
  constructor
  · intro a b
    exact (cis_lipschitz.comp_absolutelyContinuousOnInterval
      ((phase_angle_AC η η' heta positive a b).const_mul c)).smul (hac a b)
  · filter_upwards [dh] with t ht
    have hp := (((heta t).const_mul c).ofReal_comp.mul_const I).cexp
    convert (hp.smul ht) using 1
    simp [smul_add, smul_smul]

#print axioms modulated_AC_derivative
end DeSitter.Cond.E14
