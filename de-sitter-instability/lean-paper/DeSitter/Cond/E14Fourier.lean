import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped SchwartzMap TemperedDistribution Topology ContDiff
noncomputable section
namespace DeSitter.Cond.E14

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L²" => Lp H 2 (volume : Measure ℝ)

/-- Membership of (f,d) in the H¹ weak-derivative graph, in distributions. -/
def WeakDerivative (f d : L²) : Prop :=
  ∂_{(1 : ℝ)} (f : 𝓢'(ℝ, H)) = (d : 𝓢'(ℝ, H))

/-- Identification of the actual frequency multiplier for any Hilbert-valued
H¹ packet. Mathlib's Fourier frequency is ν and angular frequency is 2πν. -/
theorem fourier_weak_derivative (f d : L²) (hd : WeakDerivative f d) :
    ∀ᵐ ν : ℝ, (𝓕 d) ν = (2 * Real.pi * Complex.I * (ν : ℂ)) • (𝓕 f) ν := by
  have h := TemperedDistribution.fourier_lineDerivOp_eq (f : 𝓢'(ℝ,H)) (1:ℝ)
  rw [show ∂_{(1 : ℝ)} (f : 𝓢'(ℝ,H)) = (d : 𝓢'(ℝ,H)) from hd,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at h
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 d)).locallyIntegrable (by norm_num))
  · exact LocallyIntegrable.continuous_smul (by fun_prop) ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num))
  intro g hg hs
  let test : 𝓢(ℝ, ℂ) := (hs.comp_left (show ((0:ℝ):ℂ) = 0 by rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have heq := congrArg (fun t : 𝓢'(ℝ,H) => t test) h
  have ht : (fun x : ℝ => ((inner ℝ x 1 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  change (Lp.toTemperedDistribution (𝓕 d)) test = (2 * Real.pi * Complex.I) •
    (Lp.toTemperedDistribution (𝓕 f)) (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => ((inner ℝ x 1 : ℝ):ℂ)) test) at heq
  simp only [Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply_apply ht] at heq
  convert heq using 1
  · apply integral_congr_ae
    exact .of_forall fun x => (Complex.coe_smul (g x) _).symm
  · rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    change g x • ((2 * Real.pi * Complex.I * (x : ℂ)) • (𝓕 f) x) =
      (2 * Real.pi * Complex.I) • ((((inner ℝ x 1:ℝ):ℂ) * (g x : ℂ)) • (𝓕 f) x)
    simp only [← Complex.coe_smul (g x), smul_smul, Real.inner_apply, mul_one]
    congr 1
    ring

/-- The boundary contribution of an L¹ absolutely continuous scalar primitive
vanishes on the full line if its derivative is also L¹. -/
private theorem full_line_derivative {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t, HasDerivAt u (v t) t) : (∫ t, v t) = 0 := by
  have interval (a b : ℝ) : (∫ t in a..b, v t) = u b - u a := by
    rw [← (hac a b).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t ht using fun _ => ht.deriv.symm
  have pos : Tendsto u atTop (𝓝 ((∫ t in Set.Ioi 0, v t) + u 0)) := by
    apply ((intervalIntegral_tendsto_integral_Ioi 0 hv.integrableOn tendsto_id).add_const (u 0)).congr
    intro t; simp [interval]
  have neg : Tendsto u atBot (𝓝 (u 0 - ∫ t in Set.Iic 0, v t)) := by
    apply ((intervalIntegral_tendsto_integral_Iic 0 hv.integrableOn tendsto_id).const_sub (u 0)).congr
    intro t; simp [interval]
  have hp := (hu.integrableAtFilter atTop).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb) pos
  have hn := (hu.integrableAtFilter atBot).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b,hb⟩ := mem_atBot_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Iic (a := b)]
    exact measure_mono hb) neg
  rw [← integral_add_compl (s := Set.Iic 0) measurableSet_Iic hv]
  simp only [Set.compl_Iic]
  linarith

/-- A locally absolutely continuous representative with an L² derivative
has that same weak derivative, including for Hilbert-valued packets. -/
theorem weakDerivative_of_locallyAC (f d : L²) (v : ℝ → H) (rep : v =ᵐ[volume] f)
    (ac : ∀ a b, AbsolutelyContinuousOnInterval v a b)
    (hd : ∀ᵐ x, HasDerivAt v (d x) x) : WeakDerivative f d := by
  unfold WeakDerivative
  ext1 ψ
  let δ := ∂_{(1:ℝ)} ψ
  have dψ (t : ℝ) : HasDerivAt (fun x => ψ x) (δ t) t := by
    simpa [δ, SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using
      (ψ.differentiable t).hasDerivAt
  have pair (test : 𝓢(ℝ,ℂ)) (m : L²) : Integrable (fun x => test x • m x) := by
    exact memLp_one_iff_integrable.mp ((test.memLp 2 volume).smul (Lp.memLp m))
  let G := fun t => δ t • f t + ψ t • d t
  have iG : Integrable G := (pair δ f).add (pair ψ d)
  have z : (∫ t, G t) = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    rw [← L.integral_comp_comm iG]
    refine full_line_derivative (u := fun t => L (ψ t • v t)) ?_ (L.integrable_comp iG) ?_ ?_
    · exact (L.integrable_comp (pair ψ f)).congr (rep.symm.mono fun t ht => by simp [ht])
    · intro a b
      exact L.lipschitzWith.comp_absolutelyContinuousOnInterval
        ((ψ.smooth 1).contDiffOn.absolutelyContinuousOnInterval.smul (ac a b))
    · filter_upwards [hd, rep] with x hx hr
      have h := L.hasFDerivAt.comp_hasDerivAt x ((dψ x).smul hx)
      simpa [G, hr, add_comm, Function.comp_def] using h
  unfold G at z
  rw [integral_add (pair δ f) (pair ψ d), add_eq_zero_iff_eq_neg] at z
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, neg_smul, integral_neg]
  exact neg_eq_iff_eq_neg.mpr z

#print axioms weakDerivative_of_locallyAC
#print axioms fourier_weak_derivative
end DeSitter.Cond.E14
