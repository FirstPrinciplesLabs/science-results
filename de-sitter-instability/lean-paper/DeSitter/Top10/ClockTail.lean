import DeSitter.Merge.ClockCheck
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology FourierTransform RealInnerProductSpace
namespace DeSitter.Top10
noncomputable section

/-- Local absolute continuity, including the endpoint representative. -/
def HalfAC (f : ℝ → ℝ) := ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval f 0 R
def HalfDeriv (f p : ℝ → ℝ) := ∀ᵐ x : ℝ, 0 < x → HasDerivAt f (p x) x

private theorem finiteFTC {f p : ℝ → ℝ} (hf : HalfAC f) (hp : HalfDeriv f p)
    {R : ℝ} (hR : 0 ≤ R) : ∫ x in (0:ℝ)..R, p x = f R-f 0 := by
  rw [← (hf R hR).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hp] with x hx hmem
  rw [uIoc_of_le hR] at hmem
  exact (hx hmem.1).deriv.symm

/-- The boundary at infinity vanishes by integrability of the AC representative
and its derivative. Only almost-everywhere derivatives are required. -/
private theorem halfFTC {f p : ℝ → ℝ} (hf : HalfAC f) (hp : HalfDeriv f p)
    (hi : IntegrableOn f (Ioi 0)) (hpi : IntegrableOn p (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), p x) = -f 0 := by
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hpi tendsto_id).add_const (f 0)
  have h : Tendsto f atTop (𝓝 ((∫ x in Ioi (0:ℝ), p x)+f 0)) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    simp only [id_eq]
    rw [finiteFTC hf hp hR]; abel
  have ht : IntegrableAtFilter f atTop := ⟨Ioi 0,Ioi_mem_atTop _,hi⟩
  have hz := ht.eq_zero_of_tendsto (by
    intro S hS
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hS
    rw [← top_le_iff,← volume_Ici (a := b)]
    exact measure_mono hb) h
  linarith

private theorem halfCos_RL {q : ℝ → ℝ} (hq : IntegrableOn q (Ioi 0)) :
    Tendsto (fun s : ℝ => ∫ x in Ioi (0:ℝ), q x*cos (s*x)) atTop (𝓝 0) := by
  let F := (Ioi (0:ℝ)).indicator (fun x => (q x:ℂ))
  have hfi : Integrable F := (integrable_indicator_iff measurableSet_Ioi).mpr
    (Complex.ofRealCLM.integrable_comp hq)
  have hfreq : Tendsto (fun s : ℝ => s/(2*π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_mul_const (inv_pos.mpr (show 0 < 2*π by positivity))).mono_right
      atTop_le_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact F).comp hfreq
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  apply hr.congr
  intro s
  change (∫ x : ℝ, 𝐞 (-(x*(s/(2*π)))) • F x).re = _
  have hint : Integrable (fun x : ℝ => 𝐞 (-(x*(s/(2*π)))) • F x) := by
    apply Integrable.mono' hfi.norm
    · exact (by fun_prop : Continuous (fun x : ℝ => 𝐞 (-(x*(s/(2*π)))))).aestronglyMeasurable.smul hfi.aestronglyMeasurable
    · filter_upwards with x
      simp
  change RCLike.re (∫ x : ℝ, 𝐞 (-(x*(s/(2*π)))) • F x) = _
  rw [← integral_re hint,← MeasureTheory.integral_indicator measurableSet_Ioi]
  apply MeasureTheory.integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · simp only [F,Set.indicator_of_mem hx,Circle.smul_def,Real.fourierChar_apply,
      smul_eq_mul,RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
    rw [show 2*π*-(x*(s/(2*π))) = -(s*x) by field_simp,cos_neg,mul_comm]
  · simp [F,hx]

/-- W²,¹ on the positive half-line in its one-dimensional AC representative. -/
structure HalfW21 (g p q : ℝ → ℝ) : Prop where
  ac : HalfAC g
  ac' : HalfAC p
  first : HalfDeriv g p
  second : HalfDeriv p q
  int0 : IntegrableOn g (Ioi 0)
  int1 : IntegrableOn p (Ioi 0)
  int2 : IntegrableOn q (Ioi 0)

theorem sobolev_cosine_tail {g p q : ℝ → ℝ} (h : HalfW21 g p q) :
    Tendsto (fun s : ℝ => s^2*(∫ x in Ioi (0:ℝ), g x*cos (s*x))) (cocompact ℝ) (𝓝 (-p 0)) := by
  have exactIBP (s : ℝ) : s^2*(∫ x in Ioi (0:ℝ), g x*cos (s*x)) =
      -p 0 - ∫ x in Ioi (0:ℝ), q x*cos (s*x) := by
    let sn := fun x : ℝ => sin (s*x)
    let cs := fun x : ℝ => cos (s*x)
    have intSin {v : ℝ → ℝ} (hv : IntegrableOn v (Ioi (0:ℝ)) volume) :
        IntegrableOn (fun x => v x*sn x) (Ioi 0) volume :=
      Integrable.mul_bdd (μ := volume.restrict (Ioi 0)) hv (show Continuous sn by dsimp [sn]; fun_prop).aestronglyMeasurable (ae_of_all _ fun x => (show ‖sn x‖ ≤ 1 from abs_sin_le_one _))
    have intCos {v : ℝ → ℝ} (hv : IntegrableOn v (Ioi (0:ℝ)) volume) :
        IntegrableOn (fun x => v x*cs x) (Ioi 0) volume :=
      Integrable.mul_bdd (μ := volume.restrict (Ioi 0)) hv (show Continuous cs by dsimp [cs]; fun_prop).aestronglyMeasurable (ae_of_all _ fun x => (show ‖cs x‖ ≤ 1 from abs_cos_le_one _))
    have b1 := @halfFTC (fun x => g x*sn x) (fun x => p x*sn x+s*(g x*cs x))
      (fun R hR => (h.ac R hR).mul (show ContDiff ℝ 1 sn by fun_prop).contDiffOn.absolutelyContinuousOnInterval)
      (by
        filter_upwards [h.first] with x hx hx'
        convert (hx hx').mul (((hasDerivAt_id x).const_mul s).sin) using 1 <;> first | rfl | simp [sn,cs]; ring)
      (intSin h.int0) ((intSin h.int1).add ((intCos h.int0).const_mul s))
    have b2 := @halfFTC (fun x => p x*cs x) (fun x => q x*cs x+(-s)*(p x*sn x))
      (fun R hR => (h.ac' R hR).mul (show ContDiff ℝ 1 cs by fun_prop).contDiffOn.absolutelyContinuousOnInterval)
      (by
        filter_upwards [h.second] with x hx hx'
        convert (hx hx').mul (((hasDerivAt_id x).const_mul s).cos) using 1 <;> first | rfl | simp [sn,cs]; ring)
      (intCos h.int1) ((intCos h.int2).add ((intSin h.int1).const_mul (-s)))
    rw [MeasureTheory.integral_add (intSin h.int1) ((intCos h.int0).const_mul s),MeasureTheory.integral_const_mul] at b1
    rw [MeasureTheory.integral_add (intCos h.int2) ((intSin h.int1).const_mul (-s)),MeasureTheory.integral_const_mul] at b2
    simp only [sn,cs,mul_zero,sin_zero,cos_zero,mul_one,neg_zero] at b1 b2
    linear_combination s*b1+b2
  have hplus : Tendsto (fun s : ℝ => s^2*(∫ x in Ioi (0:ℝ), g x*cos (s*x))) atTop (𝓝 (-p 0)) := by
    simpa only [exactIBP,sub_zero] using (halfCos_RL h.int2).const_sub (-p 0)
  rw [cocompact_eq_atBot_atTop]
  refine tendsto_sup.mpr ⟨?_,hplus⟩
  simpa [Function.comp_def,neg_mul] using hplus.comp (tendsto_neg_atBot_atTop (G := ℝ))

def operationFold (w S : ℝ → ℝ) (x : ℝ) :=
  2*((∫ q in Ioi x, w q)*S x+S (-x))

private theorem right_primitive {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hc : ContinuousWithinAt f (Ioi 0) 0) :
    HasDerivWithinAt (fun x => ∫ q in (0:ℝ)..x, f q) (f 0) (Ici 0) 0 :=
  integral_hasDerivWithinAt_right (by simp)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable self_mem_nhdsWithin) hc

private theorem trace_deriv {g p q : ℝ → ℝ} (h : HalfW21 g p q) :
    HasDerivWithinAt g (p 0) (Ici 0) 0 := by
  have hc := (h.ac' 1 zero_le_one).continuousOn (x := 0) (by simp)
  rw [uIcc_of_le zero_le_one] at hc
  change Tendsto p (𝓝[Icc 0 1] 0) (𝓝 (p 0)) at hc
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hc
  have hp := right_primitive h.int1 (continuousWithinAt_Ioi_iff_Ici.mpr hc)
  apply (hp.const_add (g 0)).congr_of_mem _ (by simp)
  intro x hx
  rw [finiteFTC h.ac h.first hx]; abel

/-- The projected-operation result with the physical survival integral.
Only one-sided continuity of the density at the endpoint is used. -/
theorem projected_operation_tail {w S p q : ℝ → ℝ} {slope : ℝ}
    (hi : IntegrableOn w (Ioi 0)) (hn : ∫ x in Ioi (0:ℝ), w x = 1)
    (hw : ContinuousWithinAt w (Ioi 0) 0) (hS : HasDerivAt S slope 0)
    (h : HalfW21 (operationFold w S) p q) :
    Tendsto (fun s : ℝ => s^2*(∫ x in Ioi (0:ℝ), operationFold w S x*cos (s*x)))
      (cocompact ℝ) (𝓝 (2*w 0*S 0)) := by
  let w₀ := fun _ : ℝ => w 0
  have hc : Continuous w₀ := continuous_const
  have hproto := (DeSitter.Merge.operation_endpoint hc hS).hasDerivWithinAt (s := Ici 0)
  have hu : HasDerivWithinAt (DeSitter.Merge.survivor w) (-w 0) (Ici 0) 0 :=
    (right_primitive hi hw).const_sub 1
  have hu₀ : HasDerivAt (DeSitter.Merge.survivor w₀) (-w 0) 0 :=
    (integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub 1
  have corr := (((hu.sub hu₀.hasDerivWithinAt).mul hS.hasDerivWithinAt).const_mul 2)
  have hd : HasDerivWithinAt (operationFold w S) (-2*w 0*S 0) (Ici 0) 0 := by
    have hh := hproto.add corr
    have hz : DeSitter.Merge.survivor w 0 = DeSitter.Merge.survivor w₀ 0 := by simp [DeSitter.Merge.survivor]
    simp only [Pi.sub_apply,hz,sub_self,zero_mul,add_zero,mul_zero,w₀] at hh
    apply hh.congr_of_mem _ (by simp)
    intro x hx
    have htail := integral_Ioi_sub_Ioi hi hx
    rw [hn] at htail
    simp [operationFold,DeSitter.Merge.survivor,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    linear_combination 2*S x * (-htail)
  have he := (trace_deriv h).derivWithin (uniqueDiffOn_Ici _ _ (by simp))
  have he' := hd.derivWithin (uniqueDiffOn_Ici _ _ (by simp))
  convert sobolev_cosine_tail h using 2
  linarith

#print axioms projected_operation_tail
#print axioms sobolev_cosine_tail
end
end DeSitter.Top10
