import DeSitter.M2.ResonanceDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Real Filter Set
open scoped Topology
namespace DeSitter.M2
noncomputable section

def fiberMass (ρ : ℝ → ℝ) (w : ℝ) := ∫ x in (0:ℝ)..w, ρ x
def clockFiber (ρ : ℝ → ℝ) (a w : ℝ) :=
  ∫ x in (0:ℝ)..w, ρ x * (√(2*a)*exp (-a*(w-x)))
def selectedWeight (ρ : ℝ → ℝ) (a w : ℝ) := clockFiber ρ a w^2 / fiberMass ρ w^3
def selectionMass (ρ : ℝ → ℝ) (a : ℝ) :=
  ∫ w in Ioi 0, clockFiber ρ a w^2/fiberMass ρ w
def selectedReturn (ρ : ℝ → ℝ) (a t : ℝ) :=
  (∫ w in Ioi 0, selectedWeight ρ a w * ‖fiberAmplitude (fun x => (ρ x : ℂ)) w t‖^2) /
    selectionMass ρ a

private lemma cont_clockFiber {ρ : ℝ → ℝ} (hc : Continuous ρ) (a : ℝ) :
    Continuous (clockFiber ρ a) := by
  have e (w : ℝ) : clockFiber ρ a w =
      (√(2*a)*exp (-a*w))*(∫ x in (0:ℝ)..w, ρ x*exp (a*x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show -a*(w-x) = -a*w+a*x by ring,exp_add]; ring
  simp_rw [funext e]
  apply Continuous.mul (by fun_prop)
  exact intervalIntegral.continuous_primitive ((show Continuous (fun x : ℝ => ρ x*exp (a*x)) by fun_prop).intervalIntegrable) 0

private lemma resonance_mass_lower {Z Λ E₀ γ : ℝ} (hZ : 0 < Z) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Icc (0:ℝ) 1, c*w^2 ≤ fiberMass (resonance Z Λ E₀ γ) w := by
  let r (x : ℝ) := exp (-x/Λ)/(Z*((x-E₀)^2+γ^2))
  have den (x : ℝ) : 0 < Z*((x-E₀)^2+γ^2) := by positivity
  have cont : Continuous r := by unfold r; apply Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => (den x).ne')
  have pos (x : ℝ) : 0 < r x := div_pos (exp_pos _) (den x)
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cont.continuousOn
  refine ⟨r v/2,div_pos (pos v) two_pos,fun w hw => ?_⟩
  have e := intervalIntegral.integral_mono_on (μ := volume) hw.1
    ((continuous_const.mul continuous_id).intervalIntegrable 0 w) ((continuous_id.mul cont).intervalIntegrable 0 w)
    (f := fun x => r v*x) (g := fun x => x*r x)
    (fun x hx => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmin ⟨hx.1,hx.2.trans hw.2⟩) hx.1)
  rw [intervalIntegral.integral_const_mul,integral_id] at e
  have eq (x : ℝ) : resonance Z Λ E₀ γ x=x*r x := by dsimp [resonance,r]; ring
  unfold fiberMass; simp_rw [eq]; linarith

private lemma clockFiber_integrable {Z Λ E₀ γ a : ℝ} (hZ : 0 < Z) (hΛ : 0 < Λ)
    (hγ : 0 < γ) (ha : 0 < a) : IntegrableOn (clockFiber (resonance Z Λ E₀ γ) a) (Ioi 0) := by
  let θ := min a Λ⁻¹
  have hθ : 0 < θ := lt_min ha (inv_pos.mpr hΛ)
  let K := √(2*a)/(Z*γ^2)
  have den (x : ℝ) : 0 < Z*((x-E₀)^2+γ^2) := by positivity
  have hc : Continuous (resonance Z Λ E₀ γ) := by unfold resonance; apply Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => (den x).ne')
  have hi : IntegrableOn (fun x : ℝ => x^2*exp (-θ*x)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_moment hθ]; positivity)
  apply (hi.const_mul K).mono' (cont_clockFiber hc a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw' : 0 ≤ w := le_of_lt hw
  let f := fun x => resonance Z Λ E₀ γ x*(√(2*a)*exp (-a*(w-x)))
  have hfc : Continuous f := by unfold f; fun_prop
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by dsimp [f,resonance]; positivity
  change ‖∫ x in (0:ℝ)..w, f x‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg hw' (fun x hx => hp _ hx.1))]
  have bound (x : ℝ) (hx : x ∈ Icc 0 w) : f x ≤ K*w*exp (-θ*w) := by
    have ex : -x/Λ + -a*(w-x) ≤ -θ*w := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right a Λ⁻¹) hx.1
      have h2 := mul_le_mul_of_nonneg_right (min_le_left a Λ⁻¹) (sub_nonneg.mpr hx.2)
      dsimp [θ]; rw [div_eq_mul_inv]; nlinarith
    have d : Z*γ^2 ≤ Z*((x-E₀)^2+γ^2) := by nlinarith [mul_nonneg hZ.le (sq_nonneg (x-E₀))]
    calc
      f x = (√(2*a)*x / (Z*((x-E₀)^2+γ^2)))*exp (-x/Λ + -a*(w-x)) := by
        dsimp [f,resonance]; rw [exp_add]; ring
      _ ≤ (√(2*a)*w / (Z*γ^2))*exp (-θ*w) := by gcongr; exact hx.2
      _ = _ := by dsimp [K]; ring
  have e := intervalIntegral.integral_mono_on (μ := volume) hw' (hfc.intervalIntegrable 0 w)
    (intervalIntegrable_const (c := K*w*exp (-θ*w))) bound
  simpa [intervalIntegral.integral_const,smul_eq_mul,pow_two,mul_comm,mul_left_comm,mul_assoc] using e

/-- Both the endpoint and the scaled finite transform are bounded by twice
the variation on the fiber. -/
private lemma variation_bound {ρ p : ℝ → ℂ} (h : HalfACData ρ p) (hz : ρ 0=0)
    {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    max ‖ρ w‖ ‖Complex.I*t*fiberAmplitude ρ w t‖ ≤ 2*(∫ x in (0:ℝ)..w, ‖p x‖) := by
  let V := ∫ x in (0:ℝ)..w, ‖p x‖
  have bound s : ‖∫ x in (0:ℝ)..w, phase s x*p x‖ ≤ V := by
    simpa only [norm_mul,norm_phase,one_mul] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun x => phase s x*p x) hw)
  have e := finite_parts hw (h.ac w hw) h.deriv h.int_f h.int_p 0
  simp [phase,hz] at e
  have b₀ := bound 0
  simp [phase,e] at b₀
  have bt := finite_parts hw (h.ac w hw) h.deriv h.int_f h.int_p t
  rw [hz,sub_zero] at bt
  have e' : Complex.I*t*fiberAmplitude ρ w t =
      (∫ x in (0:ℝ)..w, phase t x*p x)-phase t w*ρ w := by
    unfold fiberAmplitude; linear_combination -bt
  rw [max_le_iff,e']
  refine ⟨by linarith [norm_nonneg (ρ w)],?_⟩
  have k := (norm_sub_le (∫ x in (0:ℝ)..w, phase t x*p x) (phase t w*ρ w)).trans
    (add_le_add_left (bound t) _)
  rw [norm_mul,norm_phase,one_mul] at k
  linarith

private lemma positive_half_integral {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ w, 0<w → 0<f w) : 0 < ∫ w in Ioi (0:ℝ), f w := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun w hw => (hp w hw).le)) hi).mpr
  have e : Function.support f ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun w hw => (hp w hw).ne')
  rw [e,Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Uniform domination on small fibers uses m≥c w². On large fibers m≥m(1)
and b²≤sqrt(2a) m b reduce the bound to an integrable clock overlap. -/
private lemma weighted_domination {b m z K c M m₁ C L w : ℝ}
    (_hw : 0 < w) (hm : 0 < m) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hK : 0 ≤ K) (hc : 0 < c) (_hM : 0 ≤ M) (hm₁ : 0 < m₁)
    (hb' : b ≤ K*m) (hC : C=K^2*(2*M)^2/c)
    (_hL : 0 ≤ L) (small : w≤1 → c*w^2 ≤ m ∧ z ≤ 2*M*w)
    (large : 1≤w → m₁ ≤ m ∧ z ≤ 2*L) :
    b^2/m^3*z^2 ≤ (if w≤1 then C else 0) + (K*(2*L)^2/m₁^2)*b := by
  have hs : b^2/m^3 ≤ K^2/m := by
    apply (div_le_div_iff₀ (pow_pos hm _) hm).mpr
    have sqb : b^2 ≤ (K*m)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right sqb hm.le]
  split_ifs with h
  · obtain ⟨lo,hi⟩ := small h
    calc
      _ ≤ (K^2/m)*(2*M*w)^2 := by gcongr
      _ = (K^2*(2*M)^2)*(w^2/m) := by ring
      _ ≤ (K^2*(2*M)^2)*(1/c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); apply (div_le_div_iff₀ hm hc).mpr; linarith
      _ ≤ _ := by rw [hC,one_div,← div_eq_mul_inv]; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨lo,hi⟩ := large (le_of_not_ge h)
    have sqb : b^2 ≤ (K*m)*b := by simpa [sq] using mul_le_mul_of_nonneg_right hb' hb
    calc
      _ ≤ ((K*m)*b/m^3)*(2*L)^2 := by gcongr
      _ = K*(2*L)^2/m^2*b := by field_simp
      _ ≤ _ := by rw [zero_add]; gcongr

theorem selected_resonance_tail {Z Λ E₀ γ a : ℝ} (hZ : 0<Z) (hΛ : 0<Λ)
    (hγ : 0<γ) (ha : 0<a) :
    let ρ := resonance Z Λ E₀ γ
    let N := selectionMass ρ a
    let A := (∫ w in Ioi 0, selectedWeight ρ a w*(ρ w)^2)/N
    0 < N ∧ 0 < A ∧
      Tendsto (fun t => t^2*selectedReturn ρ a t) atTop (𝓝 A) ∧
      Tendsto (selectedReturn ρ a) atTop (𝓝 0) := by
  let ρ := resonance Z Λ E₀ γ
  let b := clockFiber ρ a
  let m := fiberMass ρ
  let K := √(2*a)
  have hK : 0<K := by dsimp [K]; positivity
  have hc : Continuous ρ := by
    dsimp [ρ,resonance]; apply Continuous.div₀ (by fun_prop) (by fun_prop) (fun x => by positivity)
  have pos (x : ℝ) (hx : 0<x) : 0<ρ x := by dsimp [ρ,resonance]; positivity
  have nonneg (x : ℝ) (hx : 0≤x) : 0≤ρ x := by dsimp [ρ,resonance]; positivity
  have cm : Continuous m := intervalIntegral.continuous_primitive hc.intervalIntegrable 0
  have cb : Continuous b := cont_clockFiber hc a
  have mp w (hw : 0<w) : 0<m w := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable _ _) (fun x hx => pos x hx.1) hw
  have bp w (hw : 0<w) : 0<b w := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hw
    · exact (show Continuous (fun x => ρ x*(K*exp (-a*(w-x)))) by fun_prop).intervalIntegrable _ _
    · intro x hx; exact mul_pos (pos x hx.1) (mul_pos hK (exp_pos _))
  have bm w (hw : 0<w) : b w ≤ K*m w := by
    dsimp [b,m,fiberMass,clockFiber]
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hw.le
      ((show Continuous (fun x => ρ x*(K*exp (-a*(w-x)))) by fun_prop).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro x hx
    calc
      _ = (K*ρ x)*exp (-a*(w-x)) := by ring
      _ ≤ (K*ρ x)*1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le (nonneg _ hx.1)); apply exp_le_one_iff.mpr; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
      _ = _ := mul_one _
  have bi := clockFiber_integrable (E₀ := E₀) hZ hΛ hγ ha
  have ni : IntegrableOn (fun w => b w^2/m w) (Ioi 0) := by
    apply (bi.const_mul K).mono' ((cb.measurable.pow_const 2).div cm.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    change ‖b w^2/m w‖ ≤ K*b w
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (mp w hw).le)]
    apply (div_le_iff₀ (mp w hw)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (bm w hw) (bp w hw).le]
  have Npos : 0<selectionMass ρ a := positive_half_integral ni (fun w hw => div_pos (sq_pos_of_pos (bp w hw)) (mp w hw))
  obtain ⟨p,q,h,h',_⟩ := resonance_regularity (E₀ := E₀) hZ hΛ hγ
  have hz : (ρ 0:ℂ)=0 := by simp [ρ,resonance]
  obtain ⟨M,hM⟩ := (h'.ac 1 zero_le_one).exists_bound
  have hM0 : 0≤M := (norm_nonneg (p 0)).trans (hM 0 (by simp))
  let L := ∫ x in Ioi (0:ℝ), ‖p x‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let V w := ∫ x in (0:ℝ)..w, ‖p x‖
  have vs {w : ℝ} (hw : 0<w) (hw1 : w≤1) : V w ≤ M*w := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mpr
      (IntegrableOn.mono_set (t := Ioi 0) (μ := volume) h.int_p.norm Ioc_subset_Ioi_self)
    have e := intervalIntegral.integral_mono_on hw.le hi (intervalIntegrable_const (c := M))
      (fun x hx => hM x (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1,hx.2.trans hw1⟩))
    simpa [V,smul_eq_mul,mul_comm] using e
  have vl {w : ℝ} (hw : 0<w) : V w ≤ L := by
    dsimp [V,L]; rw [intervalIntegral.integral_of_le hw.le]
    apply setIntegral_mono_set h.int_p.norm (ae_of_all _ fun x => norm_nonneg _) (ae_of_all _ fun _ hx => hx.1)
  obtain ⟨c,hc',cl⟩ := resonance_mass_lower (E₀ := E₀) (Λ := Λ) hZ hγ
  have ml {w : ℝ} (hw : 1≤w) : m 1 ≤ m w := by
    dsimp [m,fiberMass]; rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le (by linarith : 0≤w)]
    apply setIntegral_mono_set (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => nonneg x hx.1.le)
      (ae_of_all _ fun _ hx => ⟨hx.1,hx.2.trans hw⟩)
  let C := K^2*(2*M)^2/c
  let G w := (Ioc (0:ℝ) 1).indicator (fun _ => C) w + (K*(2*L)^2/(m 1)^2)*b w
  have gi : IntegrableOn G (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn.add
      (bi.const_mul _)
  have dom w (hw : 0<w) (z : ℝ) (hz' : 0≤z) (hvar : z≤2*V w) :
      selectedWeight ρ a w*z^2 ≤ G w := by
    have e := weighted_domination hw (mp w hw) (bp w hw).le hz' hK.le hc' hM0
      (mp 1 zero_lt_one) (bm w hw) (C := C) rfl hL
      (fun h1 => ⟨cl w ⟨hw.le,h1⟩,by linarith [vs hw h1]⟩) (fun h1 => ⟨ml h1,by linarith [vl hw]⟩)
    simpa only [G,selectedWeight,b,m,indicator_apply,mem_Ioc,hw,true_and] using e
  have cw : Measurable (selectedWeight ρ a) := (cb.measurable.pow_const 2).div (cm.measurable.pow_const 3)
  have wp w (hw : 0<w) : 0<selectedWeight ρ a w := div_pos (sq_pos_of_pos (bp w hw)) (pow_pos (mp w hw) _)
  have ci : IntegrableOn (fun w => selectedWeight ρ a w*(ρ w)^2) (Ioi 0) := by
    apply gi.mono' (cw.mul (hc.measurable.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have e := dom w hw ‖(ρ w:ℂ)‖ (norm_nonneg _) ((le_max_left ..).trans (variation_bound h hz (le_of_lt hw) 0))
    simpa [abs_of_nonneg ((wp w hw).le),abs_of_nonneg (nonneg w (le_of_lt hw))] using e
  have cpos := positive_half_integral ci (fun w hw => mul_pos (wp w hw) (sq_pos_of_pos (pos w hw)))
  let A := (∫ w in Ioi 0, selectedWeight ρ a w*(ρ w)^2)/selectionMass ρ a
  have lim : Tendsto (fun t => t^2*selectedReturn ρ a t) atTop (𝓝 A) := by
    have cf t : Continuous (fun w => fiberAmplitude (fun x => (ρ x : ℂ)) w t) :=
      intervalIntegral.continuous_primitive ((show Continuous (fun x => phase t x*(ρ x:ℂ)) by unfold phase; fun_prop).intervalIntegrable) 0
    have e := integrated_fiber_tail h hz (selectedWeight ρ a) (selectionMass ρ a)
      (fun t => (cw.mul ((cf t).norm.measurable.pow_const 2)).aestronglyMeasurable) G gi (by
        intro t
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        have e := dom w hw _ (norm_nonneg _) ((le_max_right ..).trans (variation_bound h hz (le_of_lt hw) t))
        simpa [norm_mul,mul_pow,abs_of_nonneg (wp w hw).le,mul_assoc] using e)
    simpa only [selectedReturn,A,ρ,Complex.norm_real,Real.norm_eq_abs,sq_abs] using e
  refine ⟨Npos,div_pos cpos Npos,lim,?_⟩
  apply (lim.div_atTop (tendsto_pow_atTop (by decide : 2≠0))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  field_simp
  rfl

#print axioms selected_resonance_tail
end
end DeSitter.M2
