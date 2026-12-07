import DeSitter.Base.Level2Clocks
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
namespace DeSitter.M2
noncomputable section

/-- A bounded kernel supported in a finite window. In the scaled integration
variable the Lebesgue-point mean oscillation is the integral on [-B,B]. -/
theorem window_lebesgue_point (p R : ℝ → ℝ) (x B C : ℝ)
    (mass : ∫ u, p u = 1) (hp : ∀ u, |p u| ≤ C)
    (supp : ∀ u, u ∉ Icc (-B) B → p u=0)
    (hI : ∀ T : ℝ, Integrable (fun u => p u*R (x-u/T)))
    (localInt : ∀ T : ℝ, IntegrableOn (fun u => |R (x-u/T)-R x|) (Icc (-B) B))
    (leb : Tendsto (fun T : ℝ => ∫ u in Icc (-B) B, |R (x-u/T)-R x|)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ u, p u*R (x-u/T)) atTop (𝓝 (R x)) := by
  have ip : Integrable p := .of_integral_ne_zero (by rw [mass]; norm_num)
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) (by simpa using leb.const_mul C)
  have he : (∫ u, p u*R (x-u/T))-R x =
      ∫ u, p u*R (x-u/T)-p u*R x := by rw [integral_sub (hI T) (ip.mul_const _),integral_mul_const,mass,one_mul]
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul, ← integral_indicator measurableSet_Icc]
  apply integral_mono ((hI T).sub (ip.mul_const _)).norm
    ((integrable_indicator_iff measurableSet_Icc).2 ((localInt T).const_mul C))
  intro u
  by_cases hu : u ∈ Icc (-B) B
  · simp only [indicator_of_mem hu,Pi.sub_apply,Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (hp u) (abs_nonneg _)
  · simp [indicator_of_notMem hu,supp u hu]

/-- For noncompact switch kernels the tail is independent of the local
Lebesgue-point calculation. The tail premise is uniform at late dilation. -/
theorem lebesgue_point_with_tails (p R : ℝ → ℝ) (x : ℝ)
    (mass : ∫ u, p u=1)
    (locBound : ∀ B : ℝ, ∃ C : ℝ, ∀ u ∈ Icc (-B) B, |p u| ≤ C)
    (hI : ∀ T : ℝ, Integrable (fun u => p u*R (x-u/T)))
    (localInt : ∀ B T : ℝ, IntegrableOn (fun u => |R (x-u/T)-R x|) (Icc (-B) B))
    (leb : ∀ B : ℝ, 0 < B → Tendsto
      (fun T : ℝ => ∫ u in Icc (-B) B, |R (x-u/T)-R x|) atTop (𝓝 0))
    (tails : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      (∫ u in (Icc (-B) B)ᶜ, |p u*(R (x-u/T)-R x)|) < ε) :
    Tendsto (fun T : ℝ => ∫ u, p u*R (x-u/T)) atTop (𝓝 (R x)) := by
  have ip : Integrable p := .of_integral_ne_zero (by rw [mass]; norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,hout⟩ := tails (ε/2) (by positivity)
  obtain ⟨C,hC⟩ := locBound B
  have small := ((leb B hB).const_mul C).eventually_lt_const (show C*0 < ε/2 by simpa using half_pos hε)
  filter_upwards [hout,small] with T ht hs
  let d (u : ℝ) := p u*R (x-u/T)-p u*R x
  have hd : Integrable d := (hI T).sub (ip.mul_const _)
  have hd' u : d u=p u*(R (x-u/T)-R x) := by dsimp [d]; ring
  have eq : (∫ u, d u)=(∫ u, p u*R (x-u/T))-R x := by
    dsimp [d]; rw [integral_sub (hI T) (ip.mul_const _),integral_mul_const,mass,one_mul]
  rw [Real.dist_eq,←eq,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_lt
  rw [← integral_add_compl (s := Icc (-B) B) measurableSet_Icc hd.norm]
  have head : (∫ u in Icc (-B) B, ‖d u‖) ≤ C*(∫ u in Icc (-B) B, |R (x-u/T)-R x|) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hd.norm.integrableOn ((localInt B T).const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [hd',Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hC u hu) (abs_nonneg _)
  apply lt_of_le_of_lt (add_le_add_left head _)
  simpa only [hd',Real.norm_eq_abs] using (show
      C*(∫ u in Icc (-B) B, |R (x-u/T)-R x|) +
      (∫ u in (Icc (-B) B)ᶜ, |p u*(R (x-u/T)-R x)|) < ε by linarith)

/-- A normalized Cauchy switch kernel and a smooth rate with R(0)=1.
Every T≥1 has infinite positive window integral for R(y)=1+y². -/
theorem normalization_insufficient :
    (∫ u, DeSitter.Clock.clockDensity 1 u)=1 ∧
    ∀ T : ℝ, 1 ≤ T → ¬ Integrable (fun u => DeSitter.Clock.clockDensity 1 u*(1+(u/T)^2)) := by
  refine ⟨DeSitter.Clock.clock_density_mass zero_lt_one,?_⟩
  intro T ht hi
  have pos : 0 < T := by linarith
  have low (u : ℝ) : 1/(Real.pi*T^2) ≤ DeSitter.Clock.clockDensity 1 u*(1+(u/T)^2) := by
    rw [DeSitter.Clock.exponential_clock_cauchy zero_lt_one]
    field_simp
    nlinarith [sq_nonneg (T-1)]
  have bad : Integrable (fun _ : ℝ => 1/(Real.pi*T^2)) :=
    hi.mono' aestronglyMeasurable_const (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact low u)
  have finite : IsFiniteMeasure (volume : Measure ℝ) := by simpa [integrable_const_iff,pos.ne',Real.pi_ne_zero] using bad
  exact (not_isFiniteMeasure_iff.mpr Real.volume_univ) finite

/-- Quantitative derivative control is encoded by the bounded quadratic
Taylor remainder, with its endpoint value R''(x)/2. This needs only moment 2. -/
theorem second_order_bandwidth (p R g : ℝ → ℝ) (x d dd : ℝ)
    (mass : ∫ u, p u=1) (even : ∀ u, p (-u)=p u)
    (m1 : Integrable (fun u => p u*u)) (m2 : Integrable (fun u => p u*u^2))
    (taylor : ∀ h, R (x+h)=R x+d*h+h^2*g h)
    (bound : ∃ C, ∀ h, |g h| ≤ C) (meas : Measurable g)
    (trace : ContinuousAt g 0) (endpoint : g 0=dd/2) :
    Tendsto (fun T : ℝ => T^2*((∫ u, p u*R (x-u/T))-R x)) atTop
      (𝓝 ((∫ u, p u*u^2)*(dd/2))) := by
  obtain ⟨C,hC⟩ := bound
  have ip : Integrable p := .of_integral_ne_zero (by rw [mass]; norm_num)
  have odd : (∫ u, p u*u)=0 := by
    have h := integral_neg_eq_self (fun u : ℝ => p u*u) volume
    simp only [even,mul_neg,integral_neg] at h
    linarith
  let F (T u : ℝ) := (p u*u^2)*g (-u/T)
  have hi T : Integrable (F T) := m2.mul_bdd
    ((meas.comp (measurable_id.neg.div_const T)).aestronglyMeasurable)
    (ae_of_all _ fun u => hC _)
  have dct := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := atTop (α := ℝ))
    (f := fun u => (p u*u^2)*g 0) (fun u => ‖p u*u^2‖*C)
    (.of_forall fun T => (hi T).aestronglyMeasurable)
    (.of_forall fun T => ae_of_all _ fun u => (show ‖F T u‖ ≤ _ by
      dsimp [F]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)))
    (m2.norm.mul_const C)
    (ae_of_all _ fun u => (trace.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => -u/T) atTop (𝓝 0))).const_mul _)
  rw [integral_mul_const,endpoint] at dct
  apply dct.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have expn u : p u*R (x-u/T) = p u*R x + (p u*u)*(-d/T) + F T u*(1/T^2) := by
    rw [show x-u/T=x+(-u/T) by ring,taylor]
    dsimp [F]; ring
  simp_rw [expn]
  rw [integral_add (μ := (volume : Measure ℝ)) (g := fun u => F T u*(1/T^2)) (show Integrable (fun u => p u*R x + p u*u*(-d/T)) from (ip.mul_const _).add (m1.mul_const _)) ((hi T).mul_const (1/T^2)),
    integral_add (ip.mul_const _) (m1.mul_const _)]
  simp only [integral_mul_const,mass,odd,one_mul,zero_mul,add_zero]
  field_simp
  ring

/-- A global bound on the second derivative supplies the Taylor control.
The coefficient is half the local curvature times the second kernel moment. -/
theorem smooth_bandwidth (p R : ℝ → ℝ) (x : ℝ)
    (mass : ∫ u, p u=1) (even : ∀ u, p (-u)=p u)
    (m2 : Integrable (fun u => p u*u^2))
    (reg : ContDiff ℝ 2 R) (bdd : ∃ C, ∀ y, |iteratedDeriv 2 R y| ≤ C) :
    Tendsto (fun T : ℝ => T^2*((∫ u, p u*R (x-u/T))-R x)) atTop
      (𝓝 ((∫ u, p u*u^2)*(iteratedDeriv 2 R x/2))) := by
  classical
  have ip : Integrable p := .of_integral_ne_zero (by rw [mass]; norm_num)
  have m1 : Integrable (fun u => p u*u) := by
    apply (ip.norm.add m2.norm).mono' (ip.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)
    filter_upwards with u
    change ‖p u*u‖ ≤ ‖p u‖ + ‖p u*u^2‖
    simp only [Real.norm_eq_abs,abs_mul,abs_pow]
    nlinarith [mul_nonneg (abs_nonneg (p u)) (sq_nonneg (|u|-1)),mul_nonneg (abs_nonneg (p u)) (abs_nonneg u)]
  let g (h : ℝ) := if h=0 then iteratedDeriv 2 R x/2 else (R (x+h)-R x-deriv R x*h)/h^2
  have rep (h : ℝ) : ∃ y ∈ uIcc x (x+h), g h=iteratedDeriv 2 R y/2 := by
    by_cases hz : h=0
    · subst h; exact ⟨x,left_mem_uIcc,by simp [g]⟩
    have ne : x ≠ x+h := by intro he; apply hz; linarith
    obtain ⟨y,hy,rem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ne reg.contDiffOn
    have der := (reg.differentiable (by norm_num) x).derivWithin
      (uniqueDiffOn_uIcc ne x left_mem_uIcc)
    simp only [taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,der,
      Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,inv_one,
      pow_one,one_mul,smul_eq_mul,add_sub_cancel_left] at rem
    refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
    simp [g,hz]
    apply (div_eq_iff (pow_ne_zero _ hz)).mpr
    norm_num at rem
    linarith only [rem]
  choose y hy hval using rep
  have ylim : Tendsto y (𝓝 0) (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun h => ?_)
      (show Tendsto (fun h : ℝ => |h|) (𝓝 0) (𝓝 0) by simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto)
    rw [Real.dist_eq,abs_le]
    have lo := (hy h).1
    have hi := (hy h).2
    change min x (x+h) ≤ y h at lo
    change y h ≤ max x (x+h) at hi
    rcases le_total 0 h with hh|hh
    · rw [abs_of_nonneg hh]; rw [min_eq_left (by linarith)] at lo; rw [max_eq_right (by linarith)] at hi; constructor <;> linarith
    · rw [abs_of_nonpos hh]; rw [min_eq_right (by linarith)] at lo; rw [max_eq_left (by linarith)] at hi; constructor <;> linarith
  apply second_order_bandwidth p R g x (deriv R x) _ mass even m1 m2
  · intro h; by_cases hz : h=0
    · simp [hz]
    · simp only [g,hz, ↓reduceIte]; field_simp; ring
  · obtain ⟨C,hC⟩ := bdd
    exact ⟨C/2,fun h => by rw [hval,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; gcongr; apply hC⟩
  · unfold g
    apply Measurable.ite (measurableSet_singleton _) measurable_const
    have hR := reg.continuous.measurable
    fun_prop
  · have t := ((reg.continuous_iteratedDeriv (m := 2) le_rfl).continuousAt.tendsto.comp ylim).div_const 2
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [show g 0=iteratedDeriv 2 R x/2 by simp [g]]
    exact t.congr fun h => (hval h).symm
  · simp [g]

#print axioms smooth_bandwidth
#print axioms normalization_insufficient
#print axioms lebesgue_point_with_tails
#print axioms window_lebesgue_point
#print axioms second_order_bandwidth
end
end DeSitter.M2
