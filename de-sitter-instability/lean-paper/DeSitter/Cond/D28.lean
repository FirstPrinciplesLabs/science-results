import DeSitter.M1.EinsteinIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Filter Set Real
open scoped Topology
namespace DeSitter.Cond.D28
noncomputable section

private def J (x : ℝ) := (1 - Real.cos x) / (2 * π * x^2)

private lemma mass : (∫ x, J x) = 1/2 := by
  simpa [J] using DeSitter.M1.einstein_integral 1

private lemma Jint : Integrable J := by
  by_contra h
  have := integral_undef h
  rw [mass] at this
  norm_num at this

/-- The inner limit is taken with the physical stable parameter positive.
The spectrum is expressed in angular frequency; the increment carries 1/π. -/
def increment (F : ℝ → ℝ) (t : ℝ) := (∫ w : ℝ, (1-Real.cos (w*t))*F w)/π

private lemma increment_abs (F : ℝ → ℝ) (t : ℝ) : increment F |t| = increment F t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · simp [increment,abs_of_nonpos h]

private theorem spectrum_slope {F : ℝ → ℝ} {c : ℝ} (hm : Measurable F)
    (hir : Tendsto (fun w => w^2*F w) (𝓝[≠] (0:ℝ)) (𝓝 c))
    (huv : ∀ r : ℝ, 0 < r → IntegrableOn F {w | r ≤ |w|}) :
    Tendsto (fun t => increment F t / t) atTop (𝓝 c) := by
  obtain ⟨r,hr,hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hir 1 zero_lt_one
  let g := fun w : ℝ => if |w| < r then w^2 * F w else 0
  let u := fun w : ℝ => if r ≤ |w| then F w else 0
  have hg : Measurable g := by
    exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ((measurable_id.pow_const 2).mul hm) measurable_const
  have hbound (w : ℝ) : |g w| ≤ |c|+1 := by
    by_cases hw : w = 0
    · simp [g,hw]; positivity
    unfold g
    split_ifs with h
    · have h' := hb (show w ∈ ({0}:Set ℝ)ᶜ from hw) (by simpa [Real.dist_eq] using h)
      rw [Real.dist_eq] at h'
      calc
        _ = |(w^2*F w - c)+c| := by ring_nf
        _ ≤ _ := abs_add_le .. 
        _ ≤ _ := by linarith
    · simp; positivity
  have hu : Integrable u := (integrable_indicator_iff (measurableSet_le measurable_const
    (continuous_abs.measurable : Measurable (abs : ℝ → ℝ)))).2 (huv r hr)
  have gpt : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 c) := by
    apply hir.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hr)] with w hw
    simp_all [g,Metric.mem_ball,Real.dist_eq]
  have major : Integrable (fun x : ℝ => ‖J x‖ * (|c|+1)) := Jint.norm.mul_const _
  have i0 (t : ℝ) : Integrable (fun x => J x * g (x/t)) := by
    apply major.mono' (by unfold J; fun_prop)
    exact ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
  have small : Tendsto (fun t : ℝ => ∫ x : ℝ, J x*g (x/t)) atTop (𝓝 (c/2)) := by
    have lim : (∫ x : ℝ, J x*c) = c/2 := by rw [integral_mul_const,mass]; ring
    rw [← lim]
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖J x‖ * (|c|+1))
    · exact Eventually.of_forall fun t => (i0 t).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)
    · exact major
    · apply ae_of_all
      intro x
      by_cases hx : x = 0
      · simp [hx,J]
      have hh : Tendsto (fun t : ℝ => x/t) atTop (𝓝[≠] (0:ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_ne_zero hx ht.ne'
      exact tendsto_const_nhds.mul (gpt.comp hh)
  have big : Tendsto (fun t : ℝ => ∫ w : ℝ, (1-Real.cos (w*t))*u w/t) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ => 2*|u w|)
    · exact Eventually.of_forall fun t => by
        simp_rw [div_eq_mul_inv]
        exact (((continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul hu.aestronglyMeasurable).mul aestronglyMeasurable_const)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by linarith : 0 < t)]
        have b : |1-Real.cos (w*t)| ≤ 2 := by rw [abs_le]; constructor <;> linarith [Real.cos_le_one (w*t), Real.neg_one_le_cos (w*t)]
        exact (div_le_self (by positivity) ht).trans (mul_le_mul_of_nonneg_right b (abs_nonneg _))
    · exact hu.norm.const_mul 2
    · apply ae_of_all
      intro w
      apply squeeze_zero_norm' (a := fun t : ℝ => (2*|u w|)/t)
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos ht]
        apply div_le_div_of_nonneg_right _ ht.le
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [Real.cos_le_one (w*t),Real.neg_one_le_cos (w*t)]
      · exact tendsto_const_nhds.div_atTop tendsto_id
  have total := ((small.const_mul 2).add (big.div_const π))
  convert total.congr' ?_ using 1
  · ring_nf
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have scale := Measure.integral_comp_mul_left (fun x : ℝ => J x * g (x/t)) t
  rw [abs_inv,abs_of_pos ht,smul_eq_mul] at scale
  have hi := (integrable_comp_mul_left_iff _ ht.ne').2 (i0 t)
  have hi' : Integrable (fun w : ℝ => ((1-Real.cos (w*t))*u w)/t) := by
    refine ((hu.norm.const_mul 2).mono' ?_ ?_).div_const t
    · exact (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul hu.aestronglyMeasurable
    · exact ae_of_all _ fun w => by
        rw [norm_mul,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [abs_le]; constructor <;> linarith [Real.cos_le_one (w*t),Real.neg_one_le_cos (w*t)]
  have scal : (∫ x : ℝ, J x*g (x/t)) = t * ∫ w, J (t*w)*g ((t*w)/t) := by
    rw [scale]; field_simp
  rw [scal, increment, ← integral_div, ← integral_div, ← integral_div]
  rw [← mul_assoc, ← integral_const_mul, ← integral_add (hi.const_mul _) (hi'.div_const π)]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  rw [mul_div_cancel_left₀ _ ht.ne']
  by_cases hw : w = 0
  · simp [hw,J,u]
  by_cases h : |w| < r
  · simp [g,u,J,h,not_le.mpr h, mul_comm t w]; field_simp [ht.ne', hw, Real.pi_ne_zero]
  · simp [g,u,J,h,le_of_not_gt h]; ring


/-- A single admissible UV cutoff suffices. On the remaining compact annulus
choose a fixed time so that its cosine factor is bounded away from zero. -/
private lemma away_from_zero {F : ℝ → ℝ} (hm : Measurable F)
    (hfixed : ∀ t, Integrable (fun w : ℝ => (1-Real.cos (w*t))*F w))
    (R : ℝ) (hR : 0 < R) (huv : IntegrableOn F {w | R ≤ |w|})
    (r : ℝ) (hr : 0 < r) : IntegrableOn F {w | r ≤ |w|} := by
  by_cases h : R ≤ r
  · exact huv.mono_set fun _ hx => h.trans hx
  let t := 1/(1+R)
  have ht : 0 < t := by dsimp [t]; positivity
  have hRt : R*t < 1 := by dsimp [t]; rw [mul_one_div]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hrt : r*t < 1 := (mul_lt_mul_of_pos_right (lt_of_not_ge h) ht).trans hRt
  let c := 1-Real.cos (r*t)
  have hc : 0 < c := by
    have q := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := r*t) le_rfl
      (by linarith [Real.pi_gt_three]) (mul_pos hr ht)
    simp only [Real.cos_zero] at q; exact sub_pos.mpr q
  let s := {w : ℝ | r ≤ |w| ∧ |w| ≤ R}
  have hs : MeasurableSet s := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have locally : IntegrableOn F s := by
    refine (((hfixed t).norm.div_const c).integrableOn).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hs] with w hw
    have lower := Real.cos_le_cos_of_nonneg_of_le_pi (x := r*t) (y := |w| * t)
      (mul_nonneg hr.le ht.le) (by nlinarith [mul_le_mul_of_nonneg_right hw.2 ht.le,Real.pi_gt_three])
      (mul_le_mul_of_nonneg_right hw.1 ht.le)
    rw [←abs_of_pos ht,←abs_mul, Real.cos_abs] at lower
    simp only [abs_of_pos ht] at lower
    rw [le_div_iff₀ hc, norm_mul, show ‖1-Real.cos (w*t)‖ = 1-Real.cos (w*t) by
      exact abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    rw [mul_comm ‖F w‖ c]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left lower 1) (norm_nonneg (F w))
  apply (locally.union huv).mono_set
  intro w hw
  rcases le_total |w| R with H | H
  · exact Or.inl ⟨hw,H⟩
  · exact Or.inr H

/-- Assumed physical input: fixed-time stable-side convergence and the
IR coefficient of the (locally integrable off zero) spectral kernel. -/
theorem ordered_diffusion {F : ℝ → ℝ} {T γ : ℝ} (stable : ℝ → ℝ → ℝ)
    (hm : Measurable F)
    (hstable : ∀ t, Tendsto (fun k => stable k t) (𝓝[>] (0:ℝ)) (𝓝 (increment F t)))
    (hir : Tendsto (fun w => w^2*F w) (𝓝[≠] (0:ℝ)) (𝓝 (2*T/γ)))
    (hfixed : ∀ t, Integrable (fun w : ℝ => (1-Real.cos (w*t))*F w))
    (huv : ∃ R : ℝ, 0 < R ∧ IntegrableOn F {w | R ≤ |w|}) :
    ∃ I : ℝ → ℝ, (∀ t, Tendsto (fun k => stable k t) (𝓝[>] (0:ℝ)) (𝓝 (I t))) ∧
      Tendsto (fun t => I t / |t|) (comap abs atTop) (𝓝 (2*T/γ)) :=
  by
    obtain ⟨R,hR,H⟩ := huv
    refine ⟨increment F,hstable,?_⟩
    have h := spectrum_slope hm hir (away_from_zero hm hfixed R hR H)
    simpa only [Function.comp_def,increment_abs] using
      (h.comp (tendsto_comap : Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop))

/-- Finite soft block. Matrix convergence is tested entrywise. Γ₀ is positive
definite and the projected spectral coefficient is 2T times its inverse. -/
theorem ordered_block {m : Type*} [Fintype m] [DecidableEq m]
    {F : ℝ → Matrix m m ℝ} {T : ℝ} (Γ : Matrix m m ℝ) (_hΓ : Γ.PosDef)
    (stable : ℝ → ℝ → Matrix m m ℝ) (hm : ∀ i j, Measurable fun w => F w i j)
    (hstable : ∀ t, Tendsto (fun k => stable k t) (𝓝[>] (0:ℝ))
      (𝓝 (fun i j => increment (fun w => F w i j) t : Matrix m m ℝ)))
    (hir : ∀ i j, Tendsto (fun w => w^2*F w i j) (𝓝[≠] (0:ℝ)) (𝓝 (2*T*Γ⁻¹ i j)))
    (hfixed : ∀ i j t, Integrable (fun w : ℝ => (1-Real.cos (w*t))*F w i j))
    (huv : ∃ R : ℝ, 0 < R ∧ ∀ i j, IntegrableOn (fun w => F w i j) {w | R ≤ |w|}) :
    ∃ I : ℝ → Matrix m m ℝ,
      (∀ t, Tendsto (fun k => stable k t) (𝓝[>] (0:ℝ)) (𝓝 (I t))) ∧
      Tendsto (fun t i j => I t i j / |t|) (comap abs atTop) (𝓝 (fun i j => 2*T*Γ⁻¹ i j)) := by
  obtain ⟨R,hR,H⟩ := huv
  refine ⟨fun t i j => increment (fun w => F w i j) t,hstable,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := spectrum_slope (hm i j) (hir i j) (away_from_zero (hm i j) (hfixed i j) R hR (H i j))
  simpa only [Function.comp_def,increment_abs] using
    (h.comp (tendsto_comap : Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop))

#print axioms ordered_block

#print axioms ordered_diffusion
end
end DeSitter.Cond.D28
