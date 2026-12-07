import DeSitter.M4.ClockLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
open Set Real MeasureTheory Filter
open scoped Topology
namespace DeSitter.M4
noncomputable section

private def primitive (k a x : ℝ) := x*(1+(a*x)^2)^(-k)

private theorem raw_moments {k a : ℝ} (hk : 1/2 < k) (ha : 0 < a) :
    let p := clockShape k a
    Integrable p ∧ Integrable (fun x => x^2*p x) ∧
    (∫ x, p x) = ((2*k-1)*a^2)*(∫ x, x^2*p x) := by
  intro p
  have jap (b : ℝ) (hb : 1/2 < b) : Integrable (fun x : ℝ => (1+(a*x)^2)^(-b)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 2*b)
      (by simp; linarith)
    simpa [Real.norm_eq_abs,mul_pow,sq_abs,neg_mul, neg_div] using h.comp_mul_left' ha.ne'
  have h₀ : Integrable p := jap (k+1) (by linarith)
  have eqn (x : ℝ) : (1+(a*x)^2)^(-k) = p x*(1+(a*x)^2) := by
    dsimp [p,clockShape]
    rw [← Real.rpow_add_one (by positivity : 1+(a*x)^2 ≠ 0)]
    congr 1; ring
  have h₂ : Integrable (fun x => x^2*p x) := by
    apply ((((jap k hk).sub h₀).div_const (a^2))).congr
    filter_upwards with x
    simp only [Pi.sub_apply,eqn]
    field_simp; ring
  have dc (x : ℝ) : HasDerivAt (primitive k a)
      (p x - ((2*k-1)*a^2)*(x^2*p x)) x := by
    have h := (((hasDerivAt_id x).const_mul a).pow 2).const_add 1
    convert (hasDerivAt_id x).mul (h.rpow_const (p := -k) (Or.inl (show (1+(a*x)^2:ℝ) ≠ 0 by positivity))) using 1 <;> first | rfl | skip
    dsimp
    rw [eqn,show -k-1 = -(k+1) by ring]
    dsimp [p,clockShape]; ring
  have top : Tendsto (primitive k a) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun x : ℝ => a^(-2*k)*x^(-(2*k-1))) atTop (𝓝 0) by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 2*k-1)).const_mul (a^(-2*k)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      dsimp [primitive]; positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      calc
        primitive k a x ≤ x*((a*x)^2)^(-k) := by
          unfold primitive
          apply mul_le_mul_of_nonneg_left _ hx.le
          apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = a^(-2*k)*x^(-(2*k-1)) := by
          rw [← Real.rpow_natCast_mul (mul_pos ha hx).le,Real.mul_rpow ha.le hx.le]
          norm_num
          rw [show 1-2*k = -(2*k)+1 by ring,Real.rpow_add_one hx.ne']
          ring_nf
  have bot := top.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have bottom : Tendsto (primitive k a) atBot (𝓝 0) := by
    change Tendsto (fun x : ℝ => x*(1+(a*x)^2)^(-k)) atBot (𝓝 0)
    simpa [Function.comp_def,primitive,mul_neg] using bot.neg
  refine ⟨h₀,h₂,?_⟩
  have h := integral_of_hasDerivAt_of_tendsto dc (h₀.sub (h₂.const_mul _)) bottom top
  rw [integral_sub h₀ (h₂.const_mul _),integral_const_mul] at h
  linarith

theorem clock_variance {k Q : ℝ} (hk : 1/2 < k) (hQ : 0 < Q) :
    let p := clockShape k (2*Q)
    Integrable (fun x => x*p x) ∧ (0 < ∫ x, p x) ∧ (∫ x, x*p x) = 0 ∧
    (∫ x, x^2*p x)/(∫ x, p x) = 1/(4*Q^2*(2*k-1)) := by
  intro p
  obtain ⟨hi,h₂,hm⟩ := raw_moments hk (show 0 < 2*Q by positivity)
  change (∫ x, p x) = _ at hm
  have hZ : 0 < ∫ x, p x := integral_pos_of_integrable_nonneg_nonzero (by
      unfold p clockShape
      exact (show Continuous (fun x : ℝ => 1+(2*Q*x)^2) by fun_prop).rpow_const
        (fun x => Or.inl (by positivity)))
    hi (fun x => by dsimp [p,clockShape]; positivity) (x := 0) (by simp [p,clockShape])
  refine ⟨?_,hZ,?_,?_⟩
  · apply (hi.add h₂).mono' (by dsimp [p,clockShape]; fun_prop)
    filter_upwards with x
    have hp : 0 ≤ p x := by dsimp [p,clockShape]; positivity
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,Pi.add_apply]
    change |x| * p x ≤ p x+x^2*p x
    have hx : |x| ≤ 1+x^2 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
    nlinarith only [mul_le_mul_of_nonneg_right hx hp]
  · have h := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => x*p x)
    have odd (x : ℝ) : (-x)*p (-x) = -(x*p x) := by simp [p,clockShape,mul_neg]
    simp only [odd,integral_neg] at h
    linarith
  · have hpos : 0 < 2*k-1 := by linarith
    field_simp
    linarith only [hm]

theorem exponential_moment_diverges {k a b : ℝ} (hk : -1 < k) (ha : 0 < a) (hb : 0 < b) :
    ¬ Integrable (fun x => exp (b*x)*clockShape k a x) := by
  let C := (1+a^2)^(k+1)
  have hC : 0 < C := by dsimp [C]; positivity
  have t := (tendsto_exp_mul_div_rpow_atTop (2*(k+1)) b hb).eventually_ge_atTop C
  have ev : ∀ᶠ x : ℝ in atTop, 1 ≤ exp (b*x)*clockShape k a x := by
    filter_upwards [t,eventually_ge_atTop (1:ℝ)] with x hx h1
    have hp : 0 < x := zero_lt_one.trans_le h1
    change C ≤ exp (b*x)/x^(2*(k+1)) at hx
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _)] at hx
    have hbase : 1+(a*x)^2 ≤ (1+a^2)*x^2 := by nlinarith [sq_nonneg (x-1)]
    have hw := Real.rpow_le_rpow (by positivity : 0 ≤ 1+(a*x)^2) hbase (by linarith : 0 ≤ k+1)
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.rpow_natCast_mul hp.le] at hw
    unfold clockShape
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact hw.trans (by simpa [C] using hx)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ev
  intro hi
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi L) := by
    apply hi.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simpa using hL x (le_of_lt hx)
  simp [integrableOn_const_iff] at h1

#print axioms clock_variance
#print axioms exponential_moment_diverges
end
end DeSitter.M4
