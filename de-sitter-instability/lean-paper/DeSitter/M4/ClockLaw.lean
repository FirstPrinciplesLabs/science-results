import DeSitter.Base.Level2Clocks
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped Topology
namespace DeSitter.M4
noncomputable section

def clockTransform (k : ℝ) (z : ℂ) :=
  ∫ r in Ioi (0:ℝ), (↑(r^k) : ℂ)*Complex.exp (-(z*r))

private theorem gamma_majorant {k a : ℝ} (hk : -1 < k) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r^k*Real.exp (-(a*r))) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hk zero_lt_one ha

private theorem clock_holomorphic {k : ℝ} (hk : -1 < k) :
    AnalyticOnNhd ℂ (clockTransform k) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change 0 < z.re at hz
  let f := fun (w : ℂ) (r : ℝ) => (↑(r^k):ℂ)*Complex.exp (-(w*r))
  let fp := fun (w : ℂ) (r : ℝ) => f w r * (-r)
  let μ := volume.restrict (Ioi (0:ℝ))
  have normf (w : ℂ) (r : ℝ) (hr : 0 < r) :
      ‖f w r‖ = r^k*Real.exp (-(w.re*r)) := by
    simp [f,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hi : Integrable (f z) μ := (gamma_majorant (by linarith : -1 < k) hz).mono'
    (by dsimp [f]; fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (normf z r hr).le)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f) (F' := fp)
    (x₀ := z) (bound := fun r : ℝ => r^(k+1)*Real.exp (-(z.re/2*r)))
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change z.re/2 < z.re; linarith))
    (Eventually.of_forall fun w => by dsimp [f]; fun_prop) hi
    (by dsimp [fp,f]; fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr w hw => by
      change z.re/2 < w.re at hw
      change 0 < r at hr
      simp [fp,normf w r hr,abs_of_pos hr,Real.rpow_add_one hr.ne']
      calc
        _ = r^k*r*Real.exp (-(w.re*r)) := by ring
        _ ≤ _ := by gcongr)
    (gamma_majorant (by linarith) (by positivity))
    (ae_of_all _ fun r w _ => by
      convert ((((hasDerivAt_id w).mul_const (r:ℂ)).neg.cexp).const_mul (↑(r^k):ℂ)) using 1 <;> first | rfl | (simp [fp,f,Pi.neg_apply]; ring))
  exact h.2.differentiableAt.differentiableWithinAt

/-- Fourier-Laplace transform of the half-line packet. Evaluate at
z=(2Q)⁻¹-id for the positive phase convention. -/
theorem clock_transform {k : ℝ} (hk : -1 < k) {z : ℂ} (hz : 0 < z.re) :
    clockTransform k z = z ^ (↑(-(k+1)) : ℂ)*(Real.Gamma (k+1):ℂ) := by
  let rhs := fun w : ℂ => w^(↑(-(k+1)) : ℂ)*(Real.Gamma (k+1):ℂ)
  have ha : AnalyticOnNhd ℂ rhs {w : ℂ | 0 < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    exact ((differentiableAt_id.cpow_const (Or.inl hw)).mul_const _).differentiableWithinAt
  have realAxis (u : ℝ) (hu : 0 < u) : clockTransform k u = rhs u := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k+1) (by linarith) hu
    rw [add_sub_cancel_right] at h
    unfold clockTransform
    have eqn (r : ℝ) : (↑(r^k):ℂ)*Complex.exp (-((u:ℂ)*r)) =
        ↑(r^k*Real.exp (-(u*r))) := by push_cast; rfl
    simp_rw [eqn]
    rw [integral_complex_ofReal,h]
    change _ = (u:ℂ)^((-(k+1):ℝ):ℂ)*(Real.Gamma (k+1):ℂ)
    rw [← Complex.ofReal_cpow hu.le,← Complex.ofReal_mul,Real.rpow_neg hu.le,one_div,Real.inv_rpow hu.le]
  apply (clock_holomorphic hk).eqOn_of_preconnected_of_frequently_eq ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by norm_num) _ hz
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using (ne_of_gt (show 1 < u from hu))
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact realAxis u (zero_lt_one.trans hu)

def clockShape (k a d : ℝ) := (1+(a*d)^2)^(-(k+1))

theorem clock_density {k Q : ℝ} (hk : -1 < k) (hQ : 0 < Q) (d : ℝ) :
    ‖clockTransform k ⟨(2*Q)⁻¹,-d⟩‖^2 =
      (Real.Gamma (k+1))^2 * (2*Q)^(2*(k+1)) * clockShape k (2*Q) d := by
  let z : ℂ := ⟨(2*Q)⁻¹,-d⟩
  have hz : 0 < z.re := by dsimp [z]; positivity
  have hp : 0 < 2*Q := by positivity
  rw [clock_transform hk hz,norm_mul,mul_pow,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hnorm : ‖z‖^2 = (2*Q)⁻¹^2*(1+(2*Q*d)^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [z]; field_simp
  rw [← Real.rpow_mul_natCast (norm_nonneg z)]
  rw [show -(k+1)*(2:ℕ) = (2:ℝ)*(-(k+1)) by push_cast; ring,
    Real.rpow_mul (norm_nonneg z),Real.rpow_two,hnorm,
    Real.mul_rpow (by positivity) (by positivity)]
  simp only [clockShape]
  rw [← Real.rpow_two,← Real.rpow_mul (by positivity),Real.inv_rpow hp.le,← Real.rpow_neg hp.le]
  ring_nf

/-- At k=0 the normalized shape agrees with the original exponential
clock at inverse length a. The variance theorem uses k>1/2. -/
theorem exponential_clock_endpoint {a : ℝ} (ha : 0 < a) (d : ℝ) :
    DeSitter.Clock.clockDensity a d = clockShape 0 a⁻¹ d/(Real.pi*a) := by
  rw [DeSitter.Clock.exponential_clock_cauchy ha]
  unfold clockShape
  rw [zero_add,Real.rpow_neg_one]
  have hscale : 1+(a⁻¹*d)^2 = (d^2+a^2)/a^2 := by field_simp; ring
  rw [hscale,inv_div]
  field_simp [Real.pi_ne_zero,ha.ne',show d^2+a^2 ≠ 0 by positivity]

#print axioms exponential_clock_endpoint
#print axioms clock_transform
#print axioms clock_density
end
end DeSitter.M4
