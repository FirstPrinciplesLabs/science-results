import DeSitter.M2.HalfFourier
import DeSitter.Base.Level2Clocks
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Set Filter Real
open scoped Topology
namespace DeSitter.M2
noncomputable section

def timeKernel (w t : ℝ) := 2*w^3/(π*(w^2+t^2)^2)

def clockWave (w q : ℝ) := 2*w*√w*q*exp (-w*q)

theorem laplace_moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ q : ℝ in Ioi 0, q^n*exp (-b*q)) = (n.factorial:ℝ)/b^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hb
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast] at h
  simpa [Real.rpow_natCast,neg_mul,one_div,div_eq_mul_inv,mul_comm] using h

/-- Autocorrelation, in the common positive-energy integration coordinate.
The smaller energy is q and the larger is q+|ν|. -/
theorem clock_overlap {w : ℝ} (hw : 0 < w) (ν : ℝ) :
    (∫ q in Ioi 0, clockWave w q*clockWave w (q+|ν|)) =
    (1+w*|ν|)*exp (-w*|ν|) := by
  have h1 := laplace_moment (show 0 < 2*w by positivity) 1
  have h2 := laplace_moment (show 0 < 2*w by positivity) 2
  have hi (n : ℕ) : IntegrableOn (fun q => q^n*exp (-(2*w)*q)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [laplace_moment (by positivity)]; positivity)
  have eq (q : ℝ) : clockWave w q*clockWave w (q+|ν|) =
      (4*w^3*exp (-w*|ν|))*(q^2*exp (-(2*w)*q)+|ν| *(q^1*exp (-(2*w)*q))) := by
    unfold clockWave
    rw [show -w*(q+|ν|) = -w*q+(-w*|ν|) by ring,exp_add,
      show -(2*w)*q = -w*q+(-w*q) by ring,exp_add]
    linear_combination 4*w^2*q*(q+|ν|)*exp (-w*q)^2*exp (-w*|ν|)*(sq_sqrt hw.le)
  simp_rw [eq]
  rw [integral_const_mul,integral_add (hi 2) ((hi 1).const_mul _),integral_const_mul,h1,h2]
  norm_num
  field_simp
  ring

private lemma laplace_complex {z : ℂ} (hz : z.re < 0) :
    (∫ q : ℝ in Ioi 0, (q:ℂ)*Complex.exp (z*q)) = 1/z^2 := by
  have zn : z ≠ 0 := by intro he; simp [he] at hz
  let F (q : ℝ) := ((q:ℂ)/z-1/z^2)*Complex.exp (z*q)
  have hd (q : ℝ) : HasDerivAt F ((q:ℂ)*Complex.exp (z*q)) q := by
    have e := (Complex.ofRealCLM.hasDerivAt.const_mul z).cexp (x := q)
    convert (((Complex.ofRealCLM.hasDerivAt.div_const z).sub_const (1/z^2)).mul e) using 1
    · rfl
    · simp; field_simp; ring
  have bound := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-z.re) (neg_pos.mpr hz)
  have expLim : Tendsto (fun x : ℝ => exp (z.re*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hz).2 tendsto_id)
  have limExp : Tendsto (fun x : ℝ => Complex.exp (z*x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr; simpa [Complex.norm_exp] using expLim
  have limQ : Tendsto (fun x : ℝ => (x:ℂ)*Complex.exp (z*x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply bound.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [Complex.norm_exp,abs_of_nonneg hx]
  have lim : Tendsto F atTop (𝓝 0) := by
    convert (limQ.div_const z).sub (limExp.const_mul (1/z^2)) using 1
    · funext x; dsimp [F]; ring
    · simp
  have int := laplace_moment (neg_pos.mpr hz) 1
  have hi : IntegrableOn (fun x : ℝ => x^1*exp (-(-z.re)*x)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [int]; exact div_ne_zero (by norm_num) (pow_ne_zero _ (neg_ne_zero.mpr hz.ne)))
  have hj : IntegrableOn (fun q : ℝ => (q:ℂ)*Complex.exp (z*q)) (Ioi 0) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    simp [Complex.norm_exp,abs_of_pos (show 0 < q from hq)]
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun x _ => hd x) hj lim

theorem clock_time_density {w : ℝ} (hw : 0 < w) (t : ℝ) :
    ‖halfTransform (fun q => (clockWave w q : ℂ)) t‖^2/(2*π) =
      timeKernel w t := by
  let z : ℂ := -w-Complex.I*t
  have hz : z.re < 0 := by simpa [z] using hw
  have eq (q : ℝ) : phase t q * clockWave w q =
      ((2*w*√w:ℝ):ℂ)*((q:ℂ)*Complex.exp (z*q)) := by
    simp only [phase,clockWave,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    rw [show z*(q:ℂ)=(-Complex.I*t)*q+(-↑w*q) by dsimp [z]; ring,Complex.exp_add]; ring
  simp only [halfTransform,eq,integral_const_mul,laplace_complex hz,norm_mul,norm_div,
    norm_one,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [Complex.sq_norm]
  simp [z,Complex.normSq_apply,timeKernel]
  field_simp
  simp [abs_of_pos hw,sq_sqrt hw.le,abs_of_nonneg (sqrt_nonneg w),pow_succ]

/-- The density is the Cauchy density plus an integrable total derivative. -/
theorem clock_time_mass {w : ℝ} (hw : 0<w) : (∫ t, timeKernel w t)=1 := by
  let D (t : ℝ) := w^2+t^2
  let F (t : ℝ) := t/D t
  let slope (t : ℝ) := (w^2-t^2)/(D t)^2
  have pd t : 0<D t := by dsimp [D]; positivity
  have hd t : HasDerivAt F (slope t) t := by
    convert (hasDerivAt_id t).fun_div (((hasDerivAt_id t).pow 2).const_add (w^2)) (pd t).ne' using 1
    · rfl
    · change (w^2-t^2)/(w^2+t^2)^2 = (1*(w^2+t^2)-t*(↑(2:ℕ)*t^(2-1)*1))/(w^2+t^2)^2
      norm_num; ring
  have top : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => div_nonneg ht (pd t).le) _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [div_le_iff₀ (pd t),←div_eq_inv_mul,le_div_iff₀ ht]; dsimp [D]; nlinarith [sq_nonneg w]
  have bot : Tendsto F atBot (𝓝 0) := by
    simpa [F,D,Function.comp_def,neg_div] using (top.comp (tendsto_neg_atBot_atTop (G := ℝ))).neg
  have mass := DeSitter.Clock.clock_density_mass hw
  have ci : Integrable (DeSitter.Clock.clockDensity w) := .of_integral_ne_zero (by rw [mass]; norm_num)
  have si : Integrable slope := by
    apply (ci.const_mul (π/w)).mono' (show Continuous slope by
      unfold slope D; apply Continuous.div₀ (by fun_prop) (by fun_prop) (fun t => (pow_pos (pd t) _).ne')).aestronglyMeasurable
    filter_upwards with t
    rw [DeSitter.Clock.exponential_clock_cauchy hw]
    dsimp [slope,D]
    rw [abs_div,abs_of_pos (by positivity : 0<(w^2+t^2)^2)]
    have hab : |w^2-t^2| ≤ w^2+t^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg t]⟩
    calc
      _ ≤ (w^2+t^2)/(w^2+t^2)^2 := by gcongr
      _ = _ := by field_simp; ring
  have zero := integral_of_hasDerivAt_of_tendsto hd si bot top
  have eq (t : ℝ) : timeKernel w t = DeSitter.Clock.clockDensity w t+(w/π)*slope t := by
    rw [DeSitter.Clock.exponential_clock_cauchy hw]; dsimp [timeKernel,slope,D]; field_simp; ring
  simp_rw [eq]; rw [integral_add ci (si.const_mul _),integral_const_mul,zero,mass]; ring

theorem clock_variance {w : ℝ} (hw : 0 < w) :
    (∫ t, t*timeKernel w t)=0 ∧
    (∫ t, t^2*timeKernel w t)=w^2 := by
  let K := timeKernel w
  have mass := clock_time_mass hw
  have hi : Integrable K := .of_integral_ne_zero (by rw [show (∫ x,K x)=1 from mass]; norm_num)
  have hc := DeSitter.Clock.clock_density_mass hw
  have ci : Integrable (DeSitter.Clock.clockDensity w) := .of_integral_ne_zero (by rw [hc]; norm_num)
  constructor
  · have h := integral_neg_eq_self (fun t : ℝ => t*K t) volume
    have even (t : ℝ) : K (-t)=K t := by simp [K,timeKernel]
    simp only [even,neg_mul,integral_neg] at h
    change (∫ t, t*K t)=0
    linarith
  · change (∫ t, t^2*K t)=_
    have eq (t : ℝ) : t^2*K t = 2*w^2*DeSitter.Clock.clockDensity w t-w^2*K t := by
      rw [DeSitter.Clock.exponential_clock_cauchy hw]
      dsimp [K,timeKernel]; field_simp; ring
    simp_rw [eq]
    rw [integral_sub (ci.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,hc,mass]
    ring

/-- Both time moments exist as ordinary Lebesgue integrals. -/
theorem clock_moments_integrable {w : ℝ} (hw : 0<w) :
    Integrable (fun t => t*timeKernel w t) ∧ Integrable (fun t => t^2*timeKernel w t) := by
  have mass : Integrable (timeKernel w) := .of_integral_ne_zero (by rw [clock_time_mass hw]; norm_num)
  have moment : Integrable (fun t => t^2*timeKernel w t) :=
    .of_integral_ne_zero (by rw [(clock_variance hw).2]; positivity)
  refine ⟨(mass.norm.add moment.norm).mono' (measurable_id.aestronglyMeasurable.mul mass.aestronglyMeasurable) ?_,moment⟩
  filter_upwards with t
  change ‖t*timeKernel w t‖ ≤ ‖timeKernel w t‖+‖t^2*timeKernel w t‖
  simp only [Real.norm_eq_abs,abs_mul,abs_pow]
  nlinarith [mul_nonneg (abs_nonneg (timeKernel w t)) (sq_nonneg (|t|-1)),
    mul_nonneg (abs_nonneg (timeKernel w t)) (abs_nonneg t)]

#print axioms clock_moments_integrable
#print axioms laplace_moment
#print axioms clock_time_mass
#print axioms clock_overlap
#print axioms clock_time_density
#print axioms clock_variance
end
end DeSitter.M2
