import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- F04. A once-subtracted Stieltjes law needs only its finite increments. -/
theorem heavy_envelopes (μ : Measure ℝ) (h : ℝ → ℝ) {z : ℝ} (hz : 0<z) (hz4 : z<4)
    (support : ∀ᵐ t ∂μ, 9/4 ≤ t)
    (law : ∀ x ∈ Ioc (0:ℝ) 4, Integrable (fun t : ℝ => x/(t*(t+x))) μ ∧
      h 0-h x = ∫ t, x/(t*(t+x)) ∂μ) :
    h 0-z/4*((9/4+4)/(9/4+z))*(h 0-h 4) ≤ h z ∧ h z ≤ h 0-z/4*(h 0-h 4) := by
  obtain ⟨i4,e4⟩ := law 4 ⟨by norm_num,le_rfl⟩
  obtain ⟨iz,ez⟩ := law z ⟨hz,hz4.le⟩
  have pt (t : ℝ) (ht : 9/4 ≤ t) :
      z/4*(4/(t*(t+4))) ≤ z/(t*(t+z)) ∧
      z/(t*(t+z)) ≤ z/4*((9/4+4)/(9/4+z))*(4/(t*(t+4))) := by
    have hp : 0<t := by linarith
    constructor
    · field_simp; nlinarith [mul_pos hz (sub_pos.mpr hz4)]
    · field_simp
      nlinarith [mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hz4.le)]
  have lo := integral_mono_ae (i4.const_mul (z/4)) iz (support.mono fun t ht => (pt t ht).1)
  have hi := integral_mono_ae iz (i4.const_mul (z/4*((9/4+4)/(9/4+z)))) (support.mono fun t ht => (pt t ht).2)
  simp only [integral_const_mul, ← e4, ← ez] at lo hi
  constructor <;> linarith

/-- Subtract the second Taylor polynomial of the single resolvent at 4.
Changing the quadratic subtraction changes just the contact polynomial. -/
def subKernel (t z : ℂ) := 1/(t+z)-1/(t+4)+(z-4)/(t+4)^2-(z-4)^2/(t+4)^3
def momentKernel (t : ℝ) := 1/(t*(t+4)*(t+10)*(t+18))
def remainderKernel (t : ℝ) (z : ℂ) := 1/((t:ℂ)*(t+4)*(t+10)*(t+z))

private lemma kernel_interp (t : ℝ) (z : ℂ) (ht : 0<t) (hz : (t:ℂ)+z ≠ 0) :
    subKernel t z = (z-4)*((1-z/10)*(subKernel t 0/(-4))+z/10*(subKernel t 10/6)
      -z*(z-10)*remainderKernel t z) := by
  have h0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h4 : (t:ℂ)+4 ≠ 0 := by exact_mod_cast (show t+4 ≠ 0 by linarith)
  have h10 : (t:ℂ)+10 ≠ 0 := by exact_mod_cast (show t+10 ≠ 0 by linarith)
  simp [subKernel,remainderKernel]
  field_simp [h0,h4,h10,hz]; ring

/-- F05. With chi(4)=0 the remaining quadratic contact has the form
(z-4)(a+bz). The identity is undivided, including the gauge node. -/
theorem four_node_interpolation (μ : Measure ℝ) (support : ∀ᵐ t ∂μ, 0<t)
    (a b z : ℂ) (hz : ∀ᵐ (t : ℝ) ∂μ, (t:ℂ)+z ≠ 0)
    (i0 : Integrable (fun t : ℝ => subKernel t 0) μ)
    (i10 : Integrable (fun t : ℝ => subKernel t 10) μ)
    (ir : Integrable (fun t => remainderKernel t z) μ) :
    let χ := fun w => (w-4)*(a+b*w)+∫ t : ℝ, subKernel t w ∂μ
    χ z = (z-4)*((1-z/10)*(χ 0/(-4))+z/10*(χ 10/6)
      -z*(z-10)*(∫ t, remainderKernel t z ∂μ)) := by
  let A : ℂ := (1-z/10)/(-4)
  let B : ℂ := z/10/6
  let C : ℂ := z*(z-10)
  have e : (fun t : ℝ => subKernel t z) =ᵐ[μ] fun t =>
      (z-4)*(A*subKernel t 0+B*subKernel t 10-C*remainderKernel t z) := by
    filter_upwards [support,hz] with t ht h
    rw [kernel_interp t z ht h]; dsimp [A,B,C]; ring
  dsimp only
  have isum : Integrable (fun t : ℝ => A*subKernel t 0+B*subKernel t 10) μ := (i0.const_mul A).add (i10.const_mul B)
  rw [integral_congr_ae e, integral_const_mul, integral_sub isum (ir.const_mul C),
    integral_add (i0.const_mul A) (i10.const_mul B)]
  simp only [integral_const_mul]; dsimp [A,B,C]; ring

/-- The signed third divided difference at 0,4,10,18, evaluated on χ(4)=0. -/
theorem interpolation_moment (μ : Measure ℝ) (support : ∀ᵐ t ∂μ, 0<t)
    (a b : ℂ) (i0 : Integrable (fun t : ℝ => subKernel t 0) μ)
    (i10 : Integrable (fun t : ℝ => subKernel t 10) μ)
    (imom : Integrable momentKernel μ) :
    let χ := fun w => (w-4)*(a+b*w)+∫ t : ℝ, subKernel t w ∂μ
    let M := ∫ t, momentKernel t ∂μ
    0 ≤ M ∧ χ 0/720 - χ 10/(-480) - χ 18/2016 = (M:ℂ) := by
  have e (t : ℝ) : remainderKernel t 18 = (momentKernel t:ℂ) := by
    simp [remainderKernel,momentKernel]
  have hr := four_node_interpolation μ support a b 18
    (support.mono fun t ht => by exact_mod_cast (show t+18 ≠ 0 by linarith)) i0 i10
    (by simp_rw [e]; exact imom.ofReal (𝕜 := ℂ))
  dsimp only at *
  simp only [e,integral_complex_ofReal] at hr
  refine ⟨integral_nonneg_of_ae (support.mono fun t ht => by dsimp [momentKernel]; positivity), ?_⟩
  linear_combination -hr/2016


/-- Finite subtracted response at the zeroth node already controls the
interpolation moment. This comparison applies to the positive total measure. -/
theorem moment_of_finite_node (μ : Measure ℝ) (support : ∀ᵐ t ∂μ, 0<t)
    (i0 : Integrable (fun t : ℝ => subKernel t 0) μ) : Integrable momentKernel μ := by
  apply i0.norm.mono' (by apply Measurable.aestronglyMeasurable; unfold momentKernel; fun_prop)
  filter_upwards [support] with t ht
  have hp : 0<t+4 := by linarith
  have e : subKernel t 0 = ((64/(t*(t+4)^3):ℝ):ℂ) := by
    have hc : (t:ℂ)+4≠0 := by exact_mod_cast hp.ne'
    simp [subKernel]; field_simp [hc,Complex.ofReal_ne_zero.mpr ht.ne']; ring
  rw [e,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by dsimp [momentKernel]; positivity),abs_of_pos (by positivity)]
  dsimp [momentKernel]
  field_simp; nlinarith [sq_nonneg t]

/-- In the non-nodal interpolation formula, convergence at the evaluation
point implies convergence of the remainder by the single-resolvent identity. -/
theorem remainder_of_finite_response (μ : Measure ℝ) (support : ∀ᵐ t ∂μ, 0<t) (z : ℂ)
    (hz : ∀ᵐ (t : ℝ) ∂μ, (t:ℂ)+z≠0) (n0 : z≠0) (n4 : z≠4) (n10 : z≠10)
    (i0 : Integrable (fun t : ℝ => subKernel t 0) μ)
    (i10 : Integrable (fun t : ℝ => subKernel t 10) μ)
    (iz : Integrable (fun t : ℝ => subKernel t z) μ) :
    Integrable (fun t => remainderKernel t z) μ := by
  have h := ((((i0.div_const (-4)).const_mul (1-z/10)).add
    ((i10.div_const 6).const_mul (z/10))).sub (iz.div_const (z-4))).div_const (z*(z-10))
  apply h.congr
  filter_upwards [support,hz] with t ht hne
  change ((_+_)-subKernel t z/(z-4))/(z*(z-10))=_
  apply (div_eq_iff (mul_ne_zero n0 (sub_ne_zero.mpr n10))).mpr
  rw [kernel_interp t z ht hne, mul_div_cancel_left₀ _ (sub_ne_zero.mpr n4)]
  ring


/-- F05 with the physical response supplied as data. A quadratic contact
has three free coefficients before imposing the gauge-node value. -/
theorem subtracted_response (μ : Measure ℝ) (positive_t : ∀ᵐ t ∂μ, 0<t)
    (χ : ℂ → ℂ) (z a b d : ℂ) (offCut : ∀ᵐ (t : ℝ) ∂μ, (t:ℂ)+z≠0)
    (response : ∀ w ∈ ({0,4,10,18,z} : Set ℂ),
      Integrable (fun t : ℝ => subKernel t w) μ ∧
      χ w=d+(w-4)*(a+b*w)+∫ t : ℝ, subKernel t w ∂μ)
    (ward : χ 4=0) :
    let M := ∫ t, momentKernel t ∂μ
    0≤M ∧ χ 0/720-χ 10/(-480)-χ 18/2016=(M:ℂ) ∧
      χ z=(z-4)*((1-z/10)*(χ 0/(-4))+z/10*(χ 10/6)-z*(z-10)*(∫ t, remainderKernel t z ∂μ)) := by
  obtain ⟨i0,e0⟩ := response 0 (by simp)
  obtain ⟨i10,e10⟩ := response 10 (by simp)
  obtain ⟨iz,ez⟩ := response z (by simp)
  have ed := (response 4 (by simp)).2
  simp [subKernel,ward] at ed
  have hd : d=0 := by simpa [eq_comm] using ed
  subst d
  have e18 := (response 18 (by simp)).2
  dsimp only
  have hm := interpolation_moment μ positive_t a b i0 i10 (moment_of_finite_node μ positive_t i0)
  refine ⟨hm.1,?_,?_⟩
  · simpa only [e0,e10,e18,zero_add] using hm.2
  · by_cases h0 : z=0
    · subst z; ring
    by_cases h4 : z=4
    · subst z; rw [ward]; ring
    by_cases h10 : z=10
    · subst z; ring
    rw [ez,e0,e10]; simp only [zero_add]
    exact four_node_interpolation μ positive_t a b z offCut i0 i10
      (remainder_of_finite_response μ positive_t z offCut h0 h4 h10 i0 i10 iz)

#print axioms subtracted_response

#print axioms moment_of_finite_node
#print axioms remainder_of_finite_response

#print axioms heavy_envelopes
#print axioms four_node_interpolation
#print axioms interpolation_moment
end DeSitter.M3
