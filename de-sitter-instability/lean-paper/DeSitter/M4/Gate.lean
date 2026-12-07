import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Real Filter MeasureTheory Set
namespace DeSitter.M4

/-- Applies to either square root, in particular to the continued branch. -/
theorem strip_imag_bound {B s E : ℝ} (hs : 0 < s) {z : ℂ}
    (root : z^2 = ((E:ℂ) + s*Complex.I)^2 + (B:ℂ)^2) : |z.im| ≤ s := by
  have hr := congrArg Complex.re root
  have hi := congrArg Complex.im root
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hprod : z.re*z.im = E*s := by linarith
  have hsq := congrArg (fun u : ℝ => u^2) hprod
  have h : (z.im^2-s^2)*(z.re^2+s^2) = -(B^2*s^2) := by nlinarith [hsq, hr]
  have hle : z.im^2 ≤ s^2 := by
    by_contra! hgt
    have := mul_pos (sub_pos.mpr hgt) (show 0 < z.re^2+s^2 by positivity)
    nlinarith [sq_nonneg (B*s)]
  exact (sq_le_sq.mp hle).trans_eq (abs_of_pos hs)

/-- The joint law contains the normalized spectral weight of Aψ and the
successful gate. Reflection flips d, preserving the energy marginal. -/
theorem gate_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (reflect : Ω ≃ᵐ Ω) (even : MeasurePreserving reflect μ μ)
    (d E : Ω → ℝ) (z : Ω → ℂ) {B s W ratio : ℝ} (hs : 0 < s) (_hB : s < B)
    (hW : 0 ≤ W) (width : ∀ᵐ x ∂μ, |d x| ≤ W)
    (root : ∀ᵐ x ∂μ, (z x)^2 = ((E x:ℂ)+s*Complex.I)^2+(B:ℂ)^2)
    (symm : ∀ᵐ x ∂μ, d (reflect x) = -d x ∧ z (reflect x) = z x)
    (meas : AEStronglyMeasurable (fun x => d x*(z x).im) μ)
    (domain_parity : ratio = ∫ x, exp (-(d x*(z x).im)) ∂μ) :
    1 ≤ ratio ∧ ratio ≤ cosh (s*W) := by
  let u := fun x => d x*(z x).im
  have bnd : ∀ᵐ x ∂μ, |u x| ≤ s*W := by
    filter_upwards [width,root] with x hd hr
    simpa [u,abs_mul,mul_comm] using mul_le_mul hd (strip_imag_bound hs hr)
      (abs_nonneg _) hW
  have integ (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ)
      (hb : ∀ᵐ x ∂μ, |f x| ≤ s*W) : Integrable (fun x => exp (f x)) μ :=
    (integrable_const (exp (s*W))).mono' (continuous_exp.comp_aestronglyMeasurable hf)
      (hb.mono fun x hx => by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans hx))
  have hp := integ u meas bnd
  have hn := integ (fun x => -u x) meas.neg (by simpa using bnd)
  have paired : (∫ x, exp (u x) ∂μ) = ∫ x, exp (-u x) ∂μ := by
    rw [← even.integral_comp' (fun x => exp (u x))]
    apply integral_congr_ae
    filter_upwards [symm] with x hx
    simp [u,hx.1,hx.2]
  have avg : (∫ x, cosh (u x) ∂μ) = ratio := by
    simp only [Real.cosh_eq, div_eq_mul_inv]
    rw [integral_mul_const, integral_add hp hn, paired, domain_parity]
    dsimp [u]; ring
  have hc : Integrable (fun x => cosh (u x)) μ := by
    simp only [Real.cosh_eq,div_eq_mul_inv]
    exact (hp.add hn).mul_const _
  rw [← avg]
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (1:ℝ)) hc (fun x => one_le_cosh (u x))
  · simpa using integral_mono_ae hc (integrable_const (cosh (s*W)))
      (bnd.mono fun x hx => cosh_le_cosh.mpr (hx.trans (le_abs_self _)))

/-- With the normalized reference spectral weight of Aψ, the zero-amplitude
set is null. In a centered parity state the mean of this squared amplitude
ratio is the gated variance divided by the reference variance. -/
theorem fourier_gate_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (reflect : Ω ≃ᵐ Ω) (even : MeasurePreserving reflect μ μ)
    (d E : Ω → ℝ) (z before after : Ω → ℂ) {B s W : ℝ}
    (hs : 0 < s) (hB : s < B) (hW : 0 ≤ W) (width : ∀ᵐ x ∂μ, |d x| ≤ W)
    (root : ∀ᵐ x ∂μ, (z x)^2 = ((E x:ℂ)+s*Complex.I)^2+(B:ℂ)^2)
    (symm : ∀ᵐ x ∂μ, d (reflect x) = -d x ∧ z (reflect x) = z x)
    (meas : AEStronglyMeasurable (fun x => d x*(z x).im) μ)
    (active : ∀ᵐ x ∂μ, before x ≠ 0)
    (fourier_domain : ∀ᵐ x ∂μ, after x =
      Complex.exp (Complex.I*z x*(d x:ℂ)/2)*before x) :
    1 ≤ (∫ x, ‖after x‖^2/‖before x‖^2 ∂μ) ∧
      (∫ x, ‖after x‖^2/‖before x‖^2 ∂μ) ≤ cosh (s*W) := by
  apply gate_variance μ reflect even d E z hs hB hW width root symm meas
  apply integral_congr_ae
  filter_upwards [active,fourier_domain] with x hb hh
  rw [hh,norm_mul,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hb)),
    Complex.norm_exp,sq,← Real.exp_add]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- A null readout obeys the multiplier identity for every energy and gate
time. The proposed unit lower bound on the variance ratio then fails. -/
theorem null_gate_readout (z : ℂ) (d : ℝ) :
    (0:ℂ) = Complex.exp (Complex.I*z*(d:ℂ)/2)*0 ∧ ¬ (1 ≤ (0:ℝ)/0) := by
  simp

/-- The principal square root is holomorphic throughout the open strip,
and its restriction at height s obeys the bound used by the gate. -/
theorem continued_root {B s : ℝ} (hs : 0 < s) (_hB : s < B) :
    let b := fun w : ℂ => (w^2+(B:ℂ)^2)^(1/2:ℂ)
    DifferentiableOn ℂ b {w | |w.im| < B} ∧
    ∀ E : ℝ, |(b ((E:ℂ)+s*Complex.I)).im| ≤ s := by
  intro b
  constructor
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.cpow_const (by fun_prop)
    left
    change |w.im| < B at hw
    have hsq := sq_lt_sq.mpr (lt_of_lt_of_le hw (le_abs_self B))
    simp [sq,Complex.mul_re] at *
    nlinarith [sq_nonneg w.re]
  · intro E
    apply strip_imag_bound (B := B) (E := E) hs
    dsimp [b]
    rw [← Complex.cpow_mul_nat]
    norm_num

#print axioms continued_root
#print axioms null_gate_readout
#print axioms fourier_gate_bound
#print axioms strip_imag_bound
#print axioms gate_variance
end DeSitter.M4
