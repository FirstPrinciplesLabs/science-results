import DeSitter.M2.Clock
import DeSitter.M2.Resonance
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

open MeasureTheory Real Set Filter Polynomial
open scoped Topology
namespace DeSitter.M2
noncomputable section

private def damped (b : ℝ) (P D : ℝ[X]) (x : ℝ) :=
  exp (-b*x)*P.eval x / D.eval x

private def differentiated (b : ℝ) (P D : ℝ[X]) :=
  (P.derivative-C b*P)*D-P*D.derivative

private lemma damped_deriv (b : ℝ) (P D : ℝ[X]) {x : ℝ} (hn : D.eval x ≠ 0) :
    HasDerivAt (damped b P D) (damped b (differentiated b P D) (D^2) x) x := by
  convert ((((hasDerivAt_id x).const_mul (-b)).exp.mul (P.hasDerivAt x)).div (D.hasDerivAt x) hn) using 1
  · rfl
  · simp [damped,differentiated]; ring

private lemma poly_decay {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    IntegrableOn (fun x => exp (-b*x)*P.eval x) (Ioi 0) ∧
    Tendsto (fun x => exp (-b*x)*P.eval x) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    have hi : IntegrableOn (fun x : ℝ => x^n*exp (-b*x)) (Ioi 0) :=
      .of_integral_ne_zero (by rw [laplace_moment hb]; positivity)
    have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) b hb).const_mul c
    simpa [IntegrableOn,Polynomial.eval_monomial,Real.rpow_natCast,mul_comm,mul_assoc,mul_left_comm]
      using And.intro (hi.const_mul c) lim
  | add P Q hP hQ =>
    simpa [IntegrableOn,Pi.add_def,Polynomial.eval_add,mul_add] using And.intro (hP.1.add hQ.1) (hP.2.add hQ.2)

private lemma rational_data {b d : ℝ} (hb : 0 < b) (P D : ℝ[X]) (hd : 0 < d)
    (lower : ∀ x, d ≤ D.eval x) :
    HalfACData (fun x => (damped b P D x : ℂ))
      (fun x => (damped b (differentiated b P D) (D^2) x : ℂ)) := by
  have analytic (P D : ℝ[X]) (d : ℝ) (hd : 0 < d) (hD : ∀ x, d ≤ D.eval x) :
      IntegrableOn (damped b P D) (Ioi 0) ∧ Tendsto (damped b P D) atTop (𝓝 0) := by
    obtain ⟨hi,lim⟩ := poly_decay hb P
    have hinv x : ‖(D.eval x)⁻¹‖ ≤ d⁻¹ := by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hd.trans_le (hD x)))]
      exact inv_anti₀ hd (hD x)
    constructor
    · exact hi.mul_bdd ((D.continuous.inv₀ fun x => (hd.trans_le (hD x)).ne').aestronglyMeasurable)
        (ae_of_all _ hinv) (c := d⁻¹) |>.congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
        (g := fun x => ‖exp (-b*x)*P.eval x‖*d⁻¹) (by simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp lim).mul_const d⁻¹)
      rw [damped,div_eq_mul_inv,norm_mul]; exact mul_le_mul_of_nonneg_left (hinv _) (norm_nonneg _)
  have base := analytic P D d hd lower
  have next := analytic (differentiated b P D) (D^2) (d^2) (by positivity)
    (fun x => by rw [eval_pow]; gcongr; exact lower x)
  have hn x := (hd.trans_le (lower x)).ne'
  refine ⟨fun R _ => ?_,ae_of_all _ (fun x _ => ?_),Complex.ofRealCLM.integrable_comp base.1,
    Complex.ofRealCLM.integrable_comp next.1,?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn
    apply Complex.ofRealCLM.contDiff.comp
    have poly (A : ℝ[X]) : ContDiff ℝ 1 (fun x : ℝ => A.eval x) := by simpa using (A.contDiff_aeval (𝕜 := ℝ) (n := 1))
    exact ((contDiff_const.mul contDiff_id).exp.mul (poly P)).div (poly D) hn
  · exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (damped_deriv b P D (hn x))
  · simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp base.2

/-- Endpoint regularity and the exact bare coefficient for the resonance,
uniformly for all positive parameters (the centre E₀ is arbitrary). -/
theorem resonance_regularity {Z Λ E₀ γ : ℝ} (hZ : 0 < Z) (hΛ : 0 < Λ) (hγ : 0 < γ) :
    ∃ p q : ℝ → ℂ, HalfACData (fun x => (resonance Z Λ E₀ γ x : ℂ)) p ∧
      HalfACData p q ∧ p 0 = (1/(Z*(E₀^2+γ^2)) : ℝ) := by
  let D : ℝ[X] := C Z*((X-C E₀)^2+C (γ^2))
  let b := Λ⁻¹
  have hb : 0 < b := inv_pos.mpr hΛ
  have hd : 0 < Z*γ^2 := by positivity
  have low x : Z*γ^2 ≤ D.eval x := by simp [D]; nlinarith [mul_nonneg hZ.le (sq_nonneg (x-E₀))]
  have a := rational_data hb X D hd low
  have a' := rational_data hb (differentiated b X D) (D^2) (sq_pos_of_pos hd)
    (fun x => by rw [eval_pow]; gcongr; exact low x)
  have eq (x : ℝ) : damped b X D x = resonance Z Λ E₀ γ x := by
    simp [damped,resonance,D,b,div_eq_mul_inv,mul_comm]
  simp_rw [eq] at a
  refine ⟨_,_,a,a',?_⟩
  have h := damped_deriv b X D (x := 0) ((hd.trans_le (low 0)).ne')
  have e := (resonance_endpoint (Λ := Λ) (E₀ := E₀) hZ hγ).2.1
  exact_mod_cast (h.congr_of_eventuallyEq (.of_forall fun x => (eq x).symm)).unique e

theorem resonance_bare_tail {Z Λ E₀ γ : ℝ} (hZ : 0 < Z) (hΛ : 0 < Λ) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => t^4*‖halfTransform (fun x => (resonance Z Λ E₀ γ x : ℂ)) t‖^2)
      (cocompact ℝ) (𝓝 ((1/(Z*(E₀^2+γ^2)))^2)) := by
  obtain ⟨p,q,h,h',hp⟩ := resonance_regularity (E₀ := E₀) hZ hΛ hγ
  simpa only [hp,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    bare_survival h h' (by simp [resonance])

#print axioms resonance_regularity
#print axioms resonance_bare_tail
end
end DeSitter.M2
