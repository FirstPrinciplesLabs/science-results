import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
open Real MeasureTheory Set Filter
open scoped Topology
namespace DeSitter.M4
noncomputable section

def collar (χ : ℝ → ℝ) (ε z : ℝ) := sqrt ε*(z/ε)*exp (-(z/ε))*χ z

private theorem collar_deriv {χ : ℝ → ℝ} (hc : Differentiable ℝ χ) {ε : ℝ}
    (he : 0 < ε) (z : ℝ) :
    deriv (collar χ ε) z = exp (-(z/ε))/sqrt ε *
      ((1-z/ε)*χ z + ε*(z/ε)*deriv χ z) := by
  have hu := (hasDerivAt_id z).div_const ε
  have h := (((hu.const_mul (sqrt ε)).mul hu.neg.exp).mul (hc z).hasDerivAt).deriv
  change deriv (collar χ ε) z = _ at h
  rw [h]
  simp only [Pi.neg_apply,Pi.mul_apply,id_eq]
  generalize exp (-(z/ε)) = w
  have hp := sqrt_pos.mpr he
  field_simp
  ring_nf
  simp [sq_sqrt he.le]
  ring

theorem collar_traction {χ : ℝ → ℝ} (hc : Differentiable ℝ χ) (h₀ : χ 0 = 1)
    {ε : ℝ} (he : 0 < ε) :
    (deriv (collar χ ε) 0)^2 = 1/ε := by
  simp [collar_deriv hc he,h₀,sq_sqrt he.le]

private def envelope (D x : ℝ) := (4*D^2)*(1+3*x^2)*exp (-2*x)

private theorem envelope_integrable (D : ℝ) : IntegrableOn (envelope D) (Ioi 0) := by
  have i (n : ℕ) : IntegrableOn (fun x : ℝ => x^n*exp (-2*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := 2)
      (by linarith [n.cast_nonneg (α := ℝ)] : -1 < (n:ℝ)) zero_lt_one zero_lt_two
  apply (((i 0).add ((i 2).const_mul 3)).const_mul (4*D^2)).congr
  filter_upwards with x
  simp [envelope]; ring

/-- Uniform squared H¹ norm on the normal half-line. A smooth compact
cutoff supplies D bounding both χ and χ'. -/
theorem collar_energy {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) {D : ℝ}
    (bound : ∀ z ≥ 0, |χ z| ≤ D ∧ |deriv χ z| ≤ D) {ε : ℝ}
    (he : 0 < ε) (hsmall : ε ≤ 1) :
    let e := fun z => (collar χ ε z)^2+(deriv (collar χ ε) z)^2
    IntegrableOn e (Ioi 0) ∧ (∫ z in Ioi (0:ℝ), e z) ≤ ∫ x in Ioi (0:ℝ), envelope D x := by
  intro e
  have hd := hc.differentiable (by norm_num)
  have hD := (abs_nonneg _).trans (bound 0 le_rfl).1
  have cmp (x : ℝ) (hx : 0 < x) : ε * e (ε*x) ≤ envelope D x := by
    obtain ⟨hb,hb'⟩ := bound (ε*x) (mul_pos he hx).le
    have a : |(1-x)*χ (ε*x)+ε*x*deriv χ (ε*x)| ≤ (1+2*x)*D := by
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_pos he,abs_of_pos hx]
      have h1 : |1-x| ≤ 1+x := by rw [abs_le]; constructor <;> linarith
      calc
        _ ≤ (1+x)*D + (1*x)*D := by gcongr
        _ = _ := by ring
    have b : |ε*x*χ (ε*x)| ≤ x*D := by
      rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos hx]
      simpa using mul_le_mul (mul_le_mul_of_nonneg_right hsmall hx.le) hb (abs_nonneg _) (by positivity)
    have eqn : ε*e (ε*x) = exp (-x)^2*(
        (ε*x*χ (ε*x))^2+((1-x)*χ (ε*x)+ε*x*deriv χ (ε*x))^2) := by
      dsimp [e,collar]
      rw [collar_deriv hd he]
      simp [mul_div_cancel_left₀ _ he.ne',div_pow,sq_sqrt he.le,mul_pow]
      field_simp
    rw [eqn, envelope, show -2*x = -x + -x by ring,exp_add]
    have h₁ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr a
    have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr b
    rw [sq_abs] at h₁ h₂
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (sq_nonneg _))
    have ht : x^2+(1+2*x)^2 ≤ 4*(1+3*x^2) := by nlinarith [sq_nonneg (x-1)]
    nlinarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg D) (sq_nonneg (exp (-x))))]
  have ec : Continuous e := by
    have hdc := hc.continuous_deriv le_rfl
    have hχ := hc.continuous
    dsimp [e]; simp_rw [collar_deriv hd he]
    unfold collar
    fun_prop
  have hi : IntegrableOn (fun x => ε*e (ε*x)) (Ioi 0) := by
    apply (envelope_integrable D).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [e]; positivity)]
    exact cmp x hx
  constructor
  · have hs : IntegrableOn (fun x => e (ε*x)) (Ioi 0) volume := by
      simpa [IntegrableOn,← mul_assoc,he.ne'] using hi.const_mul ε⁻¹
    simpa using (integrableOn_Ioi_comp_mul_left_iff e 0 he).mp hs
  · have h := integral_mono_ae hi (envelope_integrable D)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono cmp)
    rw [integral_const_mul,integral_comp_mul_left_Ioi e 0 he] at h
    simpa [smul_eq_mul,← mul_assoc,he.ne'] using h

/-- No fixed multiple of the base energy controls squared normal traction. -/
theorem no_traction_bound {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (h₀ : χ 0 = 1)
    {D : ℝ} (bound : ∀ z ≥ 0, |χ z| ≤ D ∧ |deriv χ z| ≤ D) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      (deriv (collar χ ε) 0)^2 ≤ C*∫ z in Ioi (0:ℝ),
        (collar χ ε z)^2+(deriv (collar χ ε) z)^2 := by
  rintro ⟨C,hC,estimate⟩
  let M := C*(∫ x in Ioi (0:ℝ), envelope D x)
  let ε := 1/(|M|+1)
  have hp : 0 < |M|+1 := by positivity
  have he : 0 < ε := one_div_pos.mpr hp
  have h1 : ε ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [abs_nonneg M])
  have hh := (estimate ε ⟨he,h1⟩).trans
    (mul_le_mul_of_nonneg_left (collar_energy hc bound he h1).2 hC)
  rw [collar_traction (hc.differentiable (by norm_num)) h₀ he] at hh
  change 1/ε ≤ M at hh
  simp [ε] at hh
  linarith [le_abs_self M]

#print axioms no_traction_bound
#print axioms collar_traction
#print axioms collar_energy
end
end DeSitter.M4
