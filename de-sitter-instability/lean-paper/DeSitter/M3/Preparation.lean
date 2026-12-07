import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- E16. Split the half-line at the common post-switch time R. -/
theorem cap_difference {R : ℝ} (hR : 1 ≤ R) (P : ℂ) (G b A T U : ℝ → ℂ)
    (split : ∀ t ∈ Ioc 1 R, A t = P-U t)
    (off : ∀ t ∈ Ioi R, G t = 1 ∧ U t = T t)
    (hprod : IntervalIntegrable (fun t => G t*b t) volume 1 R)
    (htail : IntegrableOn (fun t => G t*b t*U t) (Ioi 1)) :
    -(∫ t in (1:ℝ)..R, G t*b t*A t) - (-(∫ t in Ioi R, b t*T t)) =
      (∫ t in Ioi (1:ℝ), G t*b t*U t)-P*(∫ t in (1:ℝ)..R, G t*b t) := by
  have hloc := intervalIntegrable_iff_integrableOn_Ioc_of_le hR |>.mpr
    (htail.mono_set (show Ioc 1 R ⊆ Ioi 1 from fun _ hx => hx.1))
  have hs := intervalIntegral.integral_interval_add_Ioi htail (htail.mono_set (Ioi_subset_Ioi hR))
  have ha : (∫ t in (1:ℝ)..R, G t*b t*A t) =
      (∫ t in (1:ℝ)..R, P*(G t*b t)-G t*b t*U t) := by
    rw [intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx; dsimp only; rw [split x hx]; ring
  have hb : (∫ t in Ioi R, G t*b t*U t) = ∫ t in Ioi R, b t*T t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx; simp [(off x hx).1,(off x hx).2]
  rw [ha, intervalIntegral.integral_sub (hprod.const_mul P) hloc, intervalIntegral.integral_const_mul, ← hs, hb]
  ring

/-- Integral normalization of the complementary error function. -/
def gaussianTail (q : ℝ) := (2/sqrt π)*(∫ t in Ioi q, exp (-(t^2)))

/-- E10. Positive- and reflected negative-transfer halves of the flat-density window. -/
theorem gaussian_window {a Δ : ℝ} (ha : 0<a) (hΔ : 0<Δ) :
    let q := a/Δ
    let Z := ((∫ x in Ioi (0:ℝ), exp (-(x^2))) +
      ∫ x in Ioi (0:ℝ), exp (-(x^2)-2*q*x))/sqrt π
    Z = (1+exp (q^2)*gaussianTail q)/2 ∧ 1/2 < Z ∧ Z < 1 := by
  let q := a/Δ
  have hq : 0 < q := div_pos ha hΔ
  let g := fun x : ℝ => exp (-(x^2))
  let w := fun x : ℝ => exp (-(x^2)-2*q*x)
  have hg : IntegrableOn g (Ioi 0) := by simpa [g] using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).integrableOn (s := Ioi 0)
  have hcomp (x : ℝ) : w x = exp (q^2)*g (x+q) := by
    dsimp [w,g]; rw [← exp_add]; congr 1; ring
  have hwlt (x : ℝ) (hx : x ∈ Ioi 0) : w x < g x := by
    apply exp_lt_exp.mpr; nlinarith [mul_pos hq hx]
  have hw : IntegrableOn w (Ioi 0) :=
    hg.mono' (by dsimp [w]; fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact (hwlt x hx).le)
  have pos {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) (hp : ∀ x ∈ Ioi 0, 0 < f x) :
      0 < ∫ x in Ioi (0:ℝ), f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hp x hx).le) h).mpr
    have eq : Function.support f ∩ Ioi 0 = Ioi 0 := by
      ext x; exact ⟨And.right, fun hx => ⟨(hp x hx).ne',hx⟩⟩
    rw [eq]; simp
  have hp := pos hw (fun _ _ => exp_pos _)
  have hd := pos (hg.sub hw) (fun x hx => sub_pos.mpr (hwlt x hx))
  simp only [Pi.sub_apply] at hd
  rw [integral_sub hg hw] at hd
  have piPos := sqrt_pos.mpr pi_pos
  have half : (∫ x in Ioi (0:ℝ), g x) = sqrt π/2 := by simpa [g] using integral_gaussian_Ioi 1
  have shift : (∫ x in Ioi (0:ℝ), w x) = exp (q^2) * ∫ x in Ioi q, g x := by
    simp_rw [hcomp, integral_const_mul]
    have hs := integral_comp_mul_deriv_Ioi (a := (0:ℝ)) (f := fun x : ℝ => x+q)
      (f' := fun _ => (1:ℝ)) (g := g)
    have ig : Integrable g := by simpa [g] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
    simpa [Function.comp_def] using hs (by fun_prop) (tendsto_atTop_add_const_right _ q tendsto_id)
      (fun x _ => ((hasDerivAt_id x).add_const q).hasDerivWithinAt) (by dsimp [g]; fun_prop)
      ig.integrableOn (by simpa [Function.comp_def] using (ig.comp_add_right q).integrableOn (s := Ici 0))
  change ((_+_)/_ = _) ∧ _ ∧ _
  change ((∫ x in Ioi (0:ℝ), g x)+(∫ x in Ioi (0:ℝ), w x))/sqrt π = _ ∧ _
  constructor
  · rw [half,shift]; dsimp [gaussianTail,q,g]; field_simp
  · rw [half] at hd
    change 1/2 < ((∫ x in Ioi (0:ℝ), g x)+_)/_ ∧ ((∫ x in Ioi (0:ℝ), g x)+_)/_ < 1
    rw [half]; constructor
    · apply (lt_div_iff₀ piPos).mpr; linarith
    · apply (div_lt_iff₀ piPos).mpr; linarith


/-- The unfolded flat-density integral, with the positive projection
applied before averaging over the detector's Gaussian bandwidth. -/
theorem projected_window {a Δ : ℝ} (ha : 0<a) (hΔ : 0<Δ) :
    let q := a/Δ
    let Z := (∫ x : ℝ, exp (-(x^2))*exp (-2*q*max (-x) 0))/sqrt π
    Z = (1+exp (q^2)*gaussianTail q)/2 ∧ 1/2<Z ∧ Z<1 := by
  let q := a/Δ
  let f := fun x : ℝ => exp (-(x^2))*exp (-2*q*max (-x) 0)
  have hq : 0<q := div_pos ha hΔ
  have ig : Integrable (fun x : ℝ => exp (-(x^2))) := by simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have h : Integrable f := ig.mono' (by dsimp [f]; fun_prop) (ae_of_all _ fun x => by
    dsimp [f]; rw [abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
    apply mul_le_of_le_one_right (exp_pos _).le
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _)))
  have p : (∫ x in Ioi 0, f x) = ∫ x in Ioi (0:ℝ), exp (-(x^2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x (hx : 0<x); simp [f,max_eq_right (neg_nonpos.mpr hx.le)]
  have n : (∫ x in Iic 0, f x) = ∫ x in Ioi (0:ℝ), exp (-(x^2)-2*q*x) := by
    have neg := integral_comp_neg_Ioi 0 f
    simp only [neg_zero] at neg
    rw [← neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x (hx : 0<x); simp [f,max_eq_left hx.le,← exp_add,sub_eq_add_neg]
  have eq := (intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) h.integrableOn h.integrableOn).symm
  rw [n,p,add_comm] at eq
  dsimp only; change (∫ x, f x)/_ = _ ∧ _ ∧ _
  rw [eq]; exact gaussian_window ha hΔ


/-- The supplied physical input is flat density across a Gaussian window
and an exponential clock. Its normalized projected weight is the integral below. -/
theorem flat_density_calibration {a Δ Z : ℝ} (ha : 0<a) (hΔ : 0<Δ)
    (flatDensityExponentialClock : Z =
      (∫ x : ℝ, exp (-(x^2))*exp (-2*(a/Δ)*max (-x) 0))/sqrt π) :
    Z=(1+exp ((a/Δ)^2)*gaussianTail (a/Δ))/2 ∧ 1/2<Z ∧ Z<1 := by
  rw [flatDensityExponentialClock]; exact projected_window ha hΔ

#print axioms flat_density_calibration

#print axioms projected_window

#print axioms cap_difference
#print axioms gaussian_window
end DeSitter.M3
