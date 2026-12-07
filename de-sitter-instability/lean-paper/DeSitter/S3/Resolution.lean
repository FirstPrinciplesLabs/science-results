import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

namespace DeSitter.S3
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section

def resolutionKernel (w x : ℝ) := 2*w^3/(π*(w^2+x^2)^2)

/-- Mass and first absolute moment of the explicit C03 time kernel. -/
theorem resolution_moments {w : ℝ} (hw : 0 < w) :
    (∫ x, resolutionKernel w x) = 1 ∧
    (∫ x, resolutionKernel w x * |x|) = 2*w/π := by
  let D := fun x : ℝ => w^2+x^2
  have pd x : 0 < D x := by dsimp [D]; positivity
  have der x : HasDerivAt D (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add (w^2) using 1 <;> first | rfl | norm_num
  have invlim : Tendsto (fun x => (D x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have ratio : Tendsto (fun x : ℝ => x / D x) atTop (𝓝 0) := by
    apply squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun x hx => div_nonneg hx (pd x).le) _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [div_le_iff₀ (pd x), ← div_eq_inv_mul, le_div_iff₀ hx]
    dsimp [D]
    nlinarith [sq_nonneg w]
  let F := fun x : ℝ => (arctan (x/w)+w*(x/D x))/π
  have dF x : HasDerivAt F (resolutionKernel w x) x := by
    convert ((((hasDerivAt_id x).div_const w).arctan.add
      (((hasDerivAt_id x).fun_div (der x) (pd x).ne').const_mul w)).div_const π) using 1 <;> first | rfl | skip
    dsimp [resolutionKernel, D]
    field_simp
    ring
  have Flim : Tendsto F atTop (𝓝 ((π/2)/π)) := by
    have arc := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hw)
    simpa [F] using (arc.add (ratio.const_mul w)).div_const π
  have halfMass := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ)) (fun x _ => dF x)
    (fun x _ => by dsimp [resolutionKernel]; positivity) Flim
  let G := fun x : ℝ => (-w^3/π)/D x
  have dG x : HasDerivAt G (resolutionKernel w x*x) x := by
    convert (hasDerivAt_const x (-w^3/π)).fun_div (der x) (pd x).ne' using 1
    dsimp [resolutionKernel,D]
    field_simp
    ring
  have Glim : Tendsto G atTop (𝓝 0) := by
    change Tendsto (fun x => (-w^3/π)/D x) atTop (𝓝 0)
    simp_rw [div_eq_mul_inv]
    simpa only [mul_zero] using invlim.const_mul (-w^3*π⁻¹)
  have halfMoment := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ)) (fun x _ => dG x)
    (fun x hx => mul_nonneg (by dsimp [resolutionKernel]; positivity) hx.out.le) Glim
  have even (x : ℝ) : resolutionKernel w |x| = resolutionKernel w x := by simp [resolutionKernel]
  constructor
  · have mass := integral_comp_abs (f := resolutionKernel w)
    simp only [even, halfMass] at mass
    rw [mass]
    dsimp [F, D]
    simp
    field_simp
  · have moment := integral_comp_abs (f := fun x => resolutionKernel w x*x)
    simp only [even,halfMoment] at moment
    rw [moment]
    dsimp [G,D]
    field_simp
    ring

/-- C04. Uniform error at every clock reading, with the sharp first-moment
constant. Boundedness is expressed by a single global bound on |Q|. -/
theorem clock_resolution {w L : ℝ} (hw : 0 < w) (Q : ℝ → ℝ) {B : ℝ}
    (bound : ∀ x, |Q x| ≤ B) (lip : ∀ x y, |Q x-Q y| ≤ L*|x-y|) (t : ℝ) :
    |(∫ x, resolutionKernel w x * Q (t-x)) - Q t| ≤ 2*w*L/π := by
  obtain ⟨mass,moment⟩ := resolution_moments hw
  have ki : Integrable (resolutionKernel w) := .of_integral_ne_zero (by rw [mass]; norm_num)
  have mi : Integrable (fun x => resolutionKernel w x*|x|) :=
    .of_integral_ne_zero (by rw [moment]; positivity)
  have hL : 0 ≤ L := by have h := lip 1 0; norm_num at h; exact (abs_nonneg _).trans h
  have lips : LipschitzWith ⟨L,hL⟩ Q := LipschitzWith.of_dist_le_mul fun x y => lip x y
  have iq : Integrable (fun x => resolutionKernel w x*Q (t-x)) :=
    ki.mul_bdd (lips.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x => bound _)
  have ic := ki.mul_const (Q t)
  have eq : (∫ x, resolutionKernel w x * Q (t-x))-Q t =
      ∫ x, resolutionKernel w x*Q (t-x)-resolutionKernel w x*Q t := by
    rw [integral_sub iq ic, integral_mul_const, mass, one_mul]
  rw [eq, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, L*(resolutionKernel w x*|x|) := by
      apply integral_mono (iq.sub ic).norm (mi.const_mul L)
      intro x
      have hp : 0 ≤ resolutionKernel w x := by unfold resolutionKernel; positivity
      change ‖resolutionKernel w x*Q (t-x)-resolutionKernel w x*Q t‖ ≤ _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hp]
      have e := lip (t-x) t
      rw [show t-x-t = -x by ring, abs_neg] at e
      nlinarith [mul_le_mul_of_nonneg_left e hp]
    _ = _ := by rw [integral_const_mul, moment]; ring

#print axioms resolution_moments
#print axioms clock_resolution
end
end DeSitter.S3
