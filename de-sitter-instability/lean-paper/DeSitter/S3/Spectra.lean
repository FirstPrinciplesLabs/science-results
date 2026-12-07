import DeSitter.Top10.ClockTail
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

namespace DeSitter.S3
open MeasureTheory Real Set Filter Asymptotics
open scoped SchwartzMap FourierTransform Topology
noncomputable section

/-- C01. The undressed response is twice the real part of the positive-phase
angular transform. Mathlib's Fourier transform uses negative phase in cycles. -/
theorem undressed_schwartz (S : 𝓢(ℝ, ℂ)) :
    ∃ R : 𝓢(ℝ, ℝ), (∀ t, R t = 2*(𝓕 (S : ℝ → ℂ) (-(t/(2*π)))).re) ∧
      ∀ p : ℝ, (R : ℝ → ℝ) =O[cocompact ℝ] (fun t => ‖t‖ ^ (-p)) := by
  let scale := (LinearEquiv.smulOfNeZero ℝ ℝ (-(2*π)⁻¹) (neg_ne_zero.mpr (by positivity))).toContinuousLinearEquiv
  let amplitude := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ scale (𝓕 S)
  let R : 𝓢(ℝ, ℝ) := (2:ℝ) • (amplitude.postcompCLM Complex.reCLM)
  refine ⟨R, ?_, fun p => R.isBigO_cocompact_rpow (-p)⟩
  intro t
  change 2*(𝓕 (S : ℝ → ℂ) ((-(2*π)⁻¹)*t)).re = _
  rw [show (-(2*π)⁻¹)*t = -(t/(2*π)) by ring]

def cuspWeight (q : ℝ) := exp (-q)
def cuspSpectrum (ν : ℝ) := exp (-2*|ν|+ν)

private lemma survival (x : ℝ) : ∫ q in Ioi x, cuspWeight q = exp (-x) := by
  simpa [cuspWeight] using integral_exp_mul_Ioi (a := -1) (by norm_num) x

private def foldedExp (a b x : ℝ) := a*exp (-2*x) + b*exp (-3*x)

private lemma fold_deriv (a b x : ℝ) :
    HasDerivAt (foldedExp a b) (foldedExp (-2*a) (-3*b) x) x := by
  convert ((((hasDerivAt_id x).const_mul (-2)).exp.const_mul a).add
    (((hasDerivAt_id x).const_mul (-3)).exp.const_mul b)) using 1 <;> first | rfl | skip
  dsimp [foldedExp]
  ring

private lemma fold_ac (a b : ℝ) : DeSitter.Top10.HalfAC (foldedExp a b) := by
  intro R _
  apply (show ContDiff ℝ 1 (foldedExp a b) by unfold foldedExp; fun_prop).contDiffOn.absolutelyContinuousOnInterval

private lemma fold_integrable (a b : ℝ) : IntegrableOn (foldedExp a b) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul a).add
    ((integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0).const_mul b)

/-- C08. The actual survivor integral enters the operation fold. -/
theorem cusp_operation :
    (∫ q in Ioi (0:ℝ), cuspWeight q) = 1 ∧
    (∀ ν, cuspSpectrum (-ν) = exp (-2*ν)*cuspSpectrum ν) ∧
    2*cuspWeight 0*cuspSpectrum 0 = 2 ∧
    Tendsto (fun s : ℝ => s^2*(∫ x in Ioi (0:ℝ),
      DeSitter.Top10.operationFold cuspWeight cuspSpectrum x*cos (s*x))) (cocompact ℝ) (𝓝 10) := by
  refine ⟨by simp [survival], ?_, by norm_num [cuspWeight,cuspSpectrum], ?_⟩
  · intro ν
    simp only [cuspSpectrum, abs_neg, ← exp_add]
    congr 1
    ring
  · have reg : DeSitter.Top10.HalfW21 (foldedExp 2 2) (foldedExp (-4) (-6)) (foldedExp 8 18) :=
      ⟨fold_ac _ _, fold_ac _ _, ae_of_all _ (fun x _ => by convert fold_deriv 2 2 x using 1; norm_num),
       ae_of_all _ (fun x _ => by convert fold_deriv (-4) (-6) x using 1; norm_num),
       fold_integrable _ _, fold_integrable _ _, fold_integrable _ _⟩
    have lim := DeSitter.Top10.sobolev_cosine_tail reg
    rw [show -(foldedExp (-4) (-6) 0) = 10 by norm_num [foldedExp]] at lim
    apply lim.congr
    intro s
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    simp only [foldedExp, DeSitter.Top10.operationFold, survival, cuspSpectrum, abs_neg, abs_of_pos hx',
      ← exp_add]
    ring_nf

#print axioms undressed_schwartz
#print axioms cusp_operation
end
end DeSitter.S3
