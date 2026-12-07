import Mathlib.Analysis.Fourier.Convolution
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


open ComplexConjugate ContinuousLinearMap
open scoped FourierTransform Convolution

/-- G06. The two vectors give explicit positive Gram completions. -/
theorem gram_diagonal :
    ∃ A B : Matrix Bool Bool ℝ, A.PosSemidef ∧ B.PosSemidef ∧
      (∀ i, A i i=B i i) ∧ A true false ≠ B true false := by
  let v : Bool → ℝ := fun _ => 1
  let w : Bool → ℝ := fun i => if i then 1 else -1
  refine ⟨_,_,Matrix.posSemidef_vecMulVec_self_star v,Matrix.posSemidef_vecMulVec_self_star w,?_,?_⟩
  · intro i; cases i <;> norm_num [Matrix.vecMulVec,v,w]
  · norm_num [Matrix.vecMulVec,v,w]

def reflectedAdjoint (f : ℝ → ℂ) (x : ℝ) := conj (f (-x))
def autoCorrelation (f : ℝ → ℂ) := f ⋆[mul ℂ ℂ] reflectedAdjoint f

private lemma fourier_reflect (f : ℝ → ℂ) (ω : ℝ) :
    𝓕 (fun x => f (-x)) ω = 𝓕 f (-ω) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_neg_eq_self (fun v : ℝ => Complex.exp (↑(-2*π*v*ω)*Complex.I) • f (-v))]
  simp [mul_neg,neg_mul]

private lemma fourier_adjoint (f : ℝ → ℂ) (ω : ℝ) :
    𝓕 (reflectedAdjoint f) ω = conj (𝓕 f ω) := by
  change 𝓕 (fun x => (fun y => conj (f y)) (-x)) ω = _
  rw [fourier_reflect (fun y => conj (f y)) ω,Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  apply integral_congr_ae; filter_upwards with x
  have two : conj (2:ℂ) = 2 := map_ofNat _ _
  simp [smul_eq_mul,← Complex.exp_conj,mul_neg,neg_mul,two]

private lemma adjoint_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (reflectedAdjoint f) := by
  have h : Integrable (fun x => f (-x)) := hf.comp_neg
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h

private lemma auto_transform {f : ℝ → ℂ} (hf : Integrable f) (ω : ℝ) :
    𝓕 (autoCorrelation f) ω = (Complex.normSq (𝓕 f ω) : ℂ) := by
  rw [autoCorrelation,Real.fourier_mul_convolution_eq hf (adjoint_integrable hf),
    fourier_adjoint,Complex.mul_conj]

/-- The two conjugate frequency channels have the sum of a spectrum and
its reflection. Mathlib uses cycles per unit log momentum. -/
theorem gram_spectrum {f : ℝ → ℂ} (hf : Integrable f) (ω : ℝ) :
    let D := fun ξ => Complex.normSq (𝓕 f ξ)+Complex.normSq (𝓕 f (-ξ))
    𝓕 (autoCorrelation f) ω + 𝓕 (autoCorrelation (fun x => f (-x))) ω = (D ω:ℂ) ∧
      D (-ω)=D ω ∧ 0≤D ω := by
  dsimp only
  rw [auto_transform hf,auto_transform hf.comp_neg,fourier_reflect,Complex.ofReal_add]
  exact ⟨rfl,by simp [add_comm],add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)⟩


/-- The Fourier transform of the actual sum of autocorrelations for a
log-momentum amplitude and its conjugate, including their relative sign
of frequency. Compact smooth band amplitudes are included in L¹. -/
theorem worldline_spectrum {f : ℝ → ℂ} (hf : Integrable f) (ω : ℝ) :
    𝓕 (autoCorrelation f + autoCorrelation (fun x => conj (f x))) ω =
      ((Complex.normSq (𝓕 f ω)+Complex.normSq (𝓕 f (-ω)) : ℝ) : ℂ) := by
  let g := fun x => conj (f x)
  have ig : Integrable g := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf
  have add (F G : ℝ → ℂ) (hF : Integrable F) (hG : Integrable G) :
      𝓕 (F+G) ω = 𝓕 F ω + 𝓕 G ω := by
    simp only [Real.fourier_eq,Pi.add_apply,smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff _).mpr hF)
      ((Real.fourierIntegral_convergent_iff _).mpr hG)
  have coeff : 𝓕 g ω = conj (𝓕 f (-ω)) := by
    have h := fourier_adjoint (fun x => f (-x)) ω
    have eq : reflectedAdjoint (fun x => f (-x)) = g := by funext x; simp [reflectedAdjoint,g]
    rw [eq,fourier_reflect] at h; exact h
  change 𝓕 (autoCorrelation f + autoCorrelation g) ω = _
  rw [add (autoCorrelation f) (autoCorrelation g) (hf.integrable_convolution (mul ℂ ℂ) (adjoint_integrable hf))
    (ig.integrable_convolution (mul ℂ ℂ) (adjoint_integrable ig)),auto_transform hf,auto_transform ig,coeff]
  simp

#print axioms worldline_spectrum

#print axioms gram_diagonal
#print axioms gram_spectrum
end DeSitter.M3
