import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open Filter MeasureTheory Set Real FourierTransform
open scoped Topology
namespace DeSitter.Cond.E14
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Signal (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure ℝ)

/-- For angular frequency Ω=2πν and unnormalized Fourier measure dΩ,
multiply the energies below by 2π. The derivative amplitude has already
been multiplied by ε. Its components are d=h' and b=iη'h. -/
def wave (U : Signal H ≃ₗᵢ[ℂ] Signal H) (ε y : ℝ) (d b : Signal H) :=
  𝓕 (U ((ε : ℂ) • d + (y : ℂ) • b))

theorem paired_parseval (U V : Signal H ≃ₗᵢ[ℂ] Signal H) (ε y : ℝ) (d b : Signal H) :
    ‖wave U ε y d b‖^2 + ‖wave V ε (-y) d b‖^2 =
      2 * (ε^2*‖d‖^2 + y^2*‖b‖^2) := by
  simp only [wave,Lp.norm_fourier_eq,LinearIsometryEquiv.norm_map,Complex.ofReal_neg,
    neg_smul,←sub_eq_add_neg]
  rw [parallelogram_law_with_norm ℂ, norm_smul,norm_smul,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs]

def band (s : Set ℝ) (v : Signal H) := ∫ x in s, ‖v x‖^2

omit [CompleteSpace H] in
private theorem total (v : Signal H) : ∫ x : ℝ, ‖v x‖^2 = ‖v‖^2 := by
  simp_rw [←inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [L2.inner_def,integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]

omit [CompleteSpace H] in
private lemma bands (v : Signal H) : band (Ioi 0) v + band (Iic 0) v = ‖v‖^2 := by
  rw [←total]
  simpa [band] using integral_add_compl measurableSet_Ioi
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma band_pos (s : Set ℝ) (v : Signal H) : 0 ≤ band s v := integral_nonneg fun _ => sq_nonneg _

/-- U and V implement the pointwise unitary phases e^(±iyη/ε).
The spectral input is vanishing energy on the two wrong half-lines.
The integrability condition is the first plus third occupation moment. -/
theorem weighted_positive_frequency (d b : Signal H)
    (U V : ℝ → ℝ → Signal H ≃ₗᵢ[ℂ] Signal H) (N : ℝ → ℝ)
    (hN : ∀ y ∈ Ioi (0:ℝ), 0 ≤ N y)
    (hmom : IntegrableOn (fun y : ℝ => (y+y^3)*N y) (Ioi 0))
    (hplus : ∀ y > 0, Tendsto (fun ε => band (Iic 0) (wave (U ε y) ε y d b))
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (hminus : ∀ y > 0, Tendsto (fun ε => band (Ioi 0) (wave (V ε y) ε (-y) d b))
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (hmeas : ∀ ε > 0, AEStronglyMeasurable (fun y =>
      y*N y*(band (Ioi 0) (wave (U ε y) ε y d b)+band (Ioi 0) (wave (V ε y) ε (-y) d b)))
      (volume.restrict (Ioi 0))) :
    Tendsto (fun ε => ∫ y in Ioi (0:ℝ), y*N y*
      (band (Ioi 0) (wave (U ε y) ε y d b)+band (Ioi 0) (wave (V ε y) ε (-y) d b)))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in Ioi (0:ℝ), y^3*N y*‖b‖^2)) := by
  let M := 2*(‖d‖^2+‖b‖^2)
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ((y+y^3)*N y)*M)
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hmeas ε hε
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hε h1
    change 0 < ε at hε
    change ε < 1 at h1
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    change 0 < y at hy
    have hp := band_pos (Ioi 0) (wave (U ε y) ε y d b)
    have hn := band_pos (Ioi 0) (wave (V ε y) ε (-y) d b)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [hN y hy])]
    trans y * N y * (2*(ε^2*‖d‖^2+y^2*‖b‖^2))
    · apply mul_le_mul_of_nonneg_left _ (by positivity [hN y hy])
      have h := paired_parseval (U ε y) (V ε y) ε y d b
      linarith [bands (wave (U ε y) ε y d b), bands (wave (V ε y) ε (-y) d b),
        band_pos (Iic 0) (wave (U ε y) ε y d b),band_pos (Iic 0) (wave (V ε y) ε (-y) d b)]
    · unfold M
      have hd : ε^2*‖d‖^2 ≤ ‖d‖^2 := by nlinarith [mul_nonneg (show 0 ≤ 1-ε^2 by nlinarith) (sq_nonneg ‖d‖)]
      have hh := mul_le_mul_of_nonneg_left hd (by positivity [hN y hy] : 0 ≤ 2*y*N y)
      nlinarith [mul_nonneg (show 0 ≤ y^3*N y by positivity [hN y hy]) (sq_nonneg ‖d‖),
        mul_nonneg (show 0 ≤ y*N y by positivity [hN y hy]) (sq_nonneg ‖b‖)]

  · exact hmom.mul_const M
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    change 0 < y at hy
    have hv : Tendsto (fun ε : ℝ => (ε:ℂ) • d + (y:ℂ) • b) (𝓝[>] (0:ℝ)) (𝓝 ((y:ℂ) • b)) := by
      have h := ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).smul_const d).add_const ((y:ℂ) • b)
      simpa using h
    have h := (((hv.norm.pow 2).sub (hplus y hy)).add (hminus y hy)).const_mul (y*N y)
    have val : y*N y*(‖(y:ℂ) • b‖^2-0+0) = y^3*N y*‖b‖^2 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]; ring
    rw [val] at h
    apply h.congr'
    apply Eventually.of_forall
    intro ε
    have e := bands (wave (U ε y) ε y d b)
    simp only [wave,Lp.norm_fourier_eq,LinearIsometryEquiv.norm_map] at e
    dsimp only
    rw [← e]; simp only [wave]; ring

#print axioms paired_parseval
#print axioms weighted_positive_frequency
end
end DeSitter.Cond.E14
