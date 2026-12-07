import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

namespace DeSitter.S1
open MeasureTheory Set Real Filter
open scoped Topology

/-- E03. The final local functional may depend on both the coupling and the free state.
The complex kernel includes the mode functions and the volume factor. -/
theorem history_subtraction {T State : Type*} [MeasurableSpace T] (μ : Measure T)
    (localTerm : ℝ → State → ℂ) (state₁ state₂ : State) (g₁ g₂ : ℝ)
    (hs : state₁ = state₂) (hg : g₁ = g₂) (c : ℂ) (G F : T → ℝ) (K : T → ℂ)
    (hG : Integrable (fun t => (G t : ℂ)^2 * K t) μ)
    (hF : Integrable (fun t => (F t : ℂ)^2 * K t) μ) :
    (localTerm g₁ state₁ + c * ∫ t, (G t:ℂ)^2 * K t ∂μ) -
      (localTerm g₂ state₂ + c * ∫ t, (F t:ℂ)^2 * K t ∂μ) =
      c * ∫ t, ((G t:ℂ)^2 - (F t:ℂ)^2) * K t ∂μ := by
  simp_rw [sub_mul, integral_sub hG hF, hs, hg]
  ring

/-- E09. Project to q ≥ 0 after shifting the clock by the combined transfer. -/
noncomputable def projectedWeight (f : ℝ → ℂ) (ν : ℝ) : ℝ :=
  ∫ q in Ici (0:ℝ), ‖(Ici (0:ℝ)).indicator f (q+ν)‖^2

theorem resonant_weight (f : ℝ → ℂ) (hunit : ∫ q in Ici (0:ℝ), ‖f q‖^2 = 1)
    (E Ω ω : ℝ) :
    ((E-ω+Ω) - (E+0)) = Ω-ω ∧ (ω = Ω → projectedWeight f ((E-ω+Ω)-(E+0)) = 1) := by
  refine ⟨by ring, ?_⟩
  rintro rfl
  rw [show E-ω+ω-(E+0) = 0 by ring, projectedWeight, ← hunit]
  apply setIntegral_congr_fun measurableSet_Ici
  intro q hq
  simp [hq]

/-- Gaussian Fourier integral with angular frequency ν, using the positive phase. -/
noncomputable def switchAmplitude (Δ ν : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp ((-1 / (2*(Δ:ℂ)^2)) * (t:ℂ)^2 + ((ν:ℂ)*Complex.I)*t + 0)

private theorem switchAmplitude_eq {Δ : ℝ} (hd : 0 < Δ) (ν : ℝ) :
    switchAmplitude Δ ν = ((Real.pi:ℂ)*(2*(Δ:ℂ)^2))^(1/2:ℂ) *
      (Real.exp (-(Δ^2*ν^2)/2):ℂ) := by
  have hb : (-1 / (2*(Δ:ℂ)^2)).re < 0 := by
    have e : -1 / (2*(Δ:ℂ)^2) = ((-1 / (2*Δ^2) : ℝ):ℂ) := by push_cast; rfl
    rw [e, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  rw [switchAmplitude, integral_cexp_quadratic hb, Complex.ofReal_exp]
  congr 2
  · field_simp
  · push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]

/-- E11. DC-normalized mixed Fourier product of the actual Gaussian switch. -/
theorem gaussian_pair {Δ : ℝ} (hd : 0 < Δ) (Ω ω : ℝ) :
    let A := fun ν => switchAmplitude Δ ν / switchAmplitude Δ 0
    star (A (Ω-ω)) * A (Ω+ω) = (Real.exp (-(Δ^2*(Ω^2+ω^2))):ℂ) ∧
    star (A (Ω-Ω)) * A (Ω+Ω) = (Real.exp (-2*(Ω*Δ)^2):ℂ) := by
  have dc : ((Real.pi:ℂ)*(2*(Δ:ℂ)^2))^(1/2:ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast (show Real.pi*(2*Δ^2) ≠ 0 by positivity)
  have A (ν : ℝ) : switchAmplitude Δ ν / switchAmplitude Δ 0 =
      (Real.exp (-(Δ^2*ν^2)/2):ℂ) := by
    rw [switchAmplitude_eq hd ν, switchAmplitude_eq hd 0]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one, mul_one]
    exact (mul_div_cancel_left₀ _ dc)
  have pair (w : ℝ) :
      star (switchAmplitude Δ (Ω-w) / switchAmplitude Δ 0) *
        (switchAmplitude Δ (Ω+w) / switchAmplitude Δ 0) =
        (Real.exp (-(Δ^2*(Ω^2+w^2))):ℂ) := by
    rw [A, A]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  exact ⟨pair ω, by rw [pair]; congr 2; ring⟩

/-- E12. Positivity of the displayed coefficient at sufficiently large positive gap. -/
theorem high_gap_sign {c d H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (R : ℝ → ℝ) (hR : ∀ ω > 0, 0 < R ω) :
    ∀ᶠ ω in atTop, 0 < (2*c*Real.cosh (Real.pi*ω/H)+d)*R ω := by
  have lin := tendsto_id.const_mul_atTop (div_pos Real.pi_pos hH)
  have grow := (Real.tendsto_exp_atTop.comp lin).eventually_gt_atTop (-d/c)
  filter_upwards [grow, eventually_gt_atTop (0:ℝ)] with ω he hw
  apply mul_pos _ (hR ω hw)
  change -d/c < Real.exp ((Real.pi/H)*ω) at he
  rw [show Real.pi/H*ω = Real.pi*ω/H by ring] at he
  have h := (div_lt_iff₀ hc).mp he
  rw [Real.cosh_eq]
  nlinarith [mul_pos hc (Real.exp_pos (-(Real.pi*ω/H)))]

/-- E15. Fixed mode weights, including a fixed positive normalization. -/
theorem number_cutoff {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (hST : S ⊆ T) (w : ι → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) :
    (∑ i ∈ S, w i) ≤ ∑ i ∈ T, w i ∧
    ((∑ i ∈ S, w i) < ∑ i ∈ T, w i ↔ ∃ i ∈ T \ S, 0 < w i) := by
  have add := Finset.sum_sdiff hST (f := w)
  have nonneg : ∀ i ∈ T \ S, 0 ≤ w i := fun i hi => hw i (Finset.mem_sdiff.mp hi).1
  constructor
  · linarith [Finset.sum_nonneg nonneg]
  · rw [← Finset.sum_pos_iff_of_nonneg nonneg]
    constructor <;> intro h <;> linarith

/-- Rounded archived inputs, each comparison within a single preparation family. -/
theorem quoted_cutoffs :
    (0.08031551038:ℝ) < 0.13966241928 ∧ (0.13966241928:ℝ) < 0.17730254578 ∧
    (0.08167205:ℝ) < 0.13941193 ∧ (0.29848714:ℝ) < 0.30108557545 ∧
    (0.29719946:ℝ) < 0.29974802974 := by norm_num

#print axioms history_subtraction
#print axioms resonant_weight
#print axioms gaussian_pair
#print axioms high_gap_sign
#print axioms number_cutoff
#print axioms quoted_cutoffs
end DeSitter.S1
