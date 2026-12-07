import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- F03. Boundary value and simple-pole coefficient of the chain response. -/
theorem chain_im (k : ℝ) (b : ℂ) (_regular : 1+(k:ℂ)*b ≠ 0) :
    (b/(1+k*b)).im = b.im / ‖1+(k:ℂ)*b‖^2 := by
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

theorem chain_residue (k : ℝ) (B : ℂ → ℂ) (a b' : ℂ) (hk : k ≠ 0)
    (zero : 1+(k:ℂ)*B a = 0) (simple : b' ≠ 0) (dB : HasDerivAt B b' a) :
    Tendsto (fun z => (z-a)*(B z/(1+k*B z))) (𝓝[≠] a) (𝓝 (-1/((k:ℂ)^2*b'))) := by
  have kc : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have dd := ((dB.const_mul (k:ℂ)).const_add 1).tendsto_slope
  have h := (dB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div dd (mul_ne_zero kc simple)
  have val : B a/((k:ℂ)*b') = -1/((k:ℂ)^2*b') := by
    field_simp [kc,simple]; linear_combination zero
  rw [← val]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [slope_fun_def_field,zero,div_div_eq_mul_div]
  ring

/-- F13. The uniform envelope is required only on the support of the smearing. -/
theorem smeared_envelope {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure A) (w : A → ℝ) (f : A → E) (C : ℝ)
    (hw : Integrable w μ) (hf : ∀ᵐ x ∂μ, w x ≠ 0 → ‖f x‖ ≤ C) :
    ‖∫ x, w x • f x ∂μ‖ ≤ (∫ x, |w x| ∂μ)*C := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.abs.mul_const C)
  filter_upwards [hf] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h : w x = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hx h) (abs_nonneg _)

/-- F14. In the supplied Banach history space the geometric inverse yields
a unique closed response and the small-gain bound. -/
theorem feedback_response {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (small : ‖L‖ < 1) (f : E) :
    let V := ∑' n : ℕ, L^n
    (∃! x, x = f + L x) ∧ V f = f + L (V f) ∧ ‖V f‖ ≤ ‖f‖/(1-‖L‖) := by
  let V := ∑' n : ℕ, L^n
  have inv : (1-L)*V = 1 := mul_neg_geom_series L small
  have h := congrArg (fun g : E →L[ℝ] E => g f) inv
  change V f - L (V f) = f at h
  have sol : V f = f + L (V f) := sub_eq_iff_eq_add.mp h
  refine ⟨⟨V f, sol, ?_⟩,sol, (le_div_iff₀ (sub_pos.mpr small)).mpr ?_⟩
  · intro x hx
    have hd : x - V f = L (x - V f) := by
      calc
        x - V f = (f + L x) - (f + L (V f)) := congrArg₂ (· - ·) hx sol
        _ = _ := by rw [map_sub]; abel
    have he := L.le_opNorm (x-V f)
    rw [← hd] at he
    by_contra hn
    have hp : 0 < ‖x - V f‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith [mul_pos (sub_pos.mpr small) hp]
  · have hle := norm_add_le f (L (V f))
    rw [← sol] at hle
    nlinarith [L.le_opNorm (V f)]


/-- A measurable smeared record exists in L¹ and tends to zero with its
uniform envelope. For a signed smearing the prefactor is its L¹ norm. -/
theorem smeared_decay {A E T : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure A) (w : A → ℝ) (f : T → A → E)
    (C : T → ℝ) (L : Filter T) (hw : Integrable w μ)
    (hmeas : ∀ t, AEStronglyMeasurable (fun x => w x • f t x) μ)
    (hf : ∀ t, ∀ᵐ x ∂μ, w x ≠ 0 → ‖f t x‖ ≤ C t) (decay : Tendsto C L (𝓝 0)) :
    (∀ t, Integrable (fun x => w x • f t x) μ) ∧
      Tendsto (fun t => ∫ x, w x • f t x ∂μ) L (𝓝 0) := by
  constructor
  · intro t; apply (hw.abs.mul_const (C t)).mono' (hmeas t)
    filter_upwards [hf t] with x hx
    rw [norm_smul,Real.norm_eq_abs]
    by_cases h : w x=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hx h) (abs_nonneg _)
  · apply squeeze_zero_norm (fun t => smeared_envelope μ w (f t) (C t) hw (hf t))
    simpa using decay.const_mul (∫ x, |w x| ∂μ)

#print axioms smeared_decay

#print axioms chain_im
#print axioms chain_residue
#print axioms smeared_envelope
#print axioms feedback_response
end DeSitter.M3
