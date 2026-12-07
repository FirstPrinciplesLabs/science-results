import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C23. The two real spectral response laws represent stationary Hermitian
pullbacks. Their shared commutator and the reference detailed balance are
physical input. The matched real switch enters through its Fourier power. -/
noncomputable section
namespace Cond.C23
open MeasureTheory Complex
open scoped ComplexConjugate

def amplitude (χ : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, (χ t : ℂ) * Complex.exp (I * (ω : ℂ) * (t : ℂ))

def power (χ : ℝ → ℝ) (ω : ℝ) : ℝ := ‖amplitude χ ω‖ ^ 2

theorem matched_power_even (χ : ℝ → ℝ) (ω : ℝ) : power χ (-ω) = power χ ω := by
  have h : amplitude χ (-ω) = conj (amplitude χ ω) := by
    unfold amplitude
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    simp [← Complex.exp_conj]
  simp [power, h]

def switched (χ : ℝ → ℝ) (change : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∫ ν : ℝ, power χ (ω - ν) * change ν

theorem spectral_defect (β : ℝ) (R R₀ : ℝ → ℝ)
    (hcomm : ∀ ω, R ω - R (-ω) = R₀ ω - R₀ (-ω))
    (hbalance : ∀ ω, R₀ (-ω) = Real.exp (-β * ω) * R₀ ω)
    (χ : ℝ → ℝ) :
    (∀ ω, R (-ω) - R₀ (-ω) = R ω - R₀ ω) ∧
    (∀ ω, R (-ω) - Real.exp (-β * ω) * R ω =
      (1 - Real.exp (-β * ω)) * (R ω - R₀ ω)) ∧
    (∀ ω, switched χ (R - R₀) (-ω) = switched χ (R - R₀) ω) := by
  have he ω : R (-ω) - R₀ (-ω) = R ω - R₀ ω := by linarith [hcomm ω]
  refine ⟨he, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · linarith [he ω, hbalance ω]
  · unfold switched
    rw [← MeasureTheory.integral_neg_eq_self (fun ν : ℝ ↦ power χ (-ω - ν) * (R - R₀) ν)]
    apply integral_congr_ae
    filter_upwards with ν
    simp only [Pi.sub_apply, he, show -ω - -ν = -(ω - ν) by ring, matched_power_even]
#print axioms matched_power_even
#print axioms spectral_defect
end Cond.C23
