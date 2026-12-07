import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Filter Matrix
open scoped Topology ComplexConjugate
namespace DeSitter.M4

/-- Finite final-state sum, for arbitrary complex input superpositions. -/
theorem inclusive_born {ι φ : Type*} [Fintype ι] [Fintype φ]
    (A : Matrix φ ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = (∑ f, Complex.normSq ((A *ᵥ v) f) : ℝ) ∧
    0 ≤ ∑ f, Complex.normSq ((A *ᵥ v) f) := by
  constructor
  · rw [← mulVec_mulVec, dotProduct_mulVec]
    simp only [vecMul_conjTranspose, Complex.ofReal_sum, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_eq_conj_mul_self]
  · exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem dark_final_outcome :
    ∃ a : Fin 2 → ℂ, a 0 = 0 ∧ ∑ f, Complex.normSq (a f) = 1 := by
  exact ⟨![0,1], by simp, by simp [Fin.sum_univ_two]⟩

theorem graph_escape {ι F : Type*} (l : Filter ι) (T : ι → ℝ) (f : ι → F)
    (p : F → ℝ) (signal : ι → ℂ) {C ε ξ H : ℝ} (hC : 0 < C)
    (bound : ∀ᶠ i in l, ‖signal i‖ ≤ C * p (f i) * Real.exp (-(ξ*H*T i)))
    (floor : ∀ᶠ i in l, ε ≤ ‖signal i‖) :
    ∀ᶠ i in l, ε / C * Real.exp (ξ*H*T i) ≤ p (f i) := by
  filter_upwards [bound, floor] with i hb hf
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc
    _ ≤ ‖signal i‖ * Real.exp (ξ*H*T i) := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ ≤ _ := by linarith

theorem graph_escape_at_infinity {ι F : Type*} (l : Filter ι) (T : ι → ℝ) (f : ι → F)
    (p : F → ℝ) (signal : ι → ℂ) {C ε ξ H : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (rate : 0 < ξ*H) (late : Tendsto T l atTop)
    (bound : ∀ᶠ i in l, ‖signal i‖ ≤ C*p (f i)*Real.exp (-(ξ*H*T i)))
    (floor : ∀ᶠ i in l, ε ≤ ‖signal i‖) : Tendsto (fun i => p (f i)) l atTop :=
  tendsto_atTop_mono' l (graph_escape l T f p signal hC bound floor)
    ((Real.tendsto_exp_atTop.comp (late.const_mul_atTop rate)).const_mul_atTop (div_pos hε hC))

#print axioms graph_escape_at_infinity
#print axioms inclusive_born
#print axioms dark_final_outcome
#print axioms graph_escape
end DeSitter.M4
