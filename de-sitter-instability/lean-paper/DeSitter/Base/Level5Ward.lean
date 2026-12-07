import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace DeSitter.Ward

/-- Step B in H = 1 units. For the supplied Wick square the inherited expression
contains an extra −q/(48π²). Use the independent q = 4 sum rule as input. -/
theorem inherited_residual_and_correction {F σ bubble : ℝ}
    (ward : (4 - 2*σ)*bubble = 2*F + (σ-2)/(8*Real.pi^2)) :
    let inherited := -2*F + (4-2*σ)*bubble - (σ-2)/(8*Real.pi^2) - 4/(48*Real.pi^2)
    inherited = -1/(12*Real.pi^2) ∧
      ∀ correction : ℝ, inherited + correction = 0 ↔ correction = 1/(12*Real.pi^2) := by
  dsimp
  rw [ward]
  have hπ := Real.pi_pos
  constructor
  · field_simp; ring
  · intro correction
    field_simp
    constructor <;> intro h <;> linarith

#print axioms inherited_residual_and_correction
end DeSitter.Ward
