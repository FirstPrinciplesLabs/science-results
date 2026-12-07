import DeSitter.Base.VerifiedAlgebra

namespace DeSitter.ElasticQuadrupole

/-- U = a s + b s³. A unit surface trace and vanishing tangential stress
give a + b = 1 and 3a + 8b = 0. The associated Stokes pressure is 7b s²
in units of μf/R. These continuum inputs are derived in the report. -/
theorem normal_traction (a b : ℝ) (hTrace : a + b = 1)
    (hShear : 3*a + 8*b = 0) :
    2*(a + 3*b) - 7*b = 19/5 := by
  linarith

/-- Static stiffness in units of ρ H² R from the three surface terms. -/
noncomputable def stiffness (u ζ : ℝ) : ℝ := 19/5*ζ + u/5 - 1

theorem marginal (u ζ : ℝ) :
    stiffness u ζ = 0 ↔ u + 19*ζ = 5 := by
  unfold stiffness
  constructor <;> intro h <;> linarith

theorem fluid_limit (u : ℝ) :
    stiffness u 0 = 0 ↔ DeSitter.Algebra.frequencySq u 2 = 0 := by
  rw [marginal, (DeSitter.Algebra.shape_threshold u 2 (by decide)).1,
    DeSitter.Algebra.threshold_values.1]
  simp

#print axioms normal_traction
#print axioms marginal
#print axioms fluid_limit

end DeSitter.ElasticQuadrupole
