import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Vendor.Physlib.CourantFischer

/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, Claude Opus 4.8
-/
/- Selective local port (Apache 2.0), from PhyslibAlpha/Mathematics/TauCeti/
   Analysis/InnerProductSpace/BasisSpan.lean,
   LinearAlgebra/Dimension/Submodule.lean, and
   Analysis/InnerProductSpace/CourantFischer.lean. -/
open Module (finrank)
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

namespace LinearMap.IsSymmetric

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}
/-- Sorted eigenvalues are congruent along an operator equality (the eigenvalue
enumeration depends only on the operator, not on the symmetry proof). -/
lemma eigenvalues_congr {S₁ S₂ : E →ₗ[𝕜] E} (h : S₁ = S₂)
    (hS₁ : S₁.IsSymmetric) (hS₂ : S₂.IsSymmetric) (hn : finrank 𝕜 E = n) :
    hS₁.eigenvalues hn = hS₂.eigenvalues hn := by
  subst h; rfl

/-- The eigenvalue enumeration does not depend on which witness of the dimension indexes
it: two witnesses `finrank 𝕜 E = m` and `finrank 𝕜 E = n` enumerate the same eigenvalues,
read across the induced `Fin m ≃ Fin n`.

Both spellings occur in practice.  A matrix over `Fin n` has
`Matrix.IsHermitian.eigenvalues₀` indexed by `Fin (Fintype.card (Fin n))`, while the
operator theory it is transported to indexes by `Fin n`; `Fintype.card (Fin n) = n` is a
theorem and not definitional, so the two index types are genuinely different. -/
lemma eigenvalues_cast {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {m : ℕ}
    (hm : finrank 𝕜 E = m) (hn : finrank 𝕜 E = n) (hmn : m = n) (i : Fin m) :
    hT.eigenvalues hm i = hT.eigenvalues hn (Fin.cast hmn i) := by
  subst hmn; rfl


end LinearMap.IsSymmetric
