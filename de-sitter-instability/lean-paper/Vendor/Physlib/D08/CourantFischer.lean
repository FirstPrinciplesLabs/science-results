/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, Claude Opus 4.8
-/
import Vendor.Physlib.CourantFischer
/-!
# Ordered eigenvalue comparison

Ported to Mathlib v4.34.0 for the D08 damping pencil. Source: Physlib
d70acc20677320d37b38e602e331e900466b704d, under
`PhyslibAlpha/Mathematics/TauCeti/`. The selected-span lemmas are from
`Analysis/InnerProductSpace/BasisSpan.lean`, the intersection lemma is from
`LinearAlgebra/Dimension/Submodule.lean`, and the Rayleigh estimates, min–max
witnesses and Weyl bound are from `Analysis/InnerProductSpace/CourantFischer.lean`.
These sources credit Kitware's DKPS formalization (Apache-2.0).
-/

open Module (finrank)
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

namespace LinearMap.IsSymmetric

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

/-- A strictly positive increment on the unit sphere strictly increases every
ordered eigenvalue, also when the eigenvalue is repeated. -/
lemma eigenvalue_strictMono_of_unit
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n)
    (h : ∀ x : E, ‖x‖ = 1 → RCLike.re ⟪T x, x⟫_𝕜 < RCLike.re ⟪S x, x⟫_𝕜)
    (k : Fin n) : hT.eigenvalues hn k < hS.eigenvalues hn k := by
  obtain ⟨V, hVdim, hVlow⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
  obtain ⟨x, hxV, hnx, hup⟩ := hS.exists_unit_vector_re_inner_le_eigenvalue hn k V hVdim
  exact lt_of_le_of_lt (hVlow x hxV hnx) ((h x hnx).trans_le hup)
#print axioms eigenvalue_mono
#print axioms eigenvalue_strictMono_of_unit
#print axioms abs_eigenvalues_sub_le_opNorm

end LinearMap.IsSymmetric
