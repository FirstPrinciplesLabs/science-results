import DeSitter.Top10.Residue
import Mathlib.LinearAlgebra.Dimension.Basic

namespace DeSitter.S2

universe u
variable {V W : Type u} [AddCommGroup V] [AddCommGroup W]

section Index
variable {𝕜 : Type*} [Field 𝕜] [Module 𝕜 V] [Module 𝕜 W]

/-- G01. Embed the kernel of the restricted port back into the mode space. -/
theorem dark_subspace (E : Submodule 𝕜 V) (T : V →ₗ[𝕜] W) :
    (LinearMap.ker (T.comp E.subtype)).map E.subtype = E ⊓ LinearMap.ker T := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hE, hT⟩
    exact ⟨⟨v, hE⟩, hT, rfl⟩

/-- G01. The variational negative index is the supremum of dimensions of strictly
negative subspaces. Cardinal rank also allows an infinite-dimensional ambient space. -/
theorem negative_index_le_port_rank (q : V → ℝ) (T : V →ₗ[𝕜] W)
    (nonneg : ∀ v ∈ LinearMap.ker T, 0 ≤ q v) :
    (⨆ N : {S : Submodule 𝕜 V // ∀ v ∈ S, v ≠ 0 → q v < 0},
      Module.rank 𝕜 N.val) ≤ Module.rank 𝕜 (LinearMap.range T) := by
  apply ciSup_le'
  intro N
  let transfer := T.rangeRestrict.comp N.val.subtype
  apply transfer.rank_le_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  change (x : V) = 0
  by_contra hne
  have hT : T x = 0 := congrArg Subtype.val hx
  exact (N.property x x.property hne).not_ge (nonneg x hT)

end Index

variable [Module ℂ V] [Module ℂ W]

/-- G03. All maps here are their values at the chosen spectral parameter. -/
theorem ward_on_mode (s : ℂ) (D : V →ₗ[ℂ] W) (flux energy : V →ₗ[ℂ] ℂ)
    (contact : W →ₗ[ℂ] ℂ) (v : V) (mode : D v = 0)
    (ward : flux + s • energy = contact.comp D) :
    flux v = -s * energy v := by
  have applied := congrArg (fun L : V →ₗ[ℂ] ℂ => L v) ward
  have zero : flux v + s * energy v = 0 := by simpa [mode] using applied
  linear_combination zero

/-- Compose G03 with the previously verified scalar residue cancellation in G04. -/
theorem ward_on_mode_residue (s b κ ref : ℂ) (D : V →ₗ[ℂ] W)
    (flux energy : V →ₗ[ℂ] ℂ) (contact : W →ₗ[ℂ] ℂ) (v : V)
    (mode : D v = 0) (ward : flux + s • energy = contact.comp D)
    (transverse : κ ≠ 0) (visible : ref*b/κ ≠ 0) :
    (flux v*b/κ)/(ref*b/κ) = -s*energy v/ref := by
  apply DeSitter.Top10.ward_residue_ratio _ _ _ _ _ _ _ transverse visible
  rw [ward_on_mode s D flux energy contact v mode ward]
  ring

#print axioms dark_subspace
#print axioms negative_index_le_port_rank
#print axioms ward_on_mode
#print axioms ward_on_mode_residue
end DeSitter.S2
