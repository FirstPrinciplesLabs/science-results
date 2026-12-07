import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

open Filter
open scoped Topology InnerProductSpace
namespace DeSitter.M2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Vacuum and orthogonal fluctuations, with the covariance identification of
the translated observable supplied explicitly.  Mathlib's inner product is
linear in its second argument. -/
theorem wedge_factorization (Ω : H) (hΩ : ⟪Ω, Ω⟫_ℂ = 1)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hinv : ∀ t, U t Ω = Ω)
    (hmix : ∀ u v : H, ⟪Ω,u⟫_ℂ = 0 → ⟪Ω,v⟫_ℂ = 0 →
      Tendsto (fun t => ⟪u,U t v⟫_ℂ) (cocompact ℝ) (𝓝 0))
    (A B : H →L[ℂ] H) (translated : ℝ → H →L[ℂ] H)
    (hcov : ∀ t, translated t Ω = U t (B Ω)) [CompleteSpace H] :
    Tendsto (fun t => ⟪Ω,A (translated t Ω)⟫_ℂ) (cocompact ℝ)
      (𝓝 (⟪Ω,A Ω⟫_ℂ * ⟪Ω,B Ω⟫_ℂ)) := by
  let u := A.adjoint Ω
  let v := B Ω
  let perp (x : H) := x - ⟪Ω,x⟫_ℂ • Ω
  have orth (x : H) : ⟪Ω,perp x⟫_ℂ = 0 := by simp only [perp,inner_sub_right,inner_smul_right,hΩ,mul_one,sub_self]
  have preserve (t : ℝ) (x : H) : ⟪Ω,U t x⟫_ℂ = ⟪Ω,x⟫_ℂ := by
    nth_rw 1 [← hinv t]
    exact (U t).inner_map_map _ _
  have h := (hmix (perp u) (perp v) (orth u) (orth v)).add_const
    (⟪Ω,A Ω⟫_ℂ * ⟪Ω,B Ω⟫_ℂ)
  rw [zero_add] at h
  apply h.congr
  intro t
  rw [hcov, ← ContinuousLinearMap.adjoint_inner_left A, ← ContinuousLinearMap.adjoint_inner_left A]
  change ⟪perp u,U t (perp v)⟫_ℂ + ⟪u,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ = ⟪u,U t v⟫_ℂ
  simp only [perp,map_sub,map_smul,hinv,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,preserve,hΩ,mul_one]
  ring

/-- A unit-modulus eigenphase cannot survive decay of its diagonal coefficient. -/
theorem mixing_excludes_eigenvector (U : ℝ → H → H) (v : H)
    (hm : Tendsto (fun t => ⟪v,U t v⟫_ℂ) atTop (𝓝 0))
    (χ : ℝ → ℂ) (hu : ∀ t, ‖χ t‖ = 1) (he : ∀ t, U t v = χ t • v) :
    v = 0 := by
  have h := hm.norm
  simp only [he,inner_smul_right,norm_mul,hu,one_mul,norm_zero] at h
  have e := tendsto_nhds_unique tendsto_const_nhds h
  simpa using e

#print axioms wedge_factorization
#print axioms mixing_excludes_eigenvector
end DeSitter.M2
