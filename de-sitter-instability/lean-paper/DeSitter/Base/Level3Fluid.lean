import DeSitter.Base.VerifiedAlgebra
import Mathlib.Analysis.Calculus.Gradient.Basic

namespace DeSitter.Fluid
open DeSitter.Algebra

/-- Convert the gravity and vacuum terms to the density convention in the spectrum. -/
theorem density_conversion {G M R ρ ρΛ H : ℝ} (hR : 0 < R) (hG : 0 < G)
    (hΛ : 0 < ρΛ) (hm : M = 4 * Real.pi * R^3 * ρ / 3)
    (hH : H^2 = 8 * Real.pi * G * ρΛ / 3) :
    2*G*M/R^3 = 8*Real.pi*G*ρ/3 ∧ (2*G*M/R^3)/H^2 = ρ/ρΛ := by
  have h : 2*G*M/R^3 = 8*Real.pi*G*ρ/3 := by rw [hm]; field_simp; ring
  exact ⟨h, by rw [h, hH]; field_simp⟩

/-- Eliminate the surface displacement and matched potential from the linear Euler equation. -/
theorem surface_frequency {G R ρ H χ η δΦ ωsq : ℝ} (ℓ : ℕ) (hR : 0 < R)
    (hχ : χ ≠ 0) (hη : η = ℓ / R * χ)
    (hΦ : δΦ = -(4 * Real.pi * G * ρ) * R / (2 * ℓ + 1) * η)
    (hEuler : ωsq * χ = (4 * Real.pi * G * ρ / 3 - H^2) * R * η + δΦ) :
    ωsq = (8 * Real.pi * G * ρ / 3) * ℓ * (ℓ - 1 : ℝ) / (2 * ℓ + 1) - ℓ * H^2 := by
  apply mul_right_cancel₀ hχ
  rw [hEuler, hΦ, hη]
  field_simp
  ring

/-- The dimensional expression in the outline reduces to the exact frequency
used by the existing threshold and mode-count theorems. -/
theorem normalized_frequency {G M R ρ ρΛ H : ℝ} (ℓ : ℕ)
    (hR : 0 < R) (hG : 0 < G) (hΛ : 0 < ρΛ)
    (hm : M = 4 * Real.pi * R^3 * ρ / 3) (hH : H^2 = 8 * Real.pi * G * ρΛ / 3) :
    ((2*G*M/R^3) * ℓ * (ℓ - 1 : ℝ) / (2*ℓ + 1) - ℓ*H^2) / H^2 =
      frequencySq (ρ/ρΛ) ℓ := by
  have hh : 0 < H^2 := by rw [hH]; positivity
  rw [← (density_conversion hR hG hΛ hm hH).2]
  have hn : H ≠ 0 := fun h => by simp [h] at hh
  unfold frequencySq
  field_simp [hn]

/-- A real degree-one solid harmonic is linear, χ(x) = d ⋅ x.
Its displacement ∇χ is the same translation vector at every point. -/
theorem dipole_translation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d x : E) : HasGradientAt (fun y => inner ℝ d y) d x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  exact ((InnerProductSpace.toDual ℝ E) d).hasFDerivAt

/-- Nonnegative central pressure is necessary for
nonnegativity throughout the closed ball. The free-surface profile is T3's input. -/
theorem hydrostatic_bound {G R ρ ρΛ : ℝ} (hG : 0 < G) (hR : 0 < R) (hρ : 0 < ρ)
    (hp : ∀ r ∈ Set.Icc 0 R,
      0 ≤ (2 * Real.pi * G / 3) * ρ * (ρ - 2 * ρΛ) * (R^2 - r^2)) :
    2 * ρΛ ≤ ρ := by
  have hc := hp 0 ⟨le_rfl, hR.le⟩
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hc
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * Real.pi * G / 3 * ρ)).mp
    ((mul_nonneg_iff_of_pos_right (sq_pos_of_pos hR)).mp hc))

#print axioms density_conversion
#print axioms surface_frequency
#print axioms normalized_frequency
#print axioms dipole_translation
#print axioms hydrostatic_bound
end DeSitter.Fluid
