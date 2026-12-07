import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! B07. A finite trace is represented by its complex linear functional, tracial on
products and positive on the C*-positive cone. Its L² seminorm is the square root
of the real part of the quadratic trace pairing. -/
namespace Cond.B07
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

theorem trace_l2_contraction [PartialOrder A] [StarOrderedRing A] (τ : A →ₗ[ℂ] ℂ)
    (_htrace : ∀ x y, τ (x * y) = τ (y * x))
    (hpos : ∀ a : A, 0 ≤ a → 0 ≤ τ a)
    (Φ : A →ₗ[ℂ] A) (hschwarz : ∀ x, star (Φ x) * Φ x ≤ Φ (star x * x))
    (hpres : ∀ x, τ (Φ x) = τ x) (x : A) :
    Real.sqrt (τ (star (Φ x) * Φ x)).re ≤ Real.sqrt (τ (star x * x)).re := by
  apply Real.sqrt_le_sqrt
  have h := (Complex.nonneg_iff.mp (hpos _ (sub_nonneg.mpr (hschwarz x)))).1
  rw [map_sub, Complex.sub_re, hpres] at h
  exact sub_nonneg.mp h

/-- The four histories may act differently on other observables. The physical
input concerns this one record and the common trace in all four branches. -/
theorem same_record_mixed_difference (τ : A →ₗ[ℂ] ℂ) (Q : A)
    (Φ : Bool → Bool → A →ₗ[ℂ] A) (same_record : ∀ i j, τ (Φ i j Q) = τ Q) :
    τ (Φ true true Q) - τ (Φ true false Q) - τ (Φ false true Q) + τ (Φ false false Q) = 0 := by
  simp [same_record]
#print axioms trace_l2_contraction
#print axioms same_record_mixed_difference
end Cond.B07
