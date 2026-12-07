import DeSitter.Merge.DampingChecks
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Polynomial.Roots

namespace DeSitter.D08
open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem map_ofReal_conjTranspose (A : Matrix n n ℝ) :
    Aᴴ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem complexPosSemidef {A : Matrix n n ℝ} (h : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.map_mul, map_ofReal_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem complexPosDef {A : Matrix n n ℝ} (h : A.PosDef) :
    (A.map Complex.ofRealHom).PosDef := by
  apply (complexPosSemidef h.posSemidef).posDef_iff_isUnit.mpr
  exact h.isUnit.map Complex.ofRealHom.mapMatrix

/-- Complexification of the real symmetric pencil preserves the hypotheses of the
right-half-plane exclusion theorem. -/
theorem rhp_im_eq_zero {M C K : Matrix n n ℝ} (hm : M.PosDef) (hc : C.PosSemidef)
    (hk : K.IsHermitian) {s : ℂ} (hs : 0 < s.re)
    (hz : (s^2 • M.map Complex.ofRealHom + s • C.map Complex.ofRealHom +
      K.map Complex.ofRealHom).det = 0) : s.im = 0 := by
  apply DeSitter.Merge.rhp_root_real (complexPosDef hm) (complexPosSemidef hc) _ hs hz
  exact (map_ofReal_conjTranspose K).symm.trans (congrArg (·.map Complex.ofRealHom) hk)

/-- If all open-right-half-plane zeros are real, the full multiset of those complex
zeros is exactly the image of the positive real root multiset. -/
theorem rhp_roots_of_real (p : ℝ[X])
    (hreal : ∀ s : ℂ, 0 < s.re → (p.map Complex.ofRealHom).IsRoot s → s.im = 0) :
    (p.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re) =
      (p.roots.filter (0 < ·)).map Complex.ofRealHom := by
  classical
  let q := p.map Complex.ofRealHom
  let f := Complex.ofRealHom
  change q.roots.filter _ = _
  calc
    _ = (q.roots.filter (· ∈ f.range)).filter (fun s => 0 < s.re) := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro s hs
      refine ⟨fun h => ⟨h, s.re, ?_⟩, And.left⟩
      apply Complex.ext
      · rfl
      · exact (hreal s h (Polynomial.isRoot_of_mem_roots hs)).symm
    _ = _ := by
      rw [Polynomial.filter_roots_map_range_eq_map_roots Complex.ofReal_injective,
        Multiset.filter_map]
      exact congrArg (Multiset.map f) (Multiset.filter_congr (fun _ _ => Iff.rfl))

#print axioms rhp_im_eq_zero
#print axioms rhp_roots_of_real
end DeSitter.D08
