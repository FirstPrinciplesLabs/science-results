import DeSitter.D08.Main

/-! A doubly degenerate positive crossing and a static zero mode in one pencil. -/
noncomputable section
namespace DeSitter.D08.Acceptance
open Matrix Polynomial
open scoped ComplexOrder

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def K : Mat := diagonal ![-1, -1, 0]

theorem hypotheses_and_singularity :
    (1 : Mat).PosDef ∧ (0 : Mat).PosSemidef ∧ K.IsHermitian ∧ K.det = 0 := by
  refine ⟨Matrix.PosDef.one, Matrix.PosSemidef.zero, Matrix.isHermitian_diagonal _, ?_⟩
  simp [K, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Direct spectral check on the static stiffness, independent of the pencil count. -/
theorem stiffness_roots : K.charpoly.roots = ({-1, -1, 0} : Multiset ℝ) := by
  rw [K, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  convert Polynomial.roots_multiset_prod_X_sub_C ({-1, -1, 0} : Multiset ℝ) using 2
  simp
  ring

/-- The first two coordinate directions cross together at one. -/
theorem matrix_at_one :
    ((1 : ℝ)^2 • (1 : Mat) + (1 : ℝ) • (0 : Mat) + K) = diagonal ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [K, Matrix.one_apply, Matrix.diagonal]

abbrev p : ℝ[X] := (pencilPoly (1 : Mat) 0 K).det

theorem determinant_factorization :
    p = (X - 1)^2 * (X + 1)^2 * X^2 := by
  simp [p, pencilPoly, K, Matrix.det_fin_three, Matrix.diagonal]
  ring

/-- The full root multiset keeps the double zero at the boundary. -/
theorem all_roots : p.roots = ({1, 1, -1, -1, 0, 0} : Multiset ℝ) := by
  rw [determinant_factorization]
  convert Polynomial.roots_multiset_prod_X_sub_C ({1, 1, -1, -1, 0, 0} : Multiset ℝ) using 2
  simp
  ring

theorem positive_roots : p.roots.filter (0 < ·) = {1, 1} := by
  rw [all_roots]
  norm_num [Multiset.filter_singleton]

theorem root_orders :
    p.rootMultiplicity 1 = 2 ∧ p.rootMultiplicity 0 = 2 ∧
      (p.roots.filter (0 < ·)).card = 2 := by
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, positive_roots, all_roots]
  norm_num

/-- Apply the general index and kernel theorems to the same singular data. -/
theorem index_and_nullity :
    Nat.card {i // (Matrix.isHermitian_diagonal ![(-1 : ℝ), -1, 0]).eigenvalues₀ i < 0} = 2 ∧
      Module.finrank ℝ (LinearMap.ker ((1 : ℝ)^2 • (1 : Mat) + (1 : ℝ) • (0 : Mat) + K).toEuclideanLin) = 2 ∧
      (p.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re) = {1, 1} := by
  obtain ⟨hm, hc, hk, _⟩ := hypotheses_and_singularity
  refine ⟨(positive_root_count hm hc hk).symm.trans root_orders.2.2,
    (positive_root_order_eq_nullity hm hc hk (a := 1) (by norm_num)).symm.trans root_orders.1, ?_⟩
  rw [rhp_root_multiset hm hc hk]
  change (p.roots.filter (0 < ·)).map Complex.ofRealHom = _
  simp [positive_roots]

#print axioms hypotheses_and_singularity
#print axioms stiffness_roots
#print axioms matrix_at_one
#print axioms determinant_factorization
#print axioms all_roots
#print axioms positive_roots
#print axioms root_orders
#print axioms index_and_nullity
end DeSitter.D08.Acceptance
