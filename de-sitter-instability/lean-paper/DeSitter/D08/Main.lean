import DeSitter.D08.OrderedCrossings
import DeSitter.D08.KernelBlocks
import DeSitter.D08.Counting
import DeSitter.D08.ComplexCount

/-! The finite symmetric quadratic-pencil index in §4, items 3.6–3.7. -/
noncomputable section

namespace DeSitter.D08
open Matrix Polynomial
variable {n : Type*} [Fintype n] [DecidableEq n] {M C K : Matrix n n ℝ}

/-- Evaluation after extending the determinant's real coefficients to ℂ gives the
determinant of the complexified pencil at every complex parameter. -/
theorem eval_complex_pencil (M C K : Matrix n n ℝ) (s : ℂ) :
    ((pencilPoly M C K).det.map Complex.ofRealHom).eval s =
      (s^2 • M.map Complex.ofRealHom + s • C.map Complex.ofRealHom +
        K.map Complex.ofRealHom).det := by
  let f := (evalRingHom s).comp (mapRingHom Complex.ofRealHom)
  change f (pencilPoly M C K).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [f, pencilPoly]
  ring

/-- The pencil is regular, including for singular stiffness. -/
theorem det_pencil_ne_zero (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    (pencilPoly M C K).det ≠ 0 := by
  obtain ⟨a, _, ha⟩ := exists_positive_pencil hm hc hk
  intro hz
  have he := congrArg (evalRingHom a) hz
  rw [RingHom.map_zero, RingHom.map_det] at he
  change ((pencilPoly M C K).map (eval a)).det = 0 at he
  rw [eval_pencilPoly] at he
  exact ha.det_pos.ne' he

/-- At a positive parameter, determinant order equals the dimension of the actual kernel. -/
theorem positive_root_order_eq_nullity (hm : M.PosDef) (hc : C.PosSemidef)
    (hk : K.IsHermitian) {a : ℝ} (ha : 0 < a) :
    (pencilPoly M C K).det.rootMultiplicity a =
      Module.finrank ℝ (LinearMap.ker (a^2 • M + a • C + K).toEuclideanLin) := by
  classical
  let h := pencilHermitian hm hc hk a
  rw [pencil_rootMultiplicity M C K hm hc ha h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Module.End.eigenspace_zero]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq
      finrank_euclideanSpace (0 : ℝ)

/-- Algebraic count of positive real determinant roots. -/
theorem positive_root_count (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    ((pencilPoly M C K).det.roots.filter (0 < ·)).card =
      Nat.card {i // hk.eigenvalues₀ i < 0} :=
  (positive_roots_card_of_local_count _ (branch hm hc hk)
    (fun a ha => pencil_rootMultiplicity M C K hm hc ha (pencilHermitian hm hc hk a))).trans
    (ordered_crossing_count hm hc hk)

/-- The open-right-half-plane multiset includes exactly the positive real zeros
embedded in ℂ, with their original algebraic multiplicities. -/
theorem rhp_root_multiset (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    ((pencilPoly M C K).det.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re) =
      ((pencilPoly M C K).det.roots.filter (0 < ·)).map Complex.ofRealHom := by
  apply rhp_roots_of_real
  intro s hs hz
  exact rhp_im_eq_zero hm hc hk hs ((eval_complex_pencil M C K s).symm.trans hz)

/-- Algebraic right-half-plane index of the finite-dimensional damped system. -/
theorem damping_index (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    (((pencilPoly M C K).det.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re)).card =
      Nat.card {i // hk.eigenvalues₀ i < 0} := by
  rw [rhp_root_multiset hm hc hk, Multiset.card_map, positive_root_count hm hc hk]

/-- Replacing a positive-semidefinite Rayleigh damping matrix preserves the index. -/
theorem damping_index_invariant {C' : Matrix n n ℝ} (hm : M.PosDef)
    (hc : C.PosSemidef) (hc' : C'.PosSemidef) (hk : K.IsHermitian) :
    (((pencilPoly M C K).det.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re)).card =
      (((pencilPoly M C' K).det.map Complex.ofRealHom).roots.filter (fun s => 0 < s.re)).card :=
  (damping_index hm hc hk).trans (damping_index hm hc' hk).symm

#print axioms eval_complex_pencil
#print axioms det_pencil_ne_zero
#print axioms positive_root_order_eq_nullity
#print axioms positive_root_count
#print axioms rhp_root_multiset
#print axioms damping_index
#print axioms damping_index_invariant
end DeSitter.D08
