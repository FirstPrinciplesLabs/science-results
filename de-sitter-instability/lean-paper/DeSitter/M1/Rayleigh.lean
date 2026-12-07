import DeSitter.M1.Multiplicity
import Mathlib.Analysis.Matrix.Order

namespace DeSitter.M1
open Matrix Filter Module
open scoped Topology InnerProductSpace
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {M D K : Matrix n n ℝ} (hm : M.PosDef) (hd : D.PosSemidef) (hk : K.IsHermitian)
include hm hd hk
theorem rayleigh_symmetric (s : ℝ) : (s^2 • M + s • D + K).IsHermitian :=
  ((hm.1.smul (k := s^2) rfl).add (hd.1.smul (k := s) rfl)).add hk

/-- The index theorem for Mathlib's decreasing enumeration of the actual
matrix eigenvalues. Simultaneous zeros are counted once per branch. -/
theorem rayleigh_matrix_index :
    let eigen := fun (i : Fin (Fintype.card n)) (s : ℝ) => (rayleigh_symmetric hm hd hk s).eigenvalues₀ i
    (∀ i, Continuous (eigen i) ∧ StrictMonoOn (eigen i) (Set.Ici 0) ∧ ∀ᶠ t in atTop, 0 < eigen i t) ∧
    Nat.card {v : Fin (Fintype.card n) × ℝ // 0 < v.2 ∧ eigen v.1 v.2 = 0} =
      Nat.card {i : Fin (Fintype.card n) // hk.eigenvalues₀ i < 0} ∧
    ∀ s > 0, (quadratic K D M).det.rootMultiplicity s =
      Nat.card {i : Fin (Fintype.card n) // eigen i s = 0} := by
  classical
  dsimp only
  let op (A : Matrix n n ℝ) := A.toEuclideanLin.toContinuousLinearMap
  have hm' := isSymmetric_toEuclideanLin_iff.mpr hm.isHermitian
  have hd' := isSymmetric_toEuclideanLin_iff.mpr hd.isHermitian
  have hk' := isSymmetric_toEuclideanLin_iff.mpr hk
  have mass (v : EuclideanSpace ℝ n) (hv : v ≠ 0) : 0 < ⟪op M v,v⟫_ℝ := by
    simpa [op, EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] using
      hm.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hv)
  have damp (v : EuclideanSpace ℝ n) : 0 ≤ ⟪op D v,v⟫_ℝ := by
    simpa [op, EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] using
      hd.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  let dim := finrank_euclideanSpace (𝕜 := ℝ) (ι := n)
  have bridge (i : Fin (Fintype.card n)) (s : ℝ) :
      (rayleigh_symmetric hm hd hk s).eigenvalues₀ i =
      ordered (M := op M) (C := op D) (K := op K) hm' hd' hk' (Fin.cast dim.symm i) s := by
    let p := s^2 • M + s • D + K
    have maps : p.toEuclideanLin = ((pencil (op M) (op D) (op K) s) : _ →ₗ[ℝ] _) := by
      simp [p, pencil, op, map_smul]
    change (isSymmetric_toEuclideanLin_iff.mpr (rayleigh_symmetric hm hd hk s)).eigenvalues dim i = _
    rw [LinearMap.IsSymmetric.eigenvalues_cast _ dim rfl dim.symm i]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr maps _ _ rfl) _
  have branches (i : Fin (Fintype.card n)) :
      Continuous (fun s => (rayleigh_symmetric hm hd hk s).eigenvalues₀ i) ∧
      StrictMonoOn (fun s => (rayleigh_symmetric hm hd hk s).eigenvalues₀ i) (Set.Ici 0) ∧
      ∀ᶠ t in atTop, 0 < (rayleigh_symmetric hm hd hk t).eigenvalues₀ i := by
    simp_rw [bridge]
    exact ⟨ordered_continuous hm' hd' hk' _,ordered_strict hm' hd' hk' mass damp _,
      ordered_eventually_pos hm' hd' hk' mass damp _⟩
  refine ⟨branches, ?_, ?_⟩
  · have atzero : (rayleigh_symmetric hm hd hk 0).eigenvalues₀ = hk.eigenvalues₀ := by
      have e : (0:ℝ)^2 • M + (0:ℝ) • D + K = K := by simp
      exact LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin e) _ _ _
    rw [← atzero]
    apply DeSitter.Merge.positive_crossing_count (fun i s => (rayleigh_symmetric hm hd hk s).eigenvalues₀ i)
    · exact fun i => (branches i).1.continuousOn
    · exact fun i => (branches i).2.1
    · exact fun i => ((eventually_ge_atTop (0:ℝ)).and (branches i).2.2).exists
  · intro s hs
    rw [rayleigh_determinant_order M D K hm hd hk hs,(rayleigh_symmetric hm hd hk s).rank_eq_card_non_zero_eigs]
    rw [Fintype.card_subtype_compl (fun i => (rayleigh_symmetric hm hd hk s).eigenvalues i = 0)]
    rw [Nat.sub_sub_self (Fintype.card_subtype_le _)]
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Fintype.equivOfCardEq (α := Fin (Fintype.card n))
      (Fintype.card_fin _)).symm (fun _ => Iff.rfl)

/-- Total positive-root count, summing the algebraic multiplicities of the
determinant polynomial over its distinct positive real roots. -/
theorem positive_determinant_count :
    let p := (quadratic K D M).det
    (∑ x ∈ p.roots.toFinset with 0 < x, p.rootMultiplicity x) =
      Nat.card {i : Fin (Fintype.card n) // hk.eigenvalues₀ i < 0} := by
  classical
  let p := (quadratic K D M).det
  let roots := p.roots.toFinset.filter (0 < ·)
  let branch (i : Fin (Fintype.card n)) (x : ℝ) := (rayleigh_symmetric hm hd hk x).eigenvalues₀ i
  let Fiber (x : ℝ) := {i : Fin (Fintype.card n) // branch i x = 0}
  let Hits := {v : Fin (Fintype.card n) × ℝ // 0 < v.2 ∧ branch v.1 v.2 = 0}
  obtain ⟨_,count,order⟩ := rayleigh_matrix_index hm hd hk
  have root (v : Hits) : v.val.2 ∈ roots := by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_,v.property.1⟩
    apply Multiset.count_pos.mp
    rw [Polynomial.count_roots]
    change 0 < (quadratic K D M).det.rootMultiplicity v.val.2
    rw [order v.val.2 v.property.1, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨v.val.1,v.property.2⟩⟩
  let partition : (Σ z : ↥roots, Fiber z) ≃ Hits :=
    { toFun := fun ⟨z,i⟩ => ⟨(i.val,z.val),(Finset.mem_filter.mp z.property).2,i.property⟩
      invFun := fun v => ⟨⟨v.val.2,root v⟩,⟨v.val.1,v.property.2⟩⟩
      left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
      right_inv := fun ⟨⟨_,_⟩,_,_⟩ => rfl }
  change (∑ x ∈ roots, p.rootMultiplicity x) = _
  calc
    _ = ∑ x : ↥roots, Nat.card (Fiber x) := by
      rw [Finset.sum_coe_sort roots (fun x => Nat.card (Fiber x))]; apply Finset.sum_congr rfl
      intro x hx
      exact order x (Finset.mem_filter.mp hx).2
    _ = Nat.card Hits := (Nat.card_sigma.symm).trans (Nat.card_congr partition)
    _ = _ := count

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- No nonreal root in the open right half-plane for the complexification
of the very same real matrices used by the count. -/
theorem rayleigh_rhp_real {z : ℂ} (hz : 0 < z.re)
    (root : (z^2 • M.map Complex.ofReal + z • D.map Complex.ofReal + K.map Complex.ofReal).det = 0) :
    z.im = 0 := by
  have comm : Function.Semiconj Complex.ofReal star star := fun x => by simp
  have psd (A : Matrix n n ℝ) (h : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    rw [hB]
    change ((Bᴴ * B).map Complex.ofRealHom).PosSemidef
    rw [Matrix.map_mul]
    change ((Bᴴ.map Complex.ofReal) * (B.map Complex.ofReal)).PosSemidef
    rw [conjTranspose_map _ comm]
    exact posSemidef_conjTranspose_mul_self _
  have pm : (M.map Complex.ofReal).PosDef := (psd M hm.posSemidef).posDef_iff_det_ne_zero.mpr (by
    change (Complex.ofRealHom.mapMatrix M).det ≠ 0
    rw [← Complex.ofRealHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hm.det_pos.ne')
  exact DeSitter.Merge.rhp_root_real pm (psd D hd) (hk.map _ comm) hz root

#print axioms rayleigh_rhp_real
#print axioms positive_determinant_count
#print axioms rayleigh_matrix_index
end
end DeSitter.M1
