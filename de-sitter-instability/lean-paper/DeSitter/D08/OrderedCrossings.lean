import Vendor.Physlib.D08.CourantFischer
import DeSitter.Merge.DampingChecks
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! The labelled crossings of the sorted eigenvalues of the real quadratic pencil. -/
noncomputable section

namespace DeSitter.D08
open Matrix Filter Topology
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {M C K : Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
theorem pencilHermitian (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) (s : ℝ) :
    (s^2 • M + s • C + K).IsHermitian :=
  ((hm.isHermitian.smul (IsSelfAdjoint.all _)).add
    (hc.isHermitian.smul (IsSelfAdjoint.all _))).add hk

/-- The ith sorted eigenvalue (in descending order), including repeated entries. -/
def branch (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian)
    (i : Fin (Fintype.card n)) (s : ℝ) : ℝ :=
  (pencilHermitian hm hc hk s).eigenvalues₀ i

private theorem continuous_eigenvalues₀ {A : ℝ → Matrix n n ℝ}
    (hA : ∀ s, (A s).IsHermitian) (ha : Continuous A) (i : Fin (Fintype.card n)) :
    Continuous fun s => (hA s).eigenvalues₀ i := by
  let E := EuclideanSpace ℝ n
  let F : Matrix n n ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hF := F.continuous_of_finiteDimensional.comp ha
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := s)) ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hw := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA t)).abs_eigenvalues_sub_le_opNorm
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA s)) finrank_euclideanSpace i
  rw [Real.dist_eq]
  apply hw.trans_lt
  have hh : dist (F (A t)) (F (A s)) < ε := h ht
  rw [dist_eq_norm] at hh
  simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub] using hh

theorem continuous_branch (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian)
    (i : Fin (Fintype.card n)) : Continuous (branch hm hc hk i) :=
  continuous_eigenvalues₀ (pencilHermitian hm hc hk) (by fun_prop) i

theorem strictMonoOn_branch (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian)
    (i : Fin (Fintype.card n)) : StrictMonoOn (branch hm hc hk i) (Set.Ici 0) := by
  intro s hs t _ hst
  let P := fun s : ℝ => s^2 • M + s • C + K
  let H := fun s => Matrix.isSymmetric_toEuclideanLin_iff.mpr (pencilHermitian hm hc hk s)
  refine (H s).eigenvalue_strictMono_of_unit (H t) finrank_euclideanSpace ?_ i
  intro x hx
  have hx' : WithLp.ofLp x ≠ 0 := by
    intro hz
    have : x = 0 := WithLp.ofLp_injective (p := 2) (by simpa using hz)
    simp [this] at hx
  have hinc := (Merge.pencil_increment_pos K hm hc hs hst).dotProduct_mulVec_pos hx'
  change 0 < star (WithLp.ofLp x) ⬝ᵥ ((P t - P s) *ᵥ WithLp.ofLp x) at hinc
  rw [Matrix.sub_mulVec, dotProduct_sub] at hinc
  exact sub_pos.mp hinc

/-- Increasing the damping in Loewner order raises each sorted branch on s ≥ 0. -/
theorem branch_le_of_damping_le {D : Matrix n n ℝ} (hm : M.PosDef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) (hk : K.IsHermitian)
    (hDC : (D - C).PosSemidef) {s : ℝ} (hs : 0 ≤ s) (i : Fin (Fintype.card n)) :
    branch hm hc hk i s ≤ branch hm hd hk i s := by
  let A := s^2 • M + s • C + K
  let B := s^2 • M + s • D + K
  have hBA : (B - A).PosSemidef := by
    convert hDC.smul hs using 1
    dsimp [A, B]
    module
  refine (Matrix.isSymmetric_toEuclideanLin_iff.mpr (pencilHermitian hm hc hk s)).eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (pencilHermitian hm hd hk s)) finrank_euclideanSpace ?_ i
  intro x
  have h := hBA.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  exact sub_nonneg.mp h

private theorem eigenvalues₀_pos_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef)
    (i : Fin (Fintype.card n)) : 0 < hA.isHermitian.eigenvalues₀ i := by
  simpa [Matrix.IsHermitian.eigenvalues] using
    hA.eigenvalues_pos ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)

/-- Positive mass provides a common positive-definite parameter for all branches.
In reciprocal coordinates the rescaled pencil is a continuous perturbation of M. -/
theorem exists_positive_pencil (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (t^2 • M + t • C + K).PosDef := by
  let A := fun u : ℝ => M + u • C + u^2 • K
  have hA (u : ℝ) : (A u).IsHermitian :=
    (hm.isHermitian.add (hc.isHermitian.smul (IsSelfAdjoint.all _))).add
      (hk.smul (IsSelfAdjoint.all _))
  have h0 : (A 0).PosDef := by simpa [A] using hm
  have hall : ∀ᶠ u in 𝓝 0, ∀ i : Fin (Fintype.card n), 0 < (hA u).eigenvalues₀ i := by
    apply eventually_all.mpr
    intro i
    exact (continuous_eigenvalues₀ hA (by dsimp [A]; fun_prop) i).continuousAt.eventually
      (lt_mem_nhds (eigenvalues₀_pos_of_posDef h0 i))
  obtain ⟨u, hu, hp⟩ := hall.exists_gt
  have hAu : (A u).PosDef :=
    (hA u).posDef_iff_eigenvalues_pos.mpr fun i => hp _
  refine ⟨u⁻¹, inv_pos.mpr hu, ?_⟩
  have he : (u⁻¹)^2 • A u = (u⁻¹)^2 • M + u⁻¹ • C + K := by
    dsimp [A]
    rw [smul_add, smul_add, smul_smul, smul_smul]
    rw [show (u⁻¹)^2 * u = u⁻¹ by field_simp [hu.ne'], show (u⁻¹)^2 * u^2 = 1 by field_simp [hu.ne'], one_smul]
  rw [← he]
  exact hAu.smul (sq_pos_of_pos (inv_pos.mpr hu))

theorem eventually_positive_branches (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    ∀ᶠ s : ℝ in atTop, ∀ i, 0 < branch hm hc hk i s := by
  obtain ⟨t, ht, hp⟩ := exists_positive_pencil hm hc hk
  filter_upwards [eventually_ge_atTop t] with s hts i
  exact (eigenvalues₀_pos_of_posDef hp i).trans_le
    ((strictMonoOn_branch hm hc hk i).monotoneOn ht.le (ht.le.trans hts) hts)

@[simp] theorem branch_zero (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian)
    (i : Fin (Fintype.card n)) : branch hm hc hk i 0 = hk.eigenvalues₀ i := by
  unfold branch
  generalize_proofs h
  congr 1
  simp

/-- Each strictly negative stiffness eigenvalue contributes exactly one positive
labelled crossing. The label distinguishes branches at coincident zeros. -/
theorem ordered_crossing_count (hm : M.PosDef) (hc : C.PosSemidef) (hk : K.IsHermitian) :
    Nat.card {v : Fin (Fintype.card n) × ℝ // 0 < v.2 ∧ branch hm hc hk v.1 v.2 = 0} =
      Nat.card {i : Fin (Fintype.card n) // hk.eigenvalues₀ i < 0} := by
  obtain ⟨t, ht, hp⟩ := exists_positive_pencil hm hc hk
  simpa only [branch_zero] using
    Merge.positive_crossing_count (branch hm hc hk) (fun i => (continuous_branch hm hc hk i).continuousOn)
      (strictMonoOn_branch hm hc hk) (fun i => ⟨t, ht.le, eigenvalues₀_pos_of_posDef hp i⟩)

#print axioms continuous_branch
#print axioms strictMonoOn_branch
#print axioms branch_le_of_damping_le
#print axioms exists_positive_pencil
#print axioms eventually_positive_branches
#print axioms ordered_crossing_count

end DeSitter.D08
