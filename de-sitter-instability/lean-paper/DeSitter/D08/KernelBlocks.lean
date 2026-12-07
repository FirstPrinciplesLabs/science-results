import DeSitter.Merge.DampingChecks
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Polynomial.Roots

/-! Local determinant order of the symmetric damped pencil at a positive parameter. -/
noncomputable section
namespace DeSitter.D08
open Matrix Polynomial
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual matrix polynomial, before a choice of crossing or basis. -/
def pencilPoly (M G K : Matrix n n ℝ) : Matrix n n ℝ[X] :=
  (X ^ 2 : ℝ[X]) • M.map C + (X : ℝ[X]) • G.map C + K.map C

omit [Fintype n] [DecidableEq n] in
theorem eval_pencilPoly (M G K : Matrix n n ℝ) (s : ℝ) :
    (pencilPoly M G K).map (eval s) = s^2 • M + s • G + K := by
  ext i j
  simp [pencilPoly]
  ring

/-- In eigen-coordinates, partition the indices into the exact zero set of the
diagonal and its complement. The derivative need only have positive-definite
compression to the first block. Here this follows from positivity on the whole space. -/
private theorem diagonal_crossing (d : n → ℝ) (W : Matrix n n ℝ[X])
    (hW : (W.map (eval 0)).PosDef) :
    ((X : ℝ[X]) • W + (diagonal d).map C).det.rootMultiplicity 0 =
      Nat.card {i // d i = 0} := by
  classical
  let Z := {i // d i = 0}
  let N := {i // d i ≠ 0}
  let r := Fintype.card Z
  let k := Fintype.card N
  let e : Fin r ⊕ Fin k ≃ n :=
    ((Fintype.equivFin Z).symm.sumCongr (Fintype.equivFin N).symm).trans
      (Equiv.sumCompl (fun i => d i = 0))
  let z : Fin r → n := fun i => e (.inl i)
  let u : Fin k → n := fun i => e (.inr i)
  have hz (i) : d (z i) = 0 := ((Fintype.equivFin Z).symm i).property
  have hu (i) : d (u i) ≠ 0 := ((Fintype.equivFin N).symm i).property
  have hzi : Function.Injective z := e.injective.comp Sum.inl_injective
  have hui : Function.Injective u := e.injective.comp Sum.inr_injective
  have hzu (i j) : z i ≠ u j := fun h => Sum.inl_ne_inr (e.injective h)
  let T := (X : ℝ[X]) • W + (diagonal d).map C
  let A := W.submatrix z z
  let B := W.submatrix z u
  let L := W.submatrix u z
  let D := T.submatrix u u
  have hA : (A.map (eval 0)).det ≠ 0 := (hW.submatrix hzi).det_pos.ne'
  have hD0 : D.map (eval 0) = diagonal (fun i => d (u i)) := by
    ext i j
    by_cases hij : i = j <;> simp [D, T, hui.eq_iff, hij]
  have hD : (D.map (eval 0)).det ≠ 0 := by
    rw [hD0, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hblocks : T.submatrix e e = fromBlocks ((X : ℝ[X]) • A)
      ((X : ℝ[X]) • B) ((X : ℝ[X]) • L) D := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change X * W (z i) (z j) + C (diagonal d (z i) (z j)) = _
      simp [A, diagonal_apply, hz]
    · change X * W (z i) (u j) + C (diagonal d (z i) (u j)) = _
      simp [B, diagonal_apply_ne _ (hzu i j)]
    · change X * W (u i) (z j) + C (diagonal d (u i) (z j)) = _
      simp [L, diagonal_apply_ne _ (hzu j i).symm]
    · rfl
  change T.det.rootMultiplicity 0 = _
  rw [← det_submatrix_equiv_self e T, hblocks, DeSitter.Merge.crossing_multiplicity A B L D hA hD]
  exact (Nat.card_eq_fintype_card).symm

private theorem eval_det (F : Matrix n n ℝ[X]) (t : ℝ) :
    F.det.eval t = (F.map (eval t)).det := (evalRingHom t).map_det F

/-- At every positive parameter the order of the determinant polynomial equals the
number of zero eigenvalue labels of the real symmetric matrix evaluated there. -/
theorem pencil_rootMultiplicity (M G K : Matrix n n ℝ)
    (hm : M.PosDef) (hc : G.PosSemidef) {a : ℝ} (ha : 0 < a)
    (hP : (a^2 • M + a • G + K).IsHermitian) :
    (pencilPoly M G K).det.rootMultiplicity a =
      Nat.card {i // hP.eigenvalues₀ i = 0} := by
  classical
  let U := hP.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U)
  let Q := (2*a) • M + G
  let W := (φ Q).map C + (X : ℝ[X]) • (φ M).map C
  let d := hP.eigenvalues
  have hdiag : φ (a^2 • M + a • G + K) = diagonal d := by
    simpa [φ, U, d, -Unitary.conjStarAlgAut_apply] using hP.conjStarAlgAut_star_eigenvectorUnitary
  have hdet (A : Matrix n n ℝ) : (φ A).det = A.det := by
    have hunit := congrArg Matrix.det (Unitary.coe_star_mul_self U)
    simp only [det_mul, det_one] at hunit
    dsimp only [φ]
    rw [Unitary.conjStarAlgAut_star_apply, det_mul, det_mul]
    linear_combination A.det * hunit
  have hW (x : ℝ) : W.map (eval x) = φ Q + x • φ M := by
    ext i j
    simp [W]
    exact mul_comm _ _
  have hpos : (W.map (eval 0)).PosDef := by
    rw [hW, zero_smul, add_zero]
    change (star (U : Matrix n n ℝ) * Q * U).PosDef
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff Unitary.isUnit_coe).mpr
      (DeSitter.Merge.crossing_form_pos hm hc ha)
  have htranslate : (pencilPoly M G K).det.comp (X + C a) =
      ((X : ℝ[X]) • W + (diagonal d).map C).det := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_add, eval_X, eval_C, eval_det, eval_pencilPoly, eval_det]
    have hshift : (x+a)^2 • M + (x+a) • G + K =
        x • (Q + x • M) + (a^2 • M + a • G + K) := by
      ext i j
      simp [Q]
      ring
    rw [← hdet ((x+a)^2 • M + (x+a) • G + K), hshift, map_add, map_smul, map_add, map_smul, hdiag]
    congr 1
    rw [← hW]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [rootMultiplicity_eq_rootMultiplicity, htranslate, diagonal_crossing d W hpos]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i => hP.eigenvalues₀ i = 0) e.symm)

#print axioms eval_pencilPoly
#print axioms pencil_rootMultiplicity

end DeSitter.D08
