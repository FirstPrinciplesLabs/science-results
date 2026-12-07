import DeSitter.M1.Pencil
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Polynomial.Roots

namespace DeSitter.M1
open Matrix Polynomial Unitary
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix polynomial with constant, linear and quadratic coefficients. -/
def quadratic (A B M : Matrix n n ℝ) : Matrix n n ℝ[X] :=
  fun i j => C (A i j) + X*C (B i j) + X^2*C (M i j)

private theorem eval_quadratic (A B M : Matrix n n ℝ) (x : ℝ) :
    (quadratic A B M).det.eval x = (A + x • B + x^2 • M).det := by
  change (evalRingHom x) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [quadratic, smul_eq_mul]; ring

/-- Strip one X from each row in the kernel of the diagonal constant term.
Nonzero-eigenvalue rows force the complementary coordinates of any residual
null vector to vanish. Positivity of B then excludes a residual null vector. -/
private theorem diagonal_order (d : n → ℝ) (B M : Matrix n n ℝ) (hb : B.PosDef) :
    (quadratic (diagonal d) B M).det.rootMultiplicity 0 =
      Fintype.card {i // d i = 0} := by
  classical
  let P := quadratic (diagonal d) B M
  let e (i : n) : ℝ[X] := if d i = 0 then X else 1
  let R : Matrix n n ℝ[X] := fun i j =>
    if d i = 0 then C (B i j) + X*C (M i j) else P i j
  have fac : P = diagonal e * R := by
    ext i j : 1
    rw [diagonal_mul]
    by_cases h : d i = 0
    · simp [e,R,h,P,quadratic,diagonal_apply]; ring
    · simp [e,R,h]
  have nonzero : (R.map (eval 0)).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr h
    have row (i : n) : (∑ j, eval 0 (R i j)*v j) = 0 := congrFun he i
    have kernel_row (i : n) (h : d i = 0) : (B *ᵥ v) i = 0 := by
      simpa [mulVec,dotProduct,Matrix.map_apply,R,h] using row i
    have regular_row (i : n) (h : d i ≠ 0) : v i = 0 := by
      have hh : d i*v i = 0 := by
        simpa [mulVec,dotProduct,Matrix.map_apply,R,h,P,quadratic, diagonal_apply] using row i
      exact (mul_eq_zero.mp hh).resolve_left h
    apply (hb.dotProduct_mulVec_pos hv).ne'
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : d i = 0
    · simp [kernel_row i h]
    · simp [regular_row i h]
  have eval_ne : eval 0 R.det ≠ 0 := by
    change evalRingHom 0 _ ≠ _
    rw [RingHom.map_det]; exact nonzero
  have hR : R.det ≠ 0 := by intro h; simp [h] at eval_ne
  have hpow : (diagonal e).det = X ^ Fintype.card {i // d i = 0} := by
    simp [det_diagonal,e,← Finset.prod_filter,Fintype.card_subtype]
  change P.det.rootMultiplicity 0 = _
  rw [fac,det_mul,hpow,mul_comm]
  simpa [rootMultiplicity_eq_zero (show ¬IsRoot R.det 0 from eval_ne)] using
    (rootMultiplicity_mul_X_sub_C_pow (a := (0:ℝ)) (n := Fintype.card {i // d i = 0}) hR)

/-- Kernel-adapted order without an assumed basis, factorization, or simple
crossing. The positive first variation may couple kernel and complement. -/
theorem hermitian_crossing_order (A B M : Matrix n n ℝ) (ha : A.IsHermitian) (hb : B.PosDef) :
    (quadratic A B M).det.rootMultiplicity 0 = Fintype.card n - A.rank := by
  classical
  let U := ha.eigenvectorUnitary
  let T := conjStarAlgAut ℝ (Matrix n n ℝ) (star U)
  have diag : T A = diagonal ha.eigenvalues := by
    simpa [T,U,Function.comp_def] using ha.conjStarAlgAut_star_eigenvectorUnitary
  have pos : (T B).PosDef := hb.conjTranspose_mul_mul_same
    (B := (U : Matrix n n ℝ)) (mulVec_injective_of_isUnit Unitary.isUnit_coe)
  have inv (Z : Matrix n n ℝ) : (T Z).det = Z.det := by
    change ((star (U : Matrix n n ℝ)) * Z * U).det = Z.det
    rw [det_mul,det_mul,mul_right_comm,← det_mul,Unitary.coe_star_mul_self,det_one,one_mul]
  have congruence : (quadratic A B M).det = (quadratic (T A) (T B) (T M)).det := by
    apply Polynomial.funext
    intro x
    rw [eval_quadratic,eval_quadratic,← inv (A + x • B + x^2 • M)]
    simp only [map_add,map_smul]
  rw [congruence,diag,diagonal_order _ _ _ pos,ha.rank_eq_card_non_zero_eigs]
  rw [Fintype.card_subtype_compl (fun i => ha.eigenvalues i = 0)]
  have hle := Fintype.card_subtype_le (fun i => ha.eigenvalues i = 0)
  omega

/-- Algebraic multiplicity of the original unshifted Rayleigh determinant
at any strictly positive s, even when K itself is singular. -/
theorem rayleigh_determinant_order (M D K : Matrix n n ℝ) (hm : M.PosDef)
    (hd : D.PosSemidef) (hk : K.IsHermitian) {s : ℝ} (hs : 0 < s) :
    (quadratic K D M).det.rootMultiplicity s =
      Fintype.card n - (s^2 • M + s • D + K).rank := by
  let A := s^2 • M + s • D + K
  let B := (2*s) • M + D
  have hA : A.IsHermitian := ((hm.1.smul (k := s^2) rfl).add (hd.1.smul (k := s) rfl)).add hk
  have hB : B.PosDef := DeSitter.Merge.crossing_form_pos hm hd hs
  have shift : (quadratic K D M).det.comp (X + C s) = (quadratic A B M).det := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp,eval_add,eval_X,eval_C,eval_quadratic]
    congr 1
    unfold A B
    ext i j
    simp [smul_eq_mul]; ring
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity (t := s)]
  rw [shift]
  exact hermitian_crossing_order A B M hA hB

#print axioms hermitian_crossing_order
#print axioms rayleigh_determinant_order
end
end DeSitter.M1
