import DeSitter.Base.DampedIndex
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

namespace DeSitter.Merge
open Matrix
open scoped ComplexOrder
variable {n : Type*}

/-- A singular complex pencil in the open right half-plane has real parameter. -/
theorem rhp_root_real [Fintype n] [DecidableEq n] {M C K : Matrix n n ℂ} (hm : M.PosDef) (hc : C.PosSemidef)
    (hk : K.IsHermitian) {s : ℂ} (hs : 0 < s.re)
    (hz : (s^2 • M + s • C + K).det = 0) : s.im = 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have h := congrArg (fun u => star v ⬝ᵥ u) he
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_zero] at h
  have hm' := Complex.pos_iff.mp (hm.dotProduct_mulVec_pos hv)
  have hc' := Complex.nonneg_iff.mp (hc.dotProduct_mulVec_nonneg v)
  have hk' : (star v ⬝ᵥ K *ᵥ v).im = 0 := hk.im_star_dotProduct_mulVec_self v
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, pow_two, Complex.mul_im, ← hm'.2, ← hc'.2, hk',
    Complex.zero_im, mul_zero, add_zero] at hi
  have hp : 0 < 2 * s.re * (star v ⬝ᵥ M *ᵥ v).re + (star v ⬝ᵥ C *ᵥ v).re :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hs) hm'.1) hc'.1
  apply (mul_eq_zero.mp (_ : s.im * (2 * s.re * (star v ⬝ᵥ M *ᵥ v).re +
    (star v ⬝ᵥ C *ᵥ v).re) = 0)).resolve_right hp.ne'
  linarith only [hi]

/-- Strict Loewner increase even when the starting stiffness is singular. -/
theorem pencil_increment_pos {M C : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hm : M.PosDef) (hc : C.PosSemidef) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ((t^2 • M + t • C + K) - (s^2 • M + s • C + K)).PosDef := by
  have h : 0 < t^2 - s^2 := by nlinarith [mul_pos (sub_pos.mpr hst) (show 0 < t+s by linarith)]
  convert (hm.smul h).add_posSemidef (hc.smul (sub_nonneg.mpr hst.le)) using 1; module

/-- The derivative is positive definite on the whole space at each positive crossing. -/
theorem crossing_form_pos {M C : Matrix n n ℝ} (hm : M.PosDef) (hc : C.PosSemidef)
    {s : ℝ} (hs : 0 < s) : ((2*s) • M + C).PosDef :=
  (hm.smul (mul_pos (by norm_num) hs)).add_posSemidef hc

open Polynomial in
/-- At a crossing, use z = s − s₀ and put the kernel first. Removing one
factor z from each kernel row leaves an invertible block-triangular constant
term. This counts determinant multiplicity even for simultaneous crossings. -/
theorem crossing_multiplicity {r k : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ[X]) (B : Matrix (Fin r) (Fin k) ℝ[X])
    (L : Matrix (Fin k) (Fin r) ℝ[X]) (D : Matrix (Fin k) (Fin k) ℝ[X])
    (hA : (A.map (eval 0)).det ≠ 0) (hD : (D.map (eval 0)).det ≠ 0) :
    (fromBlocks ((X : ℝ[X]) • A) ((X : ℝ[X]) • B) ((X : ℝ[X]) • L) D).det.rootMultiplicity 0 = r := by
  let R := fromBlocks A B ((X : ℝ[X]) • L) D
  let J := fromBlocks ((X : ℝ[X]) • (1 : Matrix (Fin r) (Fin r) ℝ[X]))
    (0 : Matrix (Fin r) (Fin k) ℝ[X]) (0 : Matrix (Fin k) (Fin r) ℝ[X]) 1
  have hfac : fromBlocks ((X : ℝ[X]) • A) ((X : ℝ[X]) • B) ((X : ℝ[X]) • L) D = J * R := by
    simp [J, R, fromBlocks_multiply, Matrix.smul_mul]
  have hJ : J.det = X^r := by simp [J]
  have hzero : ((X : ℝ[X]) • L).map (eval 0) = 0 := by ext; simp
  have heval : eval 0 R.det ≠ 0 := by
    change evalRingHom 0 R.det ≠ 0
    rw [RingHom.map_det]
    change ((fromBlocks A B ((X : ℝ[X]) • L) D).map (eval 0)).det ≠ 0
    rw [fromBlocks_map, hzero, det_fromBlocks_zero₂₁]
    exact mul_ne_zero hA hD
  have hR : R.det ≠ 0 := fun h => heval (by rw [h]; simp)
  have hmult := rootMultiplicity_mul_X_sub_C_pow (a := (0 : ℝ)) (n := r) hR
  rw [hfac, det_mul, hJ, mul_comm]
  simpa [rootMultiplicity_eq_zero (show ¬IsRoot R.det 0 from heval)] using hmult

/-- Count labelled zeros, so simultaneous crossings of different branches count
separately. For the pencil, the inputs are the ordered eigenvalues on s ≥ 0. -/
theorem positive_crossing_count [Fintype n] (e : n → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (e i) (Set.Ici 0))
    (hm : ∀ i, StrictMonoOn (e i) (Set.Ici 0))
    (he : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ 0 < e i t) :
    Nat.card {v : n × ℝ // 0 < v.2 ∧ e v.1 v.2 = 0} =
      Nat.card {i : n // e i 0 < 0} := by
  let proj (v : {v : n × ℝ // 0 < v.2 ∧ e v.1 v.2 = 0}) : {i : n // e i 0 < 0} :=
    ⟨v.val.1, by
      have h := hm v.val.1 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr v.property.1.le) v.property.1
      simpa only [v.property.2] using h⟩
  apply Nat.card_congr (Equiv.ofBijective proj ⟨?_, ?_⟩)
  · rintro ⟨⟨i, u⟩, hu, hzero⟩ ⟨⟨j, v⟩, hv, hzero'⟩ hij
    have h : i = j := congrArg Subtype.val hij
    subst j
    have huv : u = v := (hm i).injOn hu.le hv.le (hzero.trans hzero'.symm)
    subst v
    rfl
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht, hpos⟩ := he i
    obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc ht
      ((hc i).mono Set.Icc_subset_Ici_self) (show 0 ∈ Set.Icc (e i 0) (e i t) from ⟨hi.le, hpos.le⟩)
    have hu' : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact hi.ne hzero)
    exact ⟨⟨(i, u), hu', hzero⟩, rfl⟩

/-- Normal modes in coordinates (x,y), with M=I, C=0 and K=diag(-1,1).
The equations are the two rows of P(s)v=0, over the complex numbers. -/
theorem dark_rhp_kernel {s x y : ℂ} (hs : 0 < s.re) (hv : x ≠ 0 ∨ y ≠ 0)
    (hx : (s^2 - 1)*x = 0) (hy : (s^2 + 1)*y = 0) : s = 1 ∧ y = 0 := by
  have hi : s^2 + 1 ≠ 0 := by
    intro h
    have hfactor : (s - Complex.I)*(s + Complex.I) = 0 := by
      linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp hfactor with h | h
    · rw [sub_eq_zero.mp h] at hs; simp at hs
    · rw [eq_neg_of_add_eq_zero_left h] at hs; simp at hs
  have hy0 := (mul_eq_zero.mp hy).resolve_left hi
  have hx0 := hv.resolve_right (not_not.mpr hy0)
  have hfactor : (s-1)*(s+1) = 0 := by
    linear_combination (mul_eq_zero.mp hx).resolve_right hx0
  rcases mul_eq_zero.mp hfactor with h | h
  · exact ⟨sub_eq_zero.mp h, hy0⟩
  · rw [eq_neg_of_add_eq_zero_left h] at hs; norm_num at hs

/-- The first coordinate has an actual growing trajectory and its paired
second coordinate is zero at every time. -/
theorem dark_solution :
    ∃ s : ℝ, 0 < s ∧ DeSitter.Damping.IsSolution 1 0 (-1) (fun t => Real.exp (s*t)) ∧
    StrictMono (fun t : ℝ => Real.exp (s*t)) ∧
    DeSitter.Damping.IsSolution 1 0 1 (fun _ => 0) ∧
    ∀ t : ℝ, (Real.exp (s*t), (0 : ℝ)).2 = 0 := by
  obtain ⟨s, hs, hsol, hmono⟩ := DeSitter.Damping.negative_stiffness_growing_solution
    1 0 (-1) (by norm_num) le_rfl (by norm_num)
  refine ⟨s, hs, hsol, hmono, ⟨contDiff_const, ?_⟩, fun _ => rfl⟩
  have hz : QFTStrings.ClassicalMechanics.NoetherCharge.velocity (fun _ => (0 : ℝ)) =
      fun _ => 0 := funext fun t => (hasDerivAt_const t (0 : ℝ)).deriv
  simp [hz]

#print axioms rhp_root_real
#print axioms pencil_increment_pos
#print axioms crossing_form_pos
#print axioms crossing_multiplicity
#print axioms positive_crossing_count
#print axioms dark_rhp_kernel
#print axioms dark_solution
end DeSitter.Merge
