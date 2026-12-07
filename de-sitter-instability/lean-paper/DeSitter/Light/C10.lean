import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

noncomputable section
namespace Light.C10
open Matrix Set MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def cutoff (u v : ℝ) := max (max 0 (-u)) (max 0 (-v))
def gamma (a u v : ℝ) := Real.exp (-a*(u+v+2*cutoff u v))

/-- The half-line inner product of the shifted exponential clocks, written on
their common support q > max(0,-u,-v). -/
theorem clock_overlap {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    (∫ q in Ioi (cutoff u v), 2*a*(Real.exp (-a*(q+u))*Real.exp (-a*(q+v)))) = gamma a u v := by
  have he q : 2*a*(Real.exp (-a*(q+u))*Real.exp (-a*(q+v))) =
      (2*a*Real.exp (-a*(u+v)))*Real.exp ((-2*a)*q) := by
    rw [mul_assoc (2*a), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -2*a<0)]
  have heq : gamma a u v = Real.exp (-a*(u+v)) * Real.exp ((-2*a)*cutoff u v) := by
    rw [← Real.exp_add]
    unfold gamma
    congr 1
    ring
  rw [heq]
  field_simp

variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℂ
def kernel (a : ℝ) (ν : n → ℝ) : Mat n := of fun i j => (gamma a (ν i) (ν j) : ℂ)

/-- Indicator vectors after the change of variable y=exp(-2aq). -/
private def length (a u : ℝ) := Real.exp ((-2*a)*max 0 (-u))
private def clockVector (a u : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Real.exp (-a*u) : ℂ) • indicatorConstLp 2 (s := Ioc 0 (length a u))
    measurableSet_Ioc (by simp [Real.volume_Ioc]) (1 : ℂ)

omit [Fintype n] [DecidableEq n] in
theorem gram_kernel {a : ℝ} (ha : 0 < a) (ν : n → ℝ) :
    kernel a ν = gram ℂ (fun i => clockVector a (ν i)) := by
  ext i j
  let u := ν i
  let v := ν j
  have hmin : min (length a u) (length a v) = Real.exp ((-2*a)*cutoff u v) := by
    unfold length cutoff
    rcases le_total (max 0 (-u)) (max 0 (-v)) with h|h
    · rw [max_eq_right h,min_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
    · rw [max_eq_left h,min_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
  have hset : Ioc 0 (length a u) ∩ Ioc 0 (length a v) = Ioc 0 (min (length a u) (length a v)) := by
    ext q
    simp [and_assoc, and_left_comm]
  change (gamma a u v : ℂ) = inner ℂ (clockVector a u) (clockVector a v)
  rw [clockVector,clockVector, inner_smul_left, inner_smul_right,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _ (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc]), hset,
    hmin,Real.volume_real_Ioc_of_le (Real.exp_pos _).le,sub_zero]
  simp only [Complex.conj_ofReal]
  have he : gamma a u v = Real.exp (-a*u) * (Real.exp (-a*v) * Real.exp ((-2*a)*cutoff u v)) := by
    unfold gamma
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he, Complex.ofReal_mul, Complex.ofReal_mul]
  rfl

omit [DecidableEq n] in
private theorem psd {a : ℝ} (ha : 0 < a) (ν : n → ℝ) : (kernel a ν).PosSemidef := by
  rw [gram_kernel ha]
  exact posSemidef_gram _ _

private theorem diag_le {a u : ℝ} (ha : 0 < a) : gamma a u u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have : -u ≤ max 0 (-u) := le_max_right _ _
  simp only [cutoff,max_self]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- A diagonal Kraus operator for each row of a finite Gram factor. -/
theorem finite_kraus {a : ℝ} (ha : 0 < a) (ν : n → ℝ) :
    ∃ D : n → Mat n, ∀ X : Mat n, kernel a ν ⊙ X = ∑ l, (D l)ᴴ * X * D l := by
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (psd ha ν).nonneg
  refine ⟨fun l => diagonal (F l), fun X => ?_⟩
  ext i j
  rw [hF]
  simp only [Matrix.sum_apply,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  simp only [hadamard_apply,star_eq_conjTranspose,mul_apply,conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_comm,mul_left_comm]

omit [DecidableEq n] in
/-- id_m ⊗ Φ acts on entries ((b,i),(c,j)) with exactly the original multiplier.
All finite ancillary dimensions are quantified. -/
theorem completely_positive {a : ℝ} (ha : 0 < a) (ν : n → ℝ) {m : Type*} [Fintype m]
    (X : Mat (m × n)) (hX : X.PosSemidef) :
    ((kernel a ν).submatrix Prod.snd Prod.snd ⊙ X).PosSemidef :=
  ((psd ha ν).submatrix Prod.snd).hadamard hX

private theorem block_iff (X : Mat n) :
    (fromBlocks 1 X Xᴴ 1).PosSemidef ↔ ‖X‖ ≤ 1 := by
  let : Invertible (1 : Mat n) := invertibleOne
  rw [PosDef.fromBlocks₁₁ X 1 PosDef.one, inv_one, mul_one, ← Matrix.le_iff,
    ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self X).nonneg,
    l2_opNorm_conjTranspose_mul_self]
  constructor <;> intro h <;> nlinarith [norm_nonneg X, sq_nonneg (‖X‖-1)]

private theorem ball {a : ℝ} (ha : 0 < a) (ν : n → ℝ) (X : Mat n) (hx : ‖X‖ ≤ 1) :
    ‖kernel a ν ⊙ X‖ ≤ 1 := by
  classical
  let f : n ⊕ n → n := Sum.elim id id
  let G := kernel a ν
  let U : Mat (n ⊕ n) := G.submatrix f f + diagonal (fun i => 1-G (f i) (f i))
  have hU : U.PosSemidef := ((psd ha ν).submatrix f).add (posSemidef_diagonal_iff.mpr (fun i => by
    apply sub_nonneg.mpr
    change (gamma a (ν (f i)) (ν (f i)) : ℂ) ≤ 1
    exact_mod_cast diag_le (u := ν (f i)) ha))
  have hG : Gᴴ = G := (psd ha ν).isHermitian
  apply (block_iff _).mp
  have he : U ⊙ fromBlocks 1 X Xᴴ 1 = fromBlocks 1 (G ⊙ X) (G ⊙ X)ᴴ 1 := by
    rw [conjTranspose_hadamard,hG,hadamard_comm Xᴴ G]
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => by_cases h : i=j <;> simp [U,f,one_apply,Matrix.diagonal,submatrix,hadamard_apply,h]
      | inr j => simp [U,f,Matrix.diagonal,submatrix,hadamard_apply]
    | inr i => cases j with
      | inl j => simp [U,f,Matrix.diagonal,submatrix,hadamard_apply]
      | inr j => by_cases h : i=j <;> simp [U,f,one_apply,Matrix.diagonal,submatrix,hadamard_apply,h]
  rw [← he]
  exact hU.hadamard ((block_iff _).mpr hx)

theorem contraction {a : ℝ} (ha : 0 < a) (ν : n → ℝ) (X : Mat n) :
    ‖kernel a ν ⊙ X‖ ≤ ‖X‖ := by
  by_cases hx : ‖X‖ = 0
  · simp [norm_eq_zero.mp hx]
  have hn := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hx)
  have h := ball ha ν ((‖X‖⁻¹ : ℝ) • X) (by simp [norm_smul, hx])
  rw [hadamard_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn] at h
  simpa using h

#print axioms clock_overlap
#print axioms gram_kernel
#print axioms finite_kraus
#print axioms completely_positive
#print axioms contraction
end Light.C10
