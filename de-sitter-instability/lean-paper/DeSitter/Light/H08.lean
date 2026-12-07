import DeSitter.D08.Main
import DeSitter.Light.H07

/-! Finite atomic reciprocal boundary port. A row of U represents the positive
rank-one atom dᵢ UᵢᵀUᵢ at dᵢ. Repeated locations allow arbitrary PSD weights.
The enlarged undamped system has constant block-diagonal stiffness. The
index and complex evaluation come from ../lean-d08/D08.lean. D08
imports its existing Apache-2.0 Physlib port in CourantFischer.lean. -/
noncomputable section
namespace Light.H08
open Matrix Polynomial
open scoped MatrixOrder
variable {n b : Type*} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
abbrev Mat (n : Type*) := Matrix n n ℝ

def mass (M : Mat n) (U : Matrix b n ℝ) : Mat (n ⊕ b) :=
  fromBlocks (M + Uᵀ * U) Uᵀ U 1
def stiff (K : Mat n) (d : b → ℝ) : Mat (n ⊕ b) := fromBlocks K 0 0 (diagonal d)

private theorem mass_pos {M : Mat n} (hm : M.PosDef) (U : Matrix b n ℝ) : (mass M U).PosDef := by
  let : Invertible (1 : Mat b) := invertibleOne
  have he : Uᴴ = Uᵀ := by ext; simp
  have hp : (mass M U).PosSemidef := by
    have h := (PosDef.fromBlocks₂₂ (M+Uᴴ*U) Uᴴ (D := (1 : Mat b)) PosDef.one).mpr
      (by simpa using hm.posSemidef)
    simpa [he,mass] using h
  apply hp.posDef_iff_isUnit.mpr
  rw [isUnit_iff_isUnit_det, mass,det_fromBlocks_one₂₂,add_sub_cancel_right]
  exact isUnit_iff_ne_zero.mpr hm.det_pos.ne'

omit [Fintype n] [DecidableEq n] [Fintype b] in
private theorem stiff_herm {K : Mat n} (hk : K.IsHermitian) (d : b → ℝ) : (stiff K d).IsHermitian := by
  unfold stiff
  apply IsHermitian.fromBlocks hk <;> simp

private theorem neg_eigen_card {A : Mat n} (hA : A.IsHermitian) :
    (A.charpoly.roots.filter (· < 0)).card = Nat.card {i // hA.eigenvalues₀ i < 0} := by
  classical
  rw [hA.roots_charpoly_eq_eigenvalues₀,Multiset.filter_map,Multiset.card_map,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

private theorem stiff_inertia {K : Mat n} (hk : K.IsHermitian) {d : b → ℝ} (hd : ∀ l, 0 < d l) :
    Nat.card {i // (stiff_herm hk d).eigenvalues₀ i < 0} = Nat.card {i // hk.eigenvalues₀ i < 0} := by
  rw [← neg_eigen_card (stiff_herm hk d), ← neg_eigen_card hk]
  unfold stiff
  rw [charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    Multiset.filter_add,Multiset.card_add]
  have hD : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  rw [neg_eigen_card hD.isHermitian]
  have hn (i : Fin (Fintype.card b)) : 0 < hD.isHermitian.eigenvalues₀ i := by
    simpa [Matrix.IsHermitian.eigenvalues] using hD.eigenvalues_pos ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
  simp [show IsEmpty {i // hD.isHermitian.eigenvalues₀ i < 0} from ⟨fun i => (hn i).not_gt i.property⟩]

/-- The bulk factors have no RHP zeros, by the zero-coupling scalar sign test. -/
private theorem no_bulk_zero {d : ℝ} (hd : 0 < d) {s : ℂ} (hs : 0 < s.re) : (d : ℂ) + s^2 ≠ 0 := by
  simpa [H07.P,H07.Q] using (H07.nonnegative_index (ι := Fin 0) (M := 1) (k := d)
    (w := fun _ => 0) (freq := fun _ => 1) zero_lt_one hd.le (by simp) (by simp) hs)

abbrev cm {m n : Type*} (A : Matrix m n ℝ) := A.map Complex.ofRealHom
def port (M K : Mat n) (W : b → Mat n) (d : b → ℝ) (s : ℂ) :=
  cm K + s^2 • cm M + ∑ l, (s^2 / ((d l : ℂ) + s^2)) • cm (W l)

def atom (U : Matrix b n ℝ) (d : b → ℝ) (l : b) : Mat n :=
  of fun i j => d l * U l i * U l j

omit [Fintype n] [DecidableEq n] in
private theorem block_eval (M K : Mat n) (U : Matrix b n ℝ) (d : b → ℝ) (z : ℂ) :
    z • cm (mass M U) + cm (stiff K d) =
    fromBlocks (cm K + z • cm (M+Uᵀ*U)) (z • cm Uᵀ) (z • cm U)
      (diagonal fun l => (d l : ℂ)+z) := by
  ext i j
  cases i with
  | inl i => cases j <;> simp [cm,mass,stiff,add_comm]
  | inr i => cases j with
    | inl j => simp [cm,mass,stiff]
    | inr j =>
      by_cases h : i=j <;> simp [cm,mass,stiff,Matrix.diagonal,one_apply,h,add_comm]

omit [Fintype n] [DecidableEq n] in
private theorem schur (M K : Mat n) (U : Matrix b n ℝ) (d : b → ℝ) (s : ℂ)
    (hd : ∀ l, (d l : ℂ) + s^2 ≠ 0) :
    cm K + s^2 • cm (M + Uᵀ*U) -
      (s^2 • cm Uᵀ) * diagonal (fun l => ((d l : ℂ)+s^2)⁻¹) * (s^2 • cm U) =
      port M K (atom U d) d s := by
  ext i j
  simp only [cm,port,atom,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,Matrix.sum_apply,of_apply,Matrix.mul_apply,transpose_apply,map_add,map_sum,map_mul,
    mul_add, Finset.mul_sum]
  simp only [diagonal, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [add_sub_assoc,add_assoc,← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  simp only [Complex.ofRealHom_eq_coe]
  field_simp [hd l]
  ring

def numerator (M K : Mat n) (U : Matrix b n ℝ) (d : b → ℝ) : ℂ[X] :=
  ((DeSitter.D08.pencilPoly (mass M U) 0 (stiff K d)).det).map Complex.ofRealHom
def denominator (d : b → ℝ) : ℂ[X] := ∏ l, (C (d l : ℂ) + X^2)

theorem det_realization (M K : Mat n) (U : Matrix b n ℝ) {d : b → ℝ} (hd : ∀ l, 0 < d l)
    {s : ℂ} (hs : 0 < s.re) :
    (denominator d).eval s ≠ 0 ∧
      (numerator M K U d).eval s = (denominator d).eval s * (port M K (atom U d) d s).det := by
  have hn l := no_bulk_zero (hd l) hs
  let D := diagonal (fun l => (d l : ℂ)+s^2)
  have hdet : D.det = (denominator d).eval s := by simp [D,denominator,det_diagonal,Polynomial.eval_prod]
  have hne : D.det ≠ 0 := by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun l _ => hn l
  let : Invertible D := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hne)
  refine ⟨hdet ▸ hne, ?_⟩
  rw [numerator, DeSitter.D08.eval_complex_pencil]
  rw [show (0 : Mat (n ⊕ b)).map Complex.ofRealHom = 0 by ext; simp,smul_zero,add_zero]
  rw [block_eval]
  change (fromBlocks _ _ _ D).det = _
  have hi : ⅟D = diagonal (fun l => ((d l : ℂ)+s^2)⁻¹) := by
    apply invOf_eq_right_inv
    rw [show D = diagonal _ from rfl, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    exact mul_inv_cancel₀ (hn l)
  rw [det_fromBlocks₂₂, hdet, hi, schur M K U d s hn]

theorem rank_one_index {M K : Mat n} (hm : M.PosDef) (hk : K.IsHermitian) (U : Matrix b n ℝ)
    {d : b → ℝ} (hd : ∀ l, 0 < d l) :
    ((numerator M K U d).roots.filter (fun s => 0 < s.re)).card = Nat.card {i // hk.eigenvalues₀ i < 0} :=
  (DeSitter.D08.damping_index (mass_pos hm U) PosSemidef.zero (stiff_herm hk d)).trans (stiff_inertia hk hd)

omit [DecidableEq b] in
/-- Split each positive matrix weight into at most dim(port) real Gram rows at
its original spectral location. This works for singular or noncommuting weights. -/
private theorem split_atoms (M K : Mat n) (W : b → Mat n) (hw : ∀ l, (W l).PosSemidef)
    {d : b → ℝ} (hd : ∀ l, 0 < d l) :
    ∃ U : Matrix (b × n) n ℝ, ∀ s : ℂ,
      port M K W d s = port M K (atom U (fun l => d l.1)) (fun l => d l.1) s := by
  have hfac l : ∃ F : Mat n, (d l)⁻¹ • W l = Fᵀ * F := by
    obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((hw l).smul (inv_nonneg.mpr (hd l).le)).nonneg
    exact ⟨F, by simpa [star_eq_conjTranspose] using hF⟩
  choose F hF using hfac
  let U : Matrix (b × n) n ℝ := of fun l i => F l.1 l.2 i
  let e := fun l : b × n => d l.1
  have weight l i j : W l i j = ∑ r, atom U e (l,r) i j := by
    have h := congrArg (fun A : Mat n => A i j) (hF l)
    change (d l)⁻¹ * W l i j = ∑ r, F l r i * F l r j at h
    simp only [U,e,atom,of_apply,mul_assoc,← Finset.mul_sum]
    rw [← h, ← mul_assoc, mul_inv_cancel₀ (hd l).ne', one_mul]
  refine ⟨U,fun s => ?_⟩
  ext i j
  simp only [port,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cm,Matrix.map_apply]
  congr 1
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [weight l i j,map_sum,Finset.mul_sum]

/-- The determinant representation contains its numerator, a denominator that
is a unit at every open-RHP point, and their evaluation identity on that domain. -/
def represents (f : ℂ → ℂ) (p q : ℂ[X]) :=
  ∀ s : ℂ, 0 < s.re → q.eval s ≠ 0 ∧ p.eval s = q.eval s * f s

/-- The multiset of RHP zeros agrees for any two such representations,
including repeated roots. -/
private theorem same_roots {f : ℂ → ℂ} {p q N D : ℂ[X]}
    (h : represents f p q) (h' : represents f N D) (hN : N ≠ 0) :
    p.roots.filter (fun s => 0 < s.re) = N.roots.filter (fun s => 0 < s.re) := by
  classical
  have hEq : p*D=N*q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨x,hx,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_mul]
    rw [(h x hx).2,(h' x hx).2]
    ring
  have den {A B : ℂ[X]} (H : represents f A B) :
      B ≠ 0 ∧ B.roots.filter (fun s => 0 < s.re) = 0 := by
    refine ⟨fun e => (H 1 (by norm_num)).1 (by simp [e]), Multiset.filter_eq_nil.mpr ?_⟩
    intro s hs hp
    exact (H s hp).1 (Polynomial.isRoot_of_mem_roots hs)
  obtain ⟨hq,hqf⟩ := den h
  obtain ⟨hD,hDf⟩ := den h'
  have hp : p ≠ 0 := fun e => (mul_ne_zero hN hq) (by rw [← hEq,e,zero_mul])
  have he := congrArg (fun P : ℂ[X] => P.roots.filter (fun s => 0 < s.re)) hEq
  simpa [Polynomial.roots_mul (mul_ne_zero hp hD),Polynomial.roots_mul (mul_ne_zero hN hq),
    Multiset.filter_add,hDf,hqf] using he

/-- Full finite-atom algebraic index. The witness multiset is intrinsic: every
polynomial representation with denominator nonvanishing on the RHP gives it. -/
theorem finite_atom_index {M K : Mat n} (hm : M.PosDef) (hk : K.IsHermitian)
    (W : b → Mat n) (hw : ∀ l, (W l).PosSemidef) {d : b → ℝ} (hd : ∀ l, 0 < d l) :
    ∃ N D : ℂ[X], represents (fun s => (port M K W d s).det) N D ∧
      (∀ p q, represents (fun s => (port M K W d s).det) p q →
        p.roots.filter (fun s => 0 < s.re) = N.roots.filter (fun s => 0 < s.re)) ∧
      (∀ s ∈ N.roots, 0 < s.re → s.im = 0) ∧
      (N.roots.filter (fun s => 0 < s.re)).card = Nat.card {i // hk.eigenvalues₀ i < 0} := by
  obtain ⟨U,hU⟩ := split_atoms M K W hw hd
  let e := fun l : b × n => d l.1
  let N := numerator M K U e
  have hrep : represents (fun s => (port M K W d s).det) N (denominator e) := by
    intro s hs
    change _ ≠ 0 ∧ _ = _ * (port M K W d s).det
    rw [hU s]
    exact det_realization M K U (fun l => hd l.1) hs
  have hN : N ≠ 0 := Polynomial.map_ne_zero (DeSitter.D08.det_pencil_ne_zero
    (mass_pos hm U) PosSemidef.zero (stiff_herm hk e))
  refine ⟨N,denominator e,hrep,fun p q hp => same_roots hp hrep hN, ?_,
    rank_one_index hm hk U (fun l => hd l.1)⟩
  intro s hroot hs
  apply DeSitter.D08.rhp_im_eq_zero (mass_pos hm U) PosSemidef.zero (stiff_herm hk e) hs
  rw [← DeSitter.D08.eval_complex_pencil]
  exact Polynomial.isRoot_of_mem_roots hroot

omit [Fintype n] [DecidableEq n] [DecidableEq b] in
/-- No zero atom means the actual complex matrix pencil extends to K at s=0. -/
theorem static_limit (M K : Mat n) (W : b → Mat n) {d : b → ℝ} (hd : ∀ l, 0 < d l) :
    Filter.Tendsto (port M K W d) (nhds 0) (nhds (cm K)) := by
  have hc : ContinuousAt (port M K W d) 0 := by
    unfold port
    fun_prop (disch := simp [fun l => (hd l).ne'])
  simpa [port] using hc.tendsto

#print axioms det_realization
#print axioms rank_one_index
#print axioms finite_atom_index
#print axioms static_limit
end Light.H08
