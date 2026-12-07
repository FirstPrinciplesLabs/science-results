import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open Filter Matrix
open scoped Topology
namespace DeSitter.Top10
noncomputable section
variable {n k b c : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
local notation "Sq" => Matrix n n ℂ

/-- First divided difference Q, with its derivative value filled in at the crossing.
X spans the right kernel. L denotes the left kernel rows (already conjugated). -/
theorem inverse_residue (P Q : ℂ → Sq) (a : ℂ) (X : Matrix n k ℂ) (L : Matrix k n ℂ)
    (hq : ContinuousAt Q a)
    (hexp : ∀ᶠ s in 𝓝[≠] a, P s = P a + (s-a) • Q s)
    (hx : P a * X = 0) (hl : L * P a = 0)
    (hker : ∀ u, P a *ᵥ u = 0 → ∃ v, u = X *ᵥ v)
    (hd : IsUnit (L * Q a * X).det) :
    Tendsto (fun s => (s-a) • (P s)⁻¹) (𝓝[≠] a)
      (𝓝 (X * (L * Q a * X)⁻¹ * L)) := by
  let D := L * Q a * X
  let N := X * D⁻¹ * L
  let J := N * Q a
  have hJX : J * X = X := by
    calc
      J * X = X * (D⁻¹ * D) := by dsimp [J,N,D]; simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.nonsing_inv_mul D hd, Matrix.mul_one]
  have hPJ : P a * J = 0 := by simp [J,N, ← Matrix.mul_assoc,hx]
  have hNP : N * P a = 0 := by simp [N,Matrix.mul_assoc,hl]
  have hJJ : J * J = J := by
    change J * (X * D⁻¹ * L * Q a) = _
    simp only [← Matrix.mul_assoc, hJX]
    rfl
  let R := fun s => (P a + (s-a) • Q s) * (1-J) + Q s * J
  have hR : ContinuousAt R a := by dsimp [R]; fun_prop (disch := assumption)
  have hR0 : R a = P a + Q a * J := by simp [R, mul_sub,hPJ]
  have hNR : N * R a = J := by rw [hR0,mul_add,hNP,zero_add,← Matrix.mul_assoc]; exact hJJ
  have hunit : IsUnit (R a).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (injective_iff_map_eq_zero (R a).mulVecLin).mpr
    intro u hu
    change R a *ᵥ u = 0 at hu
    have hj : J *ᵥ u = 0 := by rw [← hNR, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    have hp : P a *ᵥ u = 0 := by
      simpa [hR0, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hj] using hu
    obtain ⟨v, rfl⟩ := hker u hp
    simpa [Matrix.mulVec_mulVec,hJX] using hj
  have hcont : Tendsto (fun s => (R s)⁻¹) (𝓝[≠] a) (𝓝 (R a)⁻¹) := by
    apply (ContinuousAt.tendsto _).mono_left nhdsWithin_le_nhds
    exact (continuousAt_matrix_inv _ (by simpa [Ring.inverse_eq_inv] using
      (continuousAt_inv₀ (isUnit_iff_ne_zero.mp hunit)))).comp hR
  have hevent : ∀ᶠ s in 𝓝[≠] a, (R s).det ≠ 0 := (((continuous_id.matrix_det.continuousAt).comp hR).eventually_ne (isUnit_iff_ne_zero.mp hunit)).filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun s => ((s-a) • (1-J) + J) * (R s)⁻¹)
      (𝓝[≠] a) (𝓝 (J * (R a)⁻¹)) := by
    apply Filter.Tendsto.mul _ hcont
    simpa using ((((continuous_id.sub (continuous_const (y := a))).continuousAt (x := a)).tendsto.smul
      (tendsto_const_nhds (x := 1-J))).add (tendsto_const_nhds (x := J))).mono_left nhdsWithin_le_nhds
  have hval : J * (R a)⁻¹ = N := by rw [← hNR,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hunit,Matrix.mul_one]
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [hexp, hevent, self_mem_nhdsWithin] with s hs hr hsa
  have hδ : s-a ≠ 0 := sub_ne_zero.mpr hsa
  have hp : P s * J = (s-a) • (Q s * J) := by rw [hs,add_mul,hPJ,zero_add,smul_mul_assoc]
  have hprod : P s * ((s-a) • (1-J) + J) = (s-a) • R s := by
    rw [mul_add, Matrix.mul_smul, hp, ← smul_add]
    simp [R,← hs]
  have hi : (P s)⁻¹ = (s-a)⁻¹ • (((s-a) • (1-J)+J) * (R s)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.mul_assoc,hprod,smul_mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),
      inv_smul_smul₀ hδ]
  rw [hi,smul_inv_smul₀ hδ]

private theorem mulLimit {ι i j l : Type*} [Fintype j] {f : Filter ι}
    {A : ι → Matrix i j ℂ} {B : ι → Matrix j l ℂ} {A₀ B₀}
    (ha : Tendsto A f (𝓝 A₀)) (hb : Tendsto B f (𝓝 B₀)) :
    Tendsto (fun s => A s * B s) f (𝓝 (A₀ * B₀)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hb)

theorem transfer_residue {P : ℂ → Sq} {a : ℂ} {N : Sq}
    (hr : Tendsto (fun s => (s-a) • (P s)⁻¹) (𝓝[≠] a) (𝓝 N))
    {C : ℂ → Matrix c n ℂ} {B : ℂ → Matrix n b ℂ}
    (hc : ContinuousAt C a) (hb : ContinuousAt B a) :
    Tendsto (fun s => (s-a) • (C s * (P s)⁻¹ * B s)) (𝓝[≠] a) (𝓝 (C a * N * B a)) := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using
    mulLimit (mulLimit (hc.tendsto.mono_left nhdsWithin_le_nhds) hr)
      (hb.tendsto.mono_left nhdsWithin_le_nhds)

theorem simple_transfer_residue (P Q : ℂ → Sq) (a : ℂ)
    (v : Matrix n Unit ℂ) (w : Matrix Unit n ℂ)
    (hq : ContinuousAt Q a) (he : ∀ᶠ s in 𝓝[≠] a, P s = P a + (s-a) • Q s)
    (hv : P a * v = 0) (hw : w * P a = 0)
    (hk : ∀ u, P a *ᵥ u = 0 → ∃ y, u = v *ᵥ y)
    (ht : (w * Q a * v) () () ≠ 0)
    {C : ℂ → Matrix Unit n ℂ} {B : ℂ → Matrix n Unit ℂ}
    (hc : ContinuousAt C a) (hb : ContinuousAt B a) :
    Tendsto (fun s => (s-a) * (C s * (P s)⁻¹ * B s) () ()) (𝓝[≠] a)
      (𝓝 ((C a * v) () () * (w * B a) () () / (w * Q a * v) () ())) := by
  let D := w * Q a * v
  have hd : IsUnit D.det := by simpa [D, Matrix.det_unique] using ht
  have hi : D⁻¹ = fun _ _ => (D () ())⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j
    cases i; cases j
    change (∑ j : Unit, D () j * (D () ())⁻¹) = 1
    simpa [D] using mul_inv_cancel₀ ht
  have h := transfer_residue (inverse_residue P Q a v w hq he hv hw hk hd) hc hb
  have hev := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h ()) ())
  change Tendsto _ _ (𝓝 ((C a * (v * D⁻¹ * w) * B a) () ())) at hev
  rw [show C a * (v * D⁻¹ * w) * B a = ((C a*v)*D⁻¹)*(w*B a) by simp [Matrix.mul_assoc]] at hev
  have heq : (((C a*v)*D⁻¹)*(w*B a)) () () =
      (C a*v) () ()*(w*B a) () () / D () () := by
    simp only [Matrix.mul_apply, Fintype.sum_unique, div_eq_mul_inv]
    rw [hi]
    ring
  rw [heq] at hev
  exact hev

theorem ward_residue_ratio (s energy flux ref prep transverse : ℂ)
    (hward : flux + s*energy = 0) (ht : transverse ≠ 0)
    (href : ref*prep/transverse ≠ 0) :
    (flux*prep/transverse)/(ref*prep/transverse) = -s*energy/ref := by
  have hr : ref ≠ 0 := by rintro rfl; simp at href
  have hp : prep ≠ 0 := by rintro rfl; simp at href
  field_simp [ht,hr,hp]
  linear_combination hward

open scoped MatrixOrder ComplexOrder in
theorem collocated_residue_rank [Fintype c] (P Q : ℂ → Sq) (a : ℂ)
    (X : Matrix n k ℂ) (T : Matrix c n ℂ)
    (hq : ContinuousAt Q a) (he : ∀ᶠ s in 𝓝[≠] a, P s = P a + (s-a) • Q s)
    (hH : (P a).IsHermitian) (hx : P a * X = 0)
    (hk : ∀ u, P a *ᵥ u = 0 → ∃ y, u = X *ᵥ y)
    (hd : (Xᴴ * Q a * X).PosDef) :
    let D := Xᴴ * Q a * X
    let A := T * X
    Tendsto (fun s => (s-a) • (T*(P s)⁻¹*Tᴴ)) (𝓝[≠] a) (𝓝 (A*D⁻¹*Aᴴ)) ∧
      (A*D⁻¹*Aᴴ).rank = A.rank := by
  classical
  dsimp only
  have hl : Xᴴ * P a = 0 := by simpa [hH.eq] using congrArg Matrix.conjTranspose hx
  have hr := inverse_residue P Q a X Xᴴ hq he hx hl hk
    ((Matrix.isUnit_iff_isUnit_det _).mp hd.isUnit)
  constructor
  · simpa [Matrix.mul_assoc] using transfer_residue hr
      (continuousAt_const (y := T)) (continuousAt_const (y := Tᴴ))
  · let A := T * X
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.inv.posSemidef.nonneg
    change _ = Yᴴ * Y at hY
    have hu := hd.inv.isUnit
    rw [hY,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hu
    rw [hY]
    change (A * (Yᴴ * Y) * Aᴴ).rank = A.rank
    rw [show A * (Yᴴ * Y) * Aᴴ = (A*Yᴴ)*(A*Yᴴ)ᴴ by simp [Matrix.mul_assoc],
      Matrix.rank_self_mul_conjTranspose, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_of_mul_isUnit_left hu)]

open scoped ComplexOrder Matrix.Norms.Elementwise in
/-- Direct entry point for a differentiable finite Hermitian pencil. -/
theorem collocated_crossing {P : ℂ → Sq} {A : Sq} {a : ℂ} (hP : HasDerivAt P A a)
    [Fintype c] (X : Matrix n k ℂ) (T : Matrix c n ℂ)
    (hH : (P a).IsHermitian) (hx : P a * X = 0)
    (hk : ∀ u, P a *ᵥ u = 0 → ∃ y, u = X *ᵥ y) (hd : (Xᴴ * A * X).PosDef) :
    let U := T * X
    let S := U * (Xᴴ * A * X)⁻¹ * Uᴴ
    Tendsto (fun s => (s-a) • (T*(P s)⁻¹*Tᴴ)) (𝓝[≠] a) (𝓝 S) ∧ S.rank = U.rank := by
  let Q := dslope P a
  have hQ : Q a = A := by simp [Q,hP.deriv]
  have he (s : ℂ) : P s = P a + (s-a) • Q s := by simp [Q]
  simpa only [hQ] using collocated_residue_rank P Q a X T
    (continuousAt_dslope_same.mpr hP.differentiableAt) (Eventually.of_forall he) hH hx hk
    (hQ.symm ▸ hd)

#print axioms collocated_crossing
#print axioms collocated_residue_rank
#print axioms transfer_residue
#print axioms simple_transfer_residue
#print axioms ward_residue_ratio
#print axioms inverse_residue
end
end DeSitter.Top10
