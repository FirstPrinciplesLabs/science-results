import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open MeasureTheory

namespace Cond.D07

/-- One weighted radial form domain, with measure ρ r^(2ℓ) dr on the interval.
The profile map represents physical L² classes. The stiffness is the
nonnegative derivative energy; the constant trial has zero derivative.
These fields specify the domain of the assumed reduced irrotational form. -/
structure RadialForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  μ : Measure ℝ
  value : V →ₗ[ℝ] (ℝ → ℝ)
  mean : V →ₗ[ℝ] ℝ
  mean_eq : ∀ f, mean f = ∫ r, value f r ∂μ
  stiffness : V → ℝ
  stiffness_smul : ∀ (a : ℝ) f, stiffness (a • f) = a^2 * stiffness f
  stiffness_nonneg : ∀ f, 0 ≤ stiffness f
  trial : V
  trial_ne : trial ≠ 0
  value_trial : ∀ r, value trial r = 1
  stiffness_trial : stiffness trial = 0
  square_integrable : ∀ f, Integrable (fun r => (value f r)^2) μ
  mass_pos : ∀ f ≠ 0, 0 < ∫ r, (value f r)^2 ∂μ

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def mass (B : RadialForm V) (f : V) : ℝ := ∫ r, (B.value f r)^2 ∂B.μ

noncomputable def form (B : RadialForm V) (k H : ℝ) (α : ℝ → ℝ) (f : V) : ℝ :=
  B.stiffness f + (2*(k-1)) * (∫ r, α r * (B.value f r)^2 ∂B.μ) - 3*H^2*mass B f

private theorem form_smul (B : RadialForm V) (k H : ℝ) (α : ℝ → ℝ) (a : ℝ) (f : V) :
    form B k H α (a • f) = a^2 * form B k H α f := by
  unfold form mass
  rw [B.stiffness_smul, B.value.map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  simp_rw [show ∀ r, α r * (a^2 * (B.value f r)^2) = a^2 * (α r * (B.value f r)^2) by
    intro r; ring]
  rw [integral_const_mul, integral_const_mul]
  ring

/-- Exact block test: a negative trial and injective scalar weighted mean on
every negative subspace in the low shape blocks; positivity in the projected
dipole and in every high block. The injection excludes infinite-dimensional
negative subspaces as well. -/
theorem block_index (B : RadialForm V) (k L : ℕ) (H lo hi gap : ℝ) (α : ℝ → ℝ)
    (hk : 1 ≤ k) (hL : 2 ≤ L)
    (windowLo : 3*H^2/(2*L) < lo) (windowHi : hi < 3*H^2/(2*((L:ℝ)-1)))
    (bounds : ∀ᵐ r ∂B.μ, lo ≤ α r ∧ α r ≤ hi)
    (finiteForm : ∀ f, Integrable (fun r => α r * (B.value f r)^2) B.μ)
    (weightedGap : k ≤ L → 3*H^2 < gap ∧
      ∀ f, B.mean f = 0 → gap * mass B f ≤ B.stiffness f) :
    (2 ≤ k ∧ k ≤ L → (∀ a : ℝ, a ≠ 0 → form B k H α (a • B.trial) < 0) ∧
      ∀ S : Submodule ℝ V, (∀ f ∈ S, f ≠ 0 → form B k H α f < 0) →
        Function.Injective (B.mean.comp S.subtype)) ∧
    (k ≤ L → ∀ f ≠ 0, B.mean f = 0 → 0 < form B k H α f) ∧
    (L < k → ∀ f ≠ 0, 0 < form B k H α f) := by
  have hLr : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hlo := (div_lt_iff₀ (by linarith : 0 < 2*(L:ℝ))).mp windowLo
  have hhi := (lt_div_iff₀ (by linarith : 0 < 2*((L:ℝ)-1))).mp windowHi
  have lop : 0 < lo := (div_nonneg (by positivity) (by positivity)).trans_lt windowLo
  have hip : 0 < hi := by
    by_contra! hn
    have hzero : ∀ᵐ r ∂B.μ, False := bounds.mono fun r h => by linarith [h.1,h.2]
    have hnz := B.mass_pos B.trial B.trial_ne
    rw [integral_congr_ae (hzero.mono fun r h => h.elim : (fun r => (B.value B.trial r)^2) =ᵐ[B.μ] (fun _ => 0)), integral_zero] at hnz
    linarith
  have sandwich (f : V) :
      lo * mass B f ≤ ∫ r, α r * (B.value f r)^2 ∂B.μ ∧
      (∫ r, α r * (B.value f r)^2 ∂B.μ) ≤ hi * mass B f := by
    constructor
    · rw [mass, ← integral_const_mul]
      exact integral_mono_ae ((B.square_integrable f).const_mul _) (finiteForm f)
        (bounds.mono fun r h => mul_le_mul_of_nonneg_right h.1 (sq_nonneg _))
    · rw [mass, ← integral_const_mul]
      exact integral_mono_ae (finiteForm f) ((B.square_integrable f).const_mul _)
        (bounds.mono fun r h => mul_le_mul_of_nonneg_right h.2 (sq_nonneg _))
  have coeff : 0 ≤ 2*((k:ℝ)-1) := by linarith
  have pos_mean (hkL : k ≤ L) (f : V) (hf : f ≠ 0) (hm : B.mean f = 0) :
      0 < form B k H α f := by
    have hmpos := B.mass_pos f hf
    change 0 < mass B f at hmpos
    have hw := weightedGap hkL
    have hpot := (mul_pos lop hmpos).le.trans (sandwich f).1
    unfold form
    nlinarith [hw.2 f hm, mul_nonneg coeff hpot, mul_pos (sub_pos.mpr hw.1) hmpos]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, hkL⟩
    constructor
    · intro a ha
      rw [form_smul]
      apply mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha)
      have hkl : (k:ℝ) ≤ L := by exact_mod_cast hkL
      have ht : 0 < mass B B.trial := B.mass_pos _ B.trial_ne
      have hneg : 2*((k:ℝ)-1)*hi < 3*H^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkl) hip.le]
      unfold form
      rw [B.stiffness_trial, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left (sandwich B.trial).2 coeff,
        mul_pos (sub_pos.mpr hneg) ht]
    · intro S neg
      apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro f hf
      by_contra hne
      have hval : (f:V) ≠ 0 := fun h => hne (Subtype.ext h)
      exact (pos_mean hkL f hval hf).not_gt (neg f f.property hval)
  · exact pos_mean
  · intro hlarge f hf
    have hkl : (L:ℝ) + 1 ≤ k := by exact_mod_cast (show L+1 ≤ k by omega)
    have hmpos : 0 < mass B f := B.mass_pos _ hf
    have hpos : 3*H^2 < 2*((k:ℝ)-1)*lo := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1-L) lop.le]
    unfold form
    nlinarith [B.stiffness_nonneg f, mul_le_mul_of_nonneg_left (sandwich f).1 coeff,
      mul_pos (sub_pos.mpr hpos) hmpos]

/-- Assemble the finite set of low shape harmonics with the nonnegative
remainder (the center-projected dipole and all high harmonics). Inputs on
each low block are the negative constant ray and nonnegativity on the kernel
of the weighted mean, exactly the two block estimates above. The result
constructs the negative trial subspace and bounds every negative subspace. -/
theorem assemble {I : Type*} [Fintype I] {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (q : ∀ i, U i → ℝ) (qtail : T → ℝ) (qt0 : qtail 0 = 0)
    (tail_nonneg : ∀ u, 0 ≤ qtail u)
    (mean : ∀ i, U i →ₗ[ℝ] ℝ) (trial : ∀ i, U i) (tn : ∀ i, trial i ≠ 0)
    (q0 : ∀ i, q i 0 = 0)
    (line : ∀ i (a : ℝ), a ≠ 0 → q i (a • trial i) < 0)
    (kernel_nonneg : ∀ i u, mean i u = 0 → 0 ≤ q i u) :
    let Q := fun p : (∀ i,U i) × T => (∑ i, q i (p.1 i)) + qtail p.2
    (∃ e : (I → ℝ) →ₗ[ℝ] ((∀ i,U i) × T), Function.Injective e ∧
      ∀ a ≠ 0, Q (e a) < 0) ∧
    (∀ S : Submodule ℝ ((∀ i,U i) × T), (∀ p ∈ S, p ≠ 0 → Q p < 0) →
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ Fintype.card I) := by
  classical
  dsimp only
  constructor
  · let e : (I → ℝ) →ₗ[ℝ] ((∀ i,U i) × T) :=
      (LinearMap.pi fun i => (LinearMap.proj i).smulRight (trial i)).prod 0
    refine ⟨e, ?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro a ha
      funext i
      have h := congrArg (fun p : (∀ i,U i) × T => p.1 i) ha
      change a i • trial i = 0 at h
      exact (smul_eq_zero.mp h).resolve_right (tn i)
    · intro a ha
      change (∑ i, q i (a i • trial i)) + qtail 0 < 0
      rw [qt0, add_zero]
      apply Finset.sum_neg'
      · intro i _
        by_cases h : a i = 0
        · simp [h, q0]
        · exact (line i _ h).le
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra! h
          exact ha (funext h)
        exact ⟨i, Finset.mem_univ i, line i _ hi⟩
  · intro S neg
    let proj : S →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (mean i).comp
      ((LinearMap.proj i).comp ((LinearMap.fst ℝ _ _).comp S.subtype))
    have hinj : Function.Injective proj := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro p hp
      by_contra h
      have hn := neg p p.property (fun he => h (Subtype.ext he))
      have hm (i : I) : mean i (p.val.1 i) = 0 := congrFun hp i
      exact hn.not_ge (add_nonneg (Finset.sum_nonneg fun i _ => kernel_nonneg i _ (hm i))
        (tail_nonneg _))
    refine ⟨FiniteDimensional.of_injective proj hinj, ?_⟩
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj

/-- The sum of the projected dipole and high block contributions stays
nonnegative for infinitely many harmonics on the reduced form domain. -/
theorem tail_nonnegative {J : Type*} (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ ∑' j, f j := tsum_nonneg hf

/-- Magnetic multiplicities of the negative shape blocks ℓ = 2,…,L. -/
theorem multiplicity (n : ℕ) :
    (∑ i ∈ Finset.range n, (2*(i+2)+1)) + 4 = (n+2)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

/-- Actual label type for the low multipoles: ℓ=i+2 and m runs over
its 2ℓ+1 real harmonics. With L=n+1 this is (L+1)²−4. -/
theorem low_harmonics_card (n : ℕ) :
    Fintype.card (Σ i : Fin n, Fin (2*(i.val+2)+1)) + 4 = (n+2)^2 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2*(i+2)+1) n]
  exact multiplicity n

abbrev Low (n : ℕ) := Σ i : Fin n, Fin (2*(i.val+2)+1)
abbrev High (n : ℕ) := Σ j : ℕ, Fin (2*(j+n+2)+1)

/-- The full projected index, directly from the window and the radial gaps.
Here L=n+1. T is the remaining form domain in its modal coordinates:
three centered dipoles and all harmonics with ℓ ≥ L+1. -/
theorem projected_index (n : ℕ) (hn : 1 ≤ n)
    {U : ℕ → Type*} [∀ k, AddCommGroup (U k)] [∀ k, Module ℝ (U k)]
    (B : ∀ k, RadialForm (U k)) (H lo hi : ℝ) (α : ℝ → ℝ) (gap : ℕ → ℝ)
    (windowLo : 3*H^2/(2*(n+1)) < lo) (windowHi : hi < 3*H^2/(2*n))
    (bounds : ∀ k ≥ 1, ∀ᵐ r ∂(B k).μ, lo ≤ α r ∧ α r ≤ hi)
    (finite : ∀ k ≥ 1, ∀ f, Integrable (fun r => α r * ((B k).value f r)^2) (B k).μ)
    (gaps : ∀ k ≥ 1, k ≤ n+1 → 3*H^2 < gap k ∧
      ∀ f, (B k).mean f = 0 → gap k * mass (B k) f ≤ (B k).stiffness f)
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (dip : Fin 3 → T →ₗ[ℝ] U 1)
    (high : ∀ j : High n, T →ₗ[ℝ] U (j.1+n+2))
    (centered : ∀ m t, (B 1).mean (dip m t) = 0) :
    let shape := fun (i : Low n) => form (B (i.1.val+2)) (i.1.val+2) H α
    let tail := fun t => (∑ m, form (B 1) 1 H α (dip m t)) +
       ∑' j, form (B (j.1+n+2)) (j.1+n+2) H α (high j t)
    let Q := fun p : (∀ i : Low n, U (i.1.val+2)) × T =>
      (∑ i, shape i (p.1 i)) + tail p.2
    (∃ e : (Low n → ℝ) →ₗ[ℝ] ((∀ i : Low n, U (i.1.val+2)) × T),
      Function.Injective e ∧ ∀ a ≠ 0, Q (e a) < 0) ∧
    Fintype.card (Low n) = (n+2)^2 - 4 ∧
    (∀ S : Submodule ℝ ((∀ i : Low n, U (i.1.val+2)) × T),
      (∀ p ∈ S, p ≠ 0 → Q p < 0) → FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ (n+2)^2 - 4) := by
  intro shape tail Q
  have count : Fintype.card (Low n) = (n+2)^2-4 := by
    have h := low_harmonics_card n
    change Fintype.card (Low n) + 4 = _ at h
    omega
  have test (k : ℕ) (hk : 1 ≤ k) := block_index (B k) k (n+1) H lo hi (gap k) α hk
    (by omega) (by simpa using windowLo) (by simpa using windowHi)
    (bounds k hk) (finite k hk) (gaps k hk)
  have zeroForm (k : ℕ) : form (B k) (k:ℝ) H α 0 = 0 := by
    simpa using form_smul (B k) (k:ℝ) H α 0 0
  have zeroTail : tail 0 = 0 := by
    have allZero (k : ℕ) (v : ℝ) : form (B k) v H α 0 = 0 := by
      simpa using form_smul (B k) v H α 0 0
    simp [tail, allZero]
  have htail (t : T) : 0 ≤ tail t := by
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m _
      by_cases hm : dip m t = 0
      · simpa [hm] using (zeroForm 1).ge
      · simpa using ((test 1 le_rfl).2.1 (by omega) (dip m t) hm (centered m t)).le
    · apply tsum_nonneg
      intro j
      let k := j.1+n+2
      have nz : 0 ≤ form (B k) (k:ℝ) H α (high j t) := by
        by_cases hm : high j t = 0
        · rw [hm, zeroForm]
        · exact ((test k (by dsimp [k]; omega)).2.2 (by dsimp [k]; omega) _ hm).le
      simpa [k] using nz
  have combined := assemble shape tail zeroTail htail
    (fun i : Low n => (B (i.1.val+2)).mean) (fun i => (B (i.1.val+2)).trial)
    (fun i => (B _).trial_ne) (fun i => by simpa [shape] using zeroForm (i.1.val+2))
    (fun i => by
      have hk : i.1.val < n := i.1.isLt
      simpa [shape] using ((test (i.1.val+2) (by omega)).1 ⟨by omega, by omega⟩).1)
    (fun i u hm => by
      by_cases hu : u = 0
      · simpa [shape,hu] using (zeroForm (i.1.val+2)).ge
      · have hk : i.1.val < n := i.1.isLt
        simpa [shape] using ((test (i.1.val+2) (by omega)).2.1 (by omega) u hu hm).le)
  refine ⟨combined.1, count, ?_⟩
  simpa only [← count] using combined.2

#print axioms projected_index
#print axioms low_harmonics_card
#print axioms block_index
#print axioms assemble
#print axioms tail_nonnegative
#print axioms multiplicity
end Cond.D07
