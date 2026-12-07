import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section
namespace Light.H07
open Set
variable {ι : Type*} [Fintype ι]

/-- The finite atomic pencil in the squared frequency z = s². -/
def Q {F : Type*} [Field F] (M k : F) (w freq : ι → F) (z : F) :=
  k + M*z + ∑ i, w i * (z / (freq i + z))

def slope {F : Type*} [Field F] (M : F) (w freq : ι → F) (z : F) :=
  M + ∑ i, w i * (freq i / (freq i + z)^2)

theorem derivative {F : Type*} [NontriviallyNormedField F] (M k : F) (w freq : ι → F)
    {z : F} (hd : ∀ i, freq i + z ≠ 0) : HasDerivAt (Q M k w freq) (slope M w freq z) z := by
  have atom (i : ι) : HasDerivAt (fun x => w i * (x/(freq i+x))) (w i*(freq i/(freq i+z)^2)) z := by
    convert (((hasDerivAt_id z).div ((hasDerivAt_id z).const_add (freq i)) (hd i)).const_mul (w i)) using 1 <;> simp
  have hlin : HasDerivAt (fun x => k + M*x) M z := by
    simpa using ((hasDerivAt_id z).const_mul M).const_add k
  exact hlin.add (HasDerivAt.fun_sum fun i _ => atom i)

variable {M k : ℝ} {w freq : ι → ℝ}

/-- The exact imaginary part identity, also used for matrix quadratic forms. -/
theorem im_identity (M k : ℝ) (w freq : ι → ℝ) (z : ℂ) :
    (Q (M : ℂ) k (fun i => (w i : ℂ)) (fun i => (freq i : ℂ)) z).im =
    z.im * (M + ∑ i, w i * (freq i / Complex.normSq ((freq i : ℂ) + z))) := by
  simp only [Q, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.im_sum, Complex.div_im, Complex.add_re,
    mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem rhp_real (hM : 0 < M) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i)
    {s : ℂ} (hs : 0 < s.re)
    (hz : Q (M : ℂ) k (fun i => (w i : ℂ)) (fun i => (freq i : ℂ)) (s^2) = 0) : s.im = 0 := by
  have h := im_identity M k w freq (s^2)
  rw [hz, Complex.zero_im] at h
  have hp : 0 < M + ∑ i, w i * (freq i / Complex.normSq ((freq i : ℂ) + s^2)) :=
    add_pos_of_pos_of_nonneg hM (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (div_nonneg (hfreq i).le (Complex.normSq_nonneg _)))
  have hi := (mul_eq_zero.mp h.symm).resolve_right hp.ne'
  rw [pow_two,Complex.mul_im] at hi
  exact (mul_eq_zero.mp (show s.re*s.im=0 by linarith)).resolve_left hs.ne'

private theorem positive_slope (hM : 0 < M) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i)
    (x : ℝ) : 0 < slope M w freq x :=
  add_pos_of_pos_of_nonneg hM (Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
    (div_nonneg (hfreq i).le (sq_nonneg _)))

theorem monotone (hM : 0 < M) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i) :
    StrictMonoOn (Q M k w freq) (Ici 0) := by
  have hd (x : ℝ) (hx : 0 ≤ x) := derivative M k w freq (z := x) (fun i => (add_pos_of_pos_of_nonneg (hfreq i) hx).ne')
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact positive_slope hM hw hfreq x

abbrev P (M k : ℝ) (w freq : ι → ℝ) (s : ℂ) :=
  Q (M : ℂ) k (fun i => (w i : ℂ)) (fun i => (freq i : ℂ)) (s^2)

@[simp] theorem real_eval (M k : ℝ) (w freq : ι → ℝ) (s : ℝ) :
    P M k w freq (s : ℂ) = (Q M k w freq (s^2) : ℝ) := by simp [P,Q]

/-- A nonzero complex derivative in the original variable, including after s ↦ s². -/
theorem simple (hM : 0 < M) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i)
    {s : ℝ} (hs : 0 < s) : deriv (P M k w freq) (s : ℂ) ≠ 0 := by
  have hd (i : ι) : (freq i : ℂ)+(s : ℂ)^2 ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg (hfreq i) (sq_nonneg s)).ne'
  have h := (derivative (M : ℂ) (k : ℂ) (fun i => (w i : ℂ)) _ hd).comp (s : ℂ) (hasDerivAt_pow 2 (s : ℂ))
  change deriv ((Q (M:ℂ) (k:ℂ) (fun i => (w i : ℂ)) (fun i => (freq i : ℂ))) ∘ (fun x : ℂ => x^2)) _ ≠ 0
  rw [h.deriv]
  have he : slope (M : ℂ) (fun i => (w i : ℂ)) (fun i => (freq i : ℂ)) ((s : ℂ)^2) =
      (slope M w freq (s^2) : ℝ) := by simp [slope]
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (positive_slope hM hw hfreq _).ne') (by simp [hs.ne'])

/-- One simple RHP root; the cutoff is inclusive. -/
theorem negative_index (hM : 0 < M) (hk : k < 0) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i) :
    ∃ s : ℝ, 0 < s ∧ s ≤ Real.sqrt (-k/M) ∧ P M k w freq s = 0 ∧
      deriv (P M k w freq) (s : ℂ) ≠ 0 ∧ ∀ u : ℂ, 0 < u.re → P M k w freq u = 0 → u = s := by
  let b := -k/M
  have hb : 0 < b := div_pos (neg_pos.mpr hk) hM
  have h0 : Q M k w freq 0 = k := by simp [Q]
  have hend : 0 ≤ Q M k w freq b := by
    have hm : M*b = -k := by dsimp [b]; field_simp
    simp only [Q, hm, add_neg_cancel, zero_add]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (div_nonneg hb.le (add_pos (hfreq i) hb).le)
  have hc : ContinuousOn (Q M k w freq) (Icc 0 b) := fun x hx =>
    (derivative M k w freq (fun i => (add_pos_of_pos_of_nonneg (hfreq i) hx.1).ne')).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hb.le hc (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le.trans hk.le,hend⟩)
  have hxp : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  refine ⟨√x, Real.sqrt_pos.2 hxp, Real.sqrt_le_sqrt hx.2, ?_, simple hM hw hfreq (Real.sqrt_pos.2 hxp), ?_⟩
  · simp [real_eval, Real.sq_sqrt hx.1, hzero]
  · intro u hu hroot
    have him := rhp_real hM hw hfreq hu hroot
    have he : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [he, real_eval] at hroot
    have hh : Q M k w freq (u.re^2) = 0 := Complex.ofReal_eq_zero.mp hroot
    have heq := (monotone (k := k) hM hw hfreq).injOn (sq_nonneg u.re) hx.1 (hh.trans hzero.symm)
    rw [← heq,Real.sqrt_sq hu.le]
    exact he

theorem nonnegative_index (hM : 0 < M) (hk : 0 ≤ k) (hw : ∀ i, 0 ≤ w i) (hfreq : ∀ i, 0 < freq i)
    {s : ℂ} (hs : 0 < s.re) : P M k w freq s ≠ 0 := by
  intro hz
  have he : s = (s.re : ℂ) := Complex.ext rfl (by simp [rhp_real hM hw hfreq hs hz])
  rw [he,real_eval] at hz
  have hp := monotone (k := k) hM hw hfreq (show (0:ℝ) ∈ Ici 0 from (le_refl (0:ℝ))) (sq_nonneg s.re) (sq_pos_of_pos hs)
  simp [Q] at hp
  have hz' := Complex.ofReal_eq_zero.mp hz
  unfold Q at hz'
  linarith

theorem zero_coupling_endpoint (hM : 0 < M) (hk : k < 0) (freq : ι → ℝ) :
    P M k (fun _ => 0) freq (Real.sqrt (-k/M)) = 0 := by
  rw [real_eval,Real.sq_sqrt (div_pos (neg_pos.mpr hk) hM).le]
  apply Complex.ofReal_eq_zero.mpr
  simp only [Q,zero_mul,Finset.sum_const_zero,add_zero]
  field_simp
  ring

#print axioms im_identity
#print axioms rhp_real
#print axioms derivative
#print axioms monotone
#print axioms simple
#print axioms negative_index
#print axioms nonnegative_index
#print axioms zero_coupling_endpoint
end Light.H07
