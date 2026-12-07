import DeSitter.M3.Clocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- The affine-lapse primitive, retaining the endpoint logarithm. -/
private lemma affine_time {c d x L : ℝ} (hc : 0<c) (hd : 0≤d) (hx : 0<x) (hL : x≤L) :
    (∫ u in x..L, (c*u+d)⁻¹) = (log (c*L+d)-log (c*x+d))/c := by
  have hp (u : ℝ) (hu : u ∈ uIcc x L) : 0<c*u+d := by
    rw [uIcc_of_le hL] at hu; exact add_pos_of_pos_of_nonneg (mul_pos hc (hx.trans_le hu.1)) hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => log (c*u+d)/c) (f' := fun u => (c*u+d)⁻¹)
    (a := x) (b := L) (fun u hu => by
      convert (((((hasDerivAt_id u).const_mul c).add_const d).log (hp u hu).ne').div_const c) using 1 <;>
        first | rfl | (dsimp; field_simp)) (by
      apply ContinuousOn.intervalIntegrable
      exact (continuousOn_const.mul continuousOn_id |>.add continuousOn_const).inv₀ (fun u hu => (hp u hu).ne'))
  rw [h]; ring

/-- Uniform comparison, including beta=0. f is the inward reference lapse
and p the coefficient of emitted energy in the perturbed lapse. -/
theorem uniform_clock_error {f p : ℝ → ℝ} {L c : ℝ} (hL : 0<L) (hc : 0<c)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 L)) (zero : f 0=0) (df : HasDerivAt f c 0)
    (static : ∀ x ∈ Ioc 0 L, 0<f x)
    (ps : ContDiffOn ℝ 1 p (Icc 0 L)) (pp : ∀ x ∈ Icc 0 L, 0<p x) :
    ∃ K : ℝ, ∀ β ≥ 0, ∀ x ∈ Ioc 0 L,
      |(∫ u in x..L, (f u+β*p u)⁻¹)-
        (log (c*L+β*p 0)-log (c*x+β*p 0))/c| ≤ K := by
  obtain ⟨m,C,hm,bounds⟩ := horizon_bounds hL hc smooth zero df static
  obtain ⟨D,derr⟩ := exists_taylor_mean_remainder_bound (n := 0) hL.le ps
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) ps.continuousOn
  let k := min m (p a)
  let j := min c (p 0)
  have hk : 0<k := lt_min hm (pp a ha)
  have hj : 0<j := lt_min hc (pp 0 (left_mem_Icc.mpr hL.le))
  let B := (|C|+|D|)/(k*j)
  have hB : 0≤B := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_pos hk hj).le
  refine ⟨B*L,?_⟩
  intro β hβ x hx
  let F := fun u => f u+β*p u
  let A := fun u => c*u+β*p 0
  have region {u} (hu : u ∈ Icc x L) : u ∈ Ioc 0 L := ⟨hx.1.trans_le hu.1,hu.2⟩
  have lower (u : ℝ) (hu : u ∈ Icc x L) :
      k*(u+β) ≤ F u ∧ j*(u+β) ≤ A u := by
    have hu' := region hu
    have hmin' : p a ≤ p u := hmin ⟨hu'.1.le,hu'.2⟩
    dsimp [F,A]; rw [mul_add,mul_add]
    constructor <;> apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hu'.1.le).trans (bounds u hu').1
    · simpa [mul_comm β] using mul_le_mul_of_nonneg_right ((min_le_right ..).trans hmin' : k≤p u) hβ
    · exact mul_le_mul_of_nonneg_right (min_le_left ..) hu'.1.le
    · simpa [mul_comm β] using mul_le_mul_of_nonneg_right (min_le_right c (p 0)) hβ
  have posF (u : ℝ) (hu : u ∈ Icc x L) := (mul_pos hk (add_pos_of_pos_of_nonneg (region hu).1 hβ)).trans_le (lower u hu).1
  have posA (u : ℝ) (hu : u ∈ Icc x L) := (mul_pos hj (add_pos_of_pos_of_nonneg (region hu).1 hβ)).trans_le (lower u hu).2
  have estimate (u : ℝ) (hu : u ∈ Icc x L) : |(F u)⁻¹-(A u)⁻¹| ≤ B := by
    have hu' := region hu
    have dp : |p u-p 0| ≤ D*u := by simpa [taylor_within_zero_eval] using derr u ⟨hu'.1.le,hu'.2⟩
    have sumpos := add_pos_of_pos_of_nonneg hu'.1 hβ
    have err : |F u-A u| ≤ (|C|+|D|)*(u+β)^2 := calc
      |F u-A u| = |(f u-c*u)+β*(p u-p 0)| := by dsimp [F,A]; congr 1; ring
      _ ≤ |f u-c*u| + |β*(p u-p 0)| := abs_add_le _ _
      _ ≤ |C| * u^2+β*(|D| * u) := by
        rw [abs_mul,abs_of_nonneg hβ]; gcongr
        · exact (bounds u hu').2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
        · exact dp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu'.1.le)
      _ ≤ _ := by
        nlinarith [mul_nonneg (abs_nonneg C) (mul_nonneg hu'.1.le hβ),
          mul_nonneg (abs_nonneg D) (mul_nonneg hu'.1.le hβ),
          mul_nonneg (abs_nonneg C) (sq_nonneg β),mul_nonneg (abs_nonneg D) (sq_nonneg β),
          mul_nonneg (abs_nonneg D) (sq_nonneg u)]
    have prod := mul_le_mul (lower u hu).1 (lower u hu).2 (mul_pos hj sumpos).le (posF u hu).le
    have eqn : (F u)⁻¹-(A u)⁻¹ = -(F u-A u)/(F u*A u) := by field_simp [(posF u hu).ne',(posA u hu).ne']; ring
    rw [eqn,abs_div,abs_neg,abs_of_pos (mul_pos (posF u hu) (posA u hu))]
    apply (div_le_iff₀ (mul_pos (posF u hu) (posA u hu))).mpr
    refine err.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left prod hB))
    dsimp [B]; field_simp [hk.ne',hj.ne']
  have sub := Icc_subset_Icc hx.1.le (le_refl L)
  have iF : IntervalIntegrable (fun u => (F u)⁻¹) volume x L :=
    (((smooth.continuousOn.mono sub).add (continuousOn_const.mul (ps.continuousOn.mono sub))).inv₀
      (fun u hu => (posF u hu).ne')).intervalIntegrable_of_Icc hx.2
  have iA : IntervalIntegrable (fun u => (A u)⁻¹) volume x L :=
    (((continuousOn_const.mul continuousOn_id).add continuousOn_const).inv₀
      (fun u hu => (posA u hu).ne')).intervalIntegrable_of_Icc hx.2
  rw [← affine_time hc (mul_nonneg hβ (pp 0 (left_mem_Icc.mpr hL.le)).le) hx.1 hx.2]
  change |(∫ u in x..L,(F u)⁻¹) - ∫ u in x..L,(A u)⁻¹| ≤ _
  rw [← intervalIntegral.integral_sub iF iA,intervalIntegral.integral_of_le hx.2]
  calc
    |∫ u in Ioc x L, (F u)⁻¹-(A u)⁻¹| ≤ ∫ _ in Ioc x L, B := norm_integral_le_of_norm_le (f := fun u => (F u)⁻¹-(A u)⁻¹) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => estimate u ⟨hu.1.le,hu.2⟩)
    _ ≤ B*L := by rw [← intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_const]; simp only [smul_eq_mul]; nlinarith [mul_nonneg hB hx.1.le]

#print axioms uniform_clock_error
end DeSitter.M3
