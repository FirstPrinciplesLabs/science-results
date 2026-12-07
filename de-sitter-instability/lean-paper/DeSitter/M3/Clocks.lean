import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- x is inward distance from the old cosmological horizon. -/
def travel (f : ℝ → ℝ) (b L x : ℝ) := 2*b*∫ u in x..L, (f u)⁻¹

lemma horizon_bounds {f : ℝ → ℝ} {L c : ℝ} (hL : 0<L) (hc : 0<c)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 L)) (zero : f 0=0) (slope0 : HasDerivAt f c 0)
    (static : ∀ x ∈ Ioc 0 L, 0<f x) :
    ∃ m C : ℝ, 0<m ∧ ∀ x ∈ Ioc 0 L, m*x ≤ f x ∧ |f x-c*x| ≤ C*x^2 := by
  have cont : ContinuousOn (dslope f 0) (Icc 0 L) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hn
    · exact (continuousAt_dslope_same.mpr slope0.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hn).mpr (smooth.continuousOn x hx)
  have val (x : ℝ) (h : x ≠ 0) : dslope f 0 x = f x/x := by
    simp [dslope_of_ne _ h,slope_fun_def_field,zero]
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) cont
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hL.le smooth
  refine ⟨dslope f 0 a,C,?_,?_⟩
  · rcases eq_or_ne a 0 with rfl | hn
    · simpa [dslope_same,slope0.deriv] using hc
    · have hp := lt_of_le_of_ne ha.1 hn.symm
      rw [val a hn]; exact div_pos (static _ ⟨hp,ha.2⟩) hp
  · intro x hx
    have hx' : x ∈ Icc 0 L := ⟨hx.1.le,hx.2⟩
    have h : dslope f 0 a ≤ dslope f 0 x := hm hx'
    rw [val x hx.1.ne'] at h
    refine ⟨(le_div_iff₀ hx.1).mp h,?_⟩
    have der := slope0.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hL) 0 (left_mem_Icc.mpr hL.le))
    simpa [taylorWithinEval_succ,taylor_within_zero_eval,zero,iteratedDerivWithin_one,der,mul_comm] using hC x hx'

/-- G09. The logarithmic singularity has a finite part at a simple C² horizon. -/
theorem reference_clock {f : ℝ → ℝ} {b L c : ℝ} (hL : 0<L) (hc : 0<c) (_hb : 0<b)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 L)) (zero : f 0=0) (slope0 : HasDerivAt f c 0)
    (static : ∀ x ∈ Ioc 0 L, 0<f x) :
    ∃ A : ℝ, Tendsto (fun x => travel f b L x + (2*b/c)*log x) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨m,C,hm,bounds⟩ := horizon_bounds hL hc smooth zero slope0 static
  let g := fun x => (f x)⁻¹-(c*x)⁻¹
  have cont : ContinuousOn g (Ioc 0 L) :=
    ((smooth.continuousOn.mono Ioc_subset_Icc_self).inv₀ (fun x hx => (static x hx).ne')).sub
      ((continuousOn_const.mul continuousOn_id).inv₀ (fun x hx => (mul_pos hc hx.1).ne'))
  have ig : IntervalIntegrable g volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
    apply (integrableOn_const (C := C/(m*c)) (hs := measure_Ioc_lt_top.ne)).mono'
      (cont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hf := static x hx
    have ex : g x = -(f x-c*x)/(f x*(c*x)) := by dsimp [g]; field_simp [hx.1.ne']; ring
    rw [Real.norm_eq_abs,ex,abs_div,abs_neg,abs_of_pos (mul_pos hf (mul_pos hc hx.1))]
    apply (div_le_div_iff₀ (mul_pos hf (mul_pos hc hx.1)) (mul_pos hm hc)).mpr
    obtain ⟨low,high⟩ := bounds x hx
    have cpos : 0≤C := by by_contra! hh; nlinarith [mul_neg_of_neg_of_pos hh (sq_pos_of_pos hx.1),abs_nonneg (f x-c*x)]
    nlinarith [mul_le_mul_of_nonneg_right high (mul_pos hm hc).le,
      mul_le_mul_of_nonneg_right low (mul_nonneg cpos (mul_pos hc hx.1).le)]
  have below : ∀ᶠ x in 𝓝[>] (0:ℝ), x<L := (eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds
  have near : Icc (0:ℝ) L ∈ 𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin,below] with x (hx : 0<x) hxL
    exact ⟨hx.le,hxL.le⟩
  let A := 2*b*(∫ x in (0:ℝ)..L, g x)+(2*b/c)*log L
  refine ⟨A,?_⟩
  have left := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := L) (f := g) (μ := volume) (by rw [uIcc_of_le hL.le,integrableOn_Icc_iff_integrableOn_Ioc]; exact ig.1)
  have hlim : Tendsto (fun x => ∫ u in x..L, g u) (𝓝[>] 0) (𝓝 (∫ u in (0:ℝ)..L,g u)) := by
    have hh := left 0 left_mem_uIcc
    rw [uIcc_of_le hL.le] at hh
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 L] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, near⟩
    exact hh.tendsto.comp ht
  apply ((hlim.const_mul (2*b)).add_const ((2*b/c)*log L)).congr'
  filter_upwards [self_mem_nhdsWithin,below] with x hx hxL
  have x0 : 0<x := hx
  have hi := Icc_subset_Icc x0.le (le_refl L)
  have if' := ((smooth.continuousOn.mono hi).inv₀ (fun u hu => (static _ ⟨x0.trans_le hu.1,hu.2⟩).ne')).intervalIntegrable_of_Icc (μ := volume) hxL.le
  have ii : IntervalIntegrable (fun u : ℝ => u⁻¹) volume x L :=
    (continuousOn_id.inv₀ (fun u hu => (x0.trans_le hu.1).ne')).intervalIntegrable_of_Icc hxL.le
  have eq : g = fun u => (f u)⁻¹-c⁻¹*u⁻¹ := by funext u; simp [g,mul_inv_rev,mul_comm]
  rw [eq]; dsimp only
  rw [intervalIntegral.integral_sub (f := fun t => (f t)⁻¹) if' (ii.const_mul _),intervalIntegral.integral_const_mul,
    integral_inv (by rw [uIcc_of_le hxL.le]; exact fun h => x0.not_ge h.1),log_div hL.ne' x0.ne']
  dsimp [travel]; ring

/-- G10. Fixed beta gives a regular perturbed endpoint. Taking the ratio of
the two endpoint slopes gives the remaining lived time per unit old lapse. -/
theorem lived_clock {f D : ℝ → ℝ} {L c b β R : ℝ} {n : ℕ} (hL : 0<L) (hc : 0<c)
    (hβ : 0<β) (hR : 0<R) (zero : f 0=0) (df : HasDerivAt f c 0)
    (endpoint : D 0=β/R^n) (hD : ContinuousOn D (Icc 0 L)) (static : ∀ x ∈ Icc 0 L, 0<D x) :
    Tendsto (travel D b L) (𝓝[>] 0) (𝓝 (travel D b L 0)) ∧
      Tendsto (fun x => (travel D b L 0-travel D b L x)/f x) (𝓝[>] 0) (𝓝 (2*b*R^n/(c*β))) := by
  have hi := (hD.inv₀ (fun x hx => (static x hx).ne')).intervalIntegrable_of_Icc (μ := volume) hL.le
  have cont := hD 0 (left_mem_Icc.mpr hL.le)
  have below : ∀ᶠ x in 𝓝[>] (0:ℝ), x<L := (eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds
  have near : Icc (0:ℝ) L ∈ 𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin,below] with x (hx : 0<x) hxL
    exact ⟨hx.le,hxL.le⟩
  have d := intervalIntegral.integral_hasDerivWithinAt_left (s := Ici 0) (t := Ioi 0) hi
    ⟨Icc 0 L,near,(hD.inv₀ (fun x hx => (static x hx).ne')).aestronglyMeasurable measurableSet_Icc⟩
    ((cont.inv₀ (static _ (left_mem_Icc.mpr hL.le)).ne').mono_of_mem_nhdsWithin near)
  have dt := d.const_mul (2*b)
  change HasDerivWithinAt (travel D b L) _ (Ici 0) 0 at dt
  have l1 := dt.continuousWithinAt.mono Ioi_subset_Ici_self
  have lim := hasDerivWithinAt_iff_tendsto_slope.mp dt
  have lf := df.tendsto_slope
  refine ⟨l1,?_⟩
  have ht : Tendsto (slope (travel D b L) 0) (𝓝[>] 0) (𝓝 _) :=
    lim.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ Ici 0 \ {0} from fun _ (hx : 0 < _) => ⟨hx.le,hx.ne'⟩))
  have hf := lf.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => hx.ne'))
  have ratio := ht.neg.div hf hc.ne'
  convert ratio.congr' (f₂ := fun x => (travel D b L 0-travel D b L x)/f x) ?_ using 2
  · change _ = -(2*b * -(D 0)⁻¹)/c
    rw [endpoint]; field_simp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ (0:ℝ) := ne_of_gt hx
    simp only [Pi.div_apply, slope_fun_def_field,zero,sub_zero]
    field_simp [hn]; ring

#print axioms horizon_bounds
#print axioms reference_clock
#print axioms lived_clock
end DeSitter.M3
