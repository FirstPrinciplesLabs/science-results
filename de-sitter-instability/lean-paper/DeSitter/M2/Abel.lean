import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Tactic
open Filter Finset
open scoped Topology
namespace DeSitter.M2

/-- Radial Abel mean at any unit boundary frequency. The difference series
telescopes, so ordinary Abel continuity applies to its power series. -/
theorem radial_abel (a : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 0))
    {M : ℝ} (hb : ∀ n, ‖a n‖ ≤ M) {ζ : ℂ} (hu : ‖ζ‖ = 1) :
    Tendsto (fun r : ℝ => (1-(r:ℂ))*(∑' n, a n*((r:ℂ)*ζ)^n))
      (𝓝[<] 1) (𝓝 0) := by
  let b (n : ℕ) := a n * ζ^n
  have normb n : ‖b n‖ = ‖a n‖ := by simp [b,hu]
  have lim : Tendsto b atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [normb] using tendsto_zero_iff_norm_tendsto_zero.mp ha
  let d (n : ℕ) := b (n+1)-b n
  have tel n : ∑ i ∈ range n, d i = b n-b 0 := sum_range_sub b n
  have hd : Tendsto (fun n => ∑ i ∈ range n, d i) atTop (𝓝 (-b 0)) := by
    simpa only [tel,zero_sub] using lim.sub_const (b 0)
  have hab := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hd
  rw [tendsto_map'_iff] at hab
  have hr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := (hr.mul hab).const_add (b 0)
  simp only [one_mul,add_neg_cancel] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with r hr1 hr0
  have hlt : r < 1 := hr1
  let z : ℂ := r
  have summ (k : ℕ) : Summable (fun n => b (n+k)*z^n) := by
    apply Summable.of_norm_bounded (g := fun n => M*r^n) ((summable_geometric_of_lt_one hr0.le hlt).mul_left M)
    intro n
    simp only [norm_mul,normb,norm_pow,z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    gcongr
    exact hb _
  have s₀ : Summable (fun n => b n*z^n) := by simpa using summ 0
  have hs := s₀.tsum_eq_zero_add
  simp only [pow_zero,mul_one,pow_succ,← mul_assoc,tsum_mul_right] at hs
  change b 0 + z*(∑' n, d n*z^n) = _
  simp_rw [d,sub_mul]
  rw [Summable.tsum_sub (summ 1) s₀]
  have eq : (fun n => a n*((r:ℂ)*ζ)^n) = fun n => b n*z^n := by
    funext n; simp only [b,z,mul_pow]; ring
  rw [eq]
  change _ = 1*_ - z*_
  linear_combination -hs

#print axioms radial_abel
end DeSitter.M2
