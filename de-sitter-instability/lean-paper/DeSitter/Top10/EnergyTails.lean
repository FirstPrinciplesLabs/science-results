import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
namespace DeSitter.Top10
noncomputable section

private def clip (K : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => max (-K:ℝ) (min x K))
    (by fun_prop) K (by intro x; rw [Real.norm_eq_abs,abs_le]; constructor <;> simp)

def tail (K : ℕ) (x : ℝ) := if (K:ℝ) < |x| then |x| else 0

private theorem clip_error (K : ℕ) (x : ℝ) : |x-clip K x| ≤ tail K x := by
  change |x-max (-K:ℝ) (min x K)| ≤ _
  unfold tail
  split_ifs <;> rw [abs_le] <;> rcases le_total 0 x with h|h <;>
    simp_all [abs_of_nonneg,abs_of_nonpos] <;> grind

private theorem integral_error (μ : ProbabilityMeasure ℝ) (K : ℕ)
    (h : Integrable (fun x : ℝ => x) (μ : Measure ℝ)) :
    |(∫ x, x ∂(μ : Measure ℝ)) - ∫ x, clip K x ∂(μ : Measure ℝ)| ≤
      ∫ x, tail K x ∂(μ : Measure ℝ) := by
  rw [← integral_sub h ((clip K).integrable (μ := (μ : Measure ℝ)))]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm (μ := (μ : Measure ℝ)) (fun x : ℝ => x-clip K x)).trans
  apply integral_mono ((h.sub ((clip K).integrable (μ := (μ : Measure ℝ)))).norm)
  · change Integrable (({x : ℝ | (K:ℝ) < |x|}).indicator (fun x => |x|)) _
    simpa only [Real.norm_eq_abs] using
      h.norm.indicator (measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (abs : ℝ → ℝ)))
  · exact clip_error K

/-- Setwise return and late uniform absolute-first-moment tails, for real outcome laws.
Integrability at late times is included in the L¹ uniform-integrability premise. -/
theorem energy_mean_return {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hset : ∀ S, MeasurableSet S → Tendsto (fun i => μ i S) l (𝓝 (ν S)))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hfinite : ∀ᶠ i in l, Integrable (fun x : ℝ => x) (μ i : Measure ℝ))
    (hui : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ i in l,
      (∫ x, tail K x ∂(μ i : Measure ℝ)) < ε) :
    Tendsto (fun i => ∫ x, x ∂(μ i : Measure ℝ)) l (𝓝 (∫ x, x ∂(ν : Measure ℝ))) := by
  have weak : Tendsto μ l (𝓝 ν) := tendsto_of_forall_isOpen_le_liminf
    (fun S hS => (hset S hS.measurableSet).liminf_eq.ge)
  have vanish : Tendsto (fun K => ∫ x, tail K x ∂(ν : Measure ℝ)) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := (ν : Measure ℝ))]
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => |x|)
    · exact Eventually.of_forall fun K => (show Measurable (tail K) by exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (abs : ℝ → ℝ))) (continuous_abs.measurable : Measurable (abs : ℝ → ℝ)) measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun K => ae_of_all _ fun x => by simp [tail]; split_ifs <;> simp
    · exact hν.norm
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⌈|x|⌉₊)] with K hK
      have hle : |x| ≤ (K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
      unfold tail
      simp [not_lt.mpr hle]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨K,h1,h2⟩ := ((hui _ he).and (vanish.eventually_lt_const he)).exists
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (clip K)
  filter_upwards [hfinite,h1,Metric.tendsto_nhds.mp hc _ he] with i hi ht hc
  have a := integral_error (μ i) K hi
  have b := integral_error ν K hν
  rw [Real.dist_eq] at hc ⊢
  rw [abs_lt] at hc ⊢
  rw [abs_le] at a b
  constructor <;> linarith [hc.1,hc.2,a.1,a.2,b.1,b.2]

#print axioms energy_mean_return
end
end DeSitter.Top10
