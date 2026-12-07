import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic
open Filter Set
open scoped ENNReal Topology
namespace DeSitter.M4

private theorem iterated_limit {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ℕ → ι → α} {v : ℕ → α} {a : α}
    (inner : ∀ k, Tendsto (f k) l (𝓝 (v k))) (outer : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun p : ℕ × ι => f p.1 p.2) (atTop.curry l) (𝓝 a) := by
  apply tendsto_nhds.mpr
  intro S hS ha
  apply eventually_curry_iff.mpr
  filter_upwards [outer (hS.mem_nhds ha)] with k hk
  exact (inner k) (hS.mem_nhds hk)

/-- Means are extended nonnegative expectations. cut is the expectation of
the bounded truncation. The reference truncations increase to its mean
(monotone convergence); their convergence alone suffices here. -/
theorem late_tail_alternative {ι : Type*} (l : Filter ι) (mean : ι → ℝ≥0∞)
    (cut : ℕ → ι → ℝ≥0∞) (refCut : ℕ → ℝ≥0∞) {a : ℝ≥0∞}
    (pos : ∀ k i, cut k i ≤ mean i)
    (ret : ∀ k, Tendsto (cut k) l (𝓝 (refCut k)))
    (ref : Tendsto refCut atTop (𝓝 a)) :
    (a ≠ ∞ → (Tendsto mean l (𝓝 a) ↔
      Tendsto (fun p : ℕ × ι => mean p.2 - cut p.1 p.2) (atTop.curry l) (𝓝 0))) ∧
    (a = ∞ → Tendsto mean l (𝓝 ∞)) := by
  have hcut := iterated_limit ret ref
  constructor
  · intro ha
    constructor
    · intro h
      have hm := iterated_limit (fun _ : ℕ => h) (tendsto_const_nhds (x := a))
      simpa using ENNReal.Tendsto.sub hm hcut (Or.inl ha)
    · intro h
      have hm := h.add hcut
      simp only [tsub_add_cancel_of_le (pos _ _), zero_add] at hm
      intro S hS
      exact (eventually_curry_iff.mp (hm hS)).exists.choose_spec
  · rintro rfl
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨k,hk⟩ := (ref.eventually_const_lt hb).exists
      exact ((ret k).eventually_const_lt hk).mono fun i hi => hi.trans_le (pos k i)
    · simp

open MeasureTheory in
/-- For measured laws, the tail is the actual expectation of X−min(X,K),
and monotone convergence computes the reference mean, including infinity. -/
theorem measured_tail_alternative {ι Ω : Type*} [MeasurableSpace Ω] (l : Filter ι)
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure Ω)
    (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (ret : ∀ k : ℕ, Tendsto (fun i => ∫⁻ x, min (X x) k ∂μ i) l
      (𝓝 (∫⁻ x, min (X x) k ∂ν))) :
    let a := ∫⁻ x, X x ∂ν
    (a ≠ ∞ → (Tendsto (fun i => ∫⁻ x, X x ∂μ i) l (𝓝 a) ↔
      Tendsto (fun p : ℕ × ι => ∫⁻ x, X x - min (X x) p.1 ∂μ p.2)
        (atTop.curry l) (𝓝 0))) ∧
    (a = ∞ → Tendsto (fun i => ∫⁻ x, X x ∂μ i) l (𝓝 ∞)) := by
  intro a
  have ref : Tendsto (fun k : ℕ => ∫⁻ x, min (X x) k ∂ν) atTop (𝓝 a) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun _ => (hX.min measurable_const).aemeasurable
    · exact .of_forall fun x i j hij => min_le_min_left _ (by exact_mod_cast hij)
    · exact .of_forall fun x => by
        simpa using (tendsto_const_nhds (x := X x)).min ENNReal.tendsto_nat_nhds_top
  have h := late_tail_alternative l (fun i => ∫⁻ x, X x ∂μ i)
    (fun k i => ∫⁻ x, min (X x) k ∂μ i) _ (fun k i => lintegral_mono (fun x => min_le_left _ _)) ret ref
  have eqn (k : ℕ) (i : ι) : (∫⁻ x, X x-min (X x) k ∂μ i) =
      (∫⁻ x, X x ∂μ i) - ∫⁻ x, min (X x) k ∂μ i := by
    apply lintegral_sub (hX.min measurable_const) _ (.of_forall fun x => min_le_left _ _)
    have hle := lintegral_mono (μ := μ i) (fun x : Ω => min_le_right (X x) (k : ℝ≥0∞))
    exact ne_top_of_le_ne_top (by simp) hle
  simpa only [eqn] using h

#print axioms measured_tail_alternative
#print axioms late_tail_alternative
end DeSitter.M4
