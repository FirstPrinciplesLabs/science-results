import DeSitter.Top10.EnergyTails
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace DeSitter.Cond.H03
noncomputable section
open DeSitter.Top10 (tail)

def cap (K n : ℕ) (x : ℝ) := min (tail K x) n

private lemma mt (K : ℕ) : Measurable (tail K) := by
  unfold tail
  exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    continuous_abs.measurable measurable_const

private lemma pt (K : ℕ) (x : ℝ) : 0 ≤ tail K x ∧ tail K x ≤ |x| := by
  unfold tail; split_ifs <;> simp [abs_nonneg]

private lemma pc (K n : ℕ) (x : ℝ) : 0 ≤ cap K n x := le_min (pt K x).1 n.cast_nonneg

private lemma capInt (μ : ProbabilityMeasure ℝ) (K n : ℕ) : Integrable (cap K n) (μ : Measure ℝ) := by
  apply (integrable_const (n:ℝ)).mono' (((mt K).min measurable_const).aestronglyMeasurable)
  exact ae_of_all _ fun x => by change |cap K n x| ≤ _; rw [abs_of_nonneg (pc K n x)]; exact min_le_right _ _

private lemma remove_cap (μ : ProbabilityMeasure ℝ) (K : ℕ) (B : ℝ)
    (hb : ∀ n, (∫ x, cap K n x ∂(μ:Measure ℝ)) ≤ B) :
    Integrable (tail K) (μ:Measure ℝ) ∧ (∫ x, tail K x ∂(μ:Measure ℝ)) ≤ B := by
  have hB : 0 ≤ B := (integral_nonneg (pc K 0)).trans (hb 0)
  have hlim : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (cap K n x) ∂(μ:Measure ℝ))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (tail K x) ∂(μ:Measure ℝ))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; exact (((mt K).min measurable_const).ennreal_ofReal).aemeasurable
    · exact ae_of_all _ fun x m n h => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast h))
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈tail K x⌉₊] with n hn
      have hx : tail K x ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp [cap,hx]
  have hle : (∫⁻ x, ENNReal.ofReal (tail K x) ∂(μ:Measure ℝ)) ≤ ENNReal.ofReal B := by
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    rw [←ofReal_integral_eq_lintegral_ofReal (capInt μ K n) (ae_of_all _ (pc K n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hint : Integrable (tail K) (μ:Measure ℝ) := ⟨(mt K).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (pt K x).1)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (pt K x).1)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle

private lemma tail_vanish (μ : ProbabilityMeasure ℝ) (p : ℕ)
    (h : Integrable (fun x : ℝ => |x|^p) (μ:Measure ℝ)) (hp : p ≠ 0) :
    Tendsto (fun K => ∫ x, (tail K x)^p ∂(μ:Measure ℝ)) atTop (𝓝 0) := by
  rw [←integral_zero ℝ ℝ (μ := (μ:Measure ℝ))]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => |x|^p)
  · exact Eventually.of_forall fun K => ((mt K).pow_const _).aestronglyMeasurable
  · exact Eventually.of_forall fun K => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (pt K x).1 p)]
      exact pow_le_pow_left₀ (pt K x).1 (pt K x).2 _
  · exact h
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
    have hx : |x| ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp [tail,not_lt.mpr hx,hp]

private lemma of_caps {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hset : ∀ S, MeasurableSet S → Tendsto (fun i => μ i S) l (𝓝 (ν S)))
    (hν : Integrable (fun x : ℝ => x) (ν:Measure ℝ))
    (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hb : ∀ i K n, (∫ x, cap K n x ∂(μ i:Measure ℝ)) ≤ B K) :
    (∀ K i, (∫ x, tail K x ∂(μ i:Measure ℝ)) ≤ B K) ∧
    Tendsto (fun i => ∫ x, x ∂(μ i:Measure ℝ)) l (𝓝 (∫ x, x ∂(ν:Measure ℝ))) := by
  have h := fun i K => remove_cap (μ i) K (B K) (hb i K)
  refine ⟨fun K i => (h i K).2,DeSitter.Top10.energy_mean_return l μ ν hset hν ?_ ?_⟩
  · apply Eventually.of_forall
    intro i
    apply (h i 0).1.mono' measurable_id.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      by_cases hx : x = 0
      · simp [tail,hx]
      · simp [tail,abs_pos.mpr hx]
  · intro ε hε
    filter_upwards [hB.eventually_lt_const hε] with K hK
    exact Eventually.of_forall fun i => (h i K).2.trans_lt hK

/-- X i K n is the positive compressed bounded truncation after the trace
preserving flow. Pairing it with the order unit recovers the vacuum law;
pairing it with the bounded density k gives the prepared outcome law. -/
theorem bounded_density_return {ι A O : Type*} [AddCommGroup A] [Module ℝ A] [Preorder A]
    [Preorder O] [Zero O] (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot]
    (μ : ι → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hset : ∀ S, MeasurableSet S → Tendsto (fun i => μ i S) l (𝓝 (ν S)))
    (hν : Integrable (fun x : ℝ => x) (ν:Measure ℝ))
    (k one : A) (C : ℝ) (hC : 0 ≤ C) (hk : k ≤ C • one)
    (tracePair : O → A →ₗ[ℝ] ℝ) (hpos : ∀ X, 0 ≤ X → Monotone (tracePair X))
    (X : ι → ℕ → ℕ → O) (hX : ∀ i K n, 0 ≤ X i K n)
    (hv : ∀ i K n, tracePair (X i K n) one = ∫ x, cap K n x ∂(ν:Measure ℝ))
    (hm : ∀ i K n, tracePair (X i K n) k = ∫ x, cap K n x ∂(μ i:Measure ℝ)) :
    (∀ K i, (∫ x, tail K x ∂(μ i:Measure ℝ)) ≤ C * ∫ x, tail K x ∂(ν:Measure ℝ)) ∧
    Tendsto (fun i => ∫ x, x ∂(μ i:Measure ℝ)) l (𝓝 (∫ x, x ∂(ν:Measure ℝ))) := by
  have hi := hν.norm
  have lim := tail_vanish ν 1 (by simpa using hi) one_ne_zero
  apply of_caps l μ ν hset hν _ (by simpa using lim.const_mul C)
  intro i K n
  rw [←hm]
  calc
    _ ≤ tracePair (X i K n) (C • one) := hpos _ (hX i K n) hk
    _ = C * ∫ x, cap K n x ∂(ν:Measure ℝ) := by rw [map_smul,hv]; rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply integral_mono (capInt ..) (hi.mono' (mt K).aestronglyMeasurable ?_) (fun x => min_le_left _ _)
      exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (pt K x).1] using (pt K x).2

/-- The L² tracial vector X i K n represents D₂ of the bounded spectral
truncation after the flow. Its squared vacuum comparison is the spectral
formula for ‖cap(A)Ω‖². -/
theorem l2_density_return {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot] (μ : ι → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hset : ∀ S, MeasurableSet S → Tendsto (fun i => μ i S) l (𝓝 (ν S)))
    (hν : MemLp (fun x : ℝ => x) 2 (ν:Measure ℝ)) (k : H) (X : ι → ℕ → ℕ → H)
    (hm : ∀ i K n, inner ℝ k (X i K n) = ∫ x, cap K n x ∂(μ i:Measure ℝ))
    (hcontract : ∀ i K n, ‖X i K n‖ ≤ Real.sqrt (∫ x, (cap K n x)^2 ∂(ν:Measure ℝ))) :
    (∀ K i, (∫ x, tail K x ∂(μ i:Measure ℝ)) ≤ ‖k‖ * Real.sqrt (∫ x, (tail K x)^2 ∂(ν:Measure ℝ))) ∧
    Tendsto (fun i => ∫ x, x ∂(μ i:Measure ℝ)) l (𝓝 (∫ x, x ∂(ν:Measure ℝ))) := by
  have hi := hν.integrable_sq
  have lim := tail_vanish ν 2 (by simpa using hi) (by decide)
  apply of_caps l μ ν hset (hν.integrable (by norm_num)) _ (by simpa using lim.sqrt.const_mul ‖k‖)
  intro i K n
  rw [←hm]
  apply (real_inner_le_norm k _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg k)
  apply (hcontract i K n).trans
  apply Real.sqrt_le_sqrt
  have bound (x : ℝ) := pow_le_pow_left₀ (pt K x).1 (pt K x).2 2
  have it : Integrable (fun x => (tail K x)^2) (ν:Measure ℝ) := hi.mono' ((mt K).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using bound x)
  have bc (x : ℝ) := pow_le_pow_left₀ (pc K n x) (min_le_left (tail K x) (n:ℝ)) 2
  apply integral_mono (it.mono' (((mt K).min measurable_const).pow_const _).aestronglyMeasurable ?_) it bc
  exact ae_of_all _ fun x => by simpa [cap,Real.norm_eq_abs] using bc x

#print axioms bounded_density_return
#print axioms l2_density_return
end
end DeSitter.Cond.H03
