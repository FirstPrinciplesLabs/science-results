import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace DeSitter.M1
open Filter Asymptotics
open scoped Topology

/-- Positive radial gap with one compactness threshold for the entire family. -/
theorem uniform_radial_gap {w₀ B : ℝ} (hw : 0 < w₀) (F : ℝ → ℝ → ℝ)
    (bound : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ w ≥ w₀, |F c w - w*Real.pi^2| ≤ B*c) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ w ≥ w₀, w₀*Real.pi^2/2 ≤ F c w := by
  have h : Tendsto (fun c : ℝ => B*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (f := fun c : ℝ => B*c)
  filter_upwards [bound, h.eventually_lt_const (show 0 < w₀*Real.pi^2/2 by positivity)]
    with c hc hs w hww
  linarith [(abs_le.mp (hc w hww)).1, mul_le_mul_of_nonneg_right hww (sq_nonneg Real.pi)]

/-- The nonzero Matsubara contribution is bounded. The simple slow pole has
rate s(k) tending to zero with k + γs + o(s) = 0 on the stable side. -/
theorem critical_slowing {T γ : ℝ} (hγ : 0 < γ) (variance rem s : ℝ → ℝ)
    (matsubara : ∀ᶠ k in 𝓝[>] (0:ℝ), variance k = T/k + rem k)
    (bounded : rem =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)))
    (pole : (fun k => k + γ*s k) =o[𝓝[>] (0:ℝ)] s) :
    (fun k => variance k - T/k) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) ∧
      Tendsto (fun k => (-1/s k)/(γ/k)) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · apply bounded.congr' _ (Filter.EventuallyEq.rfl)
    filter_upwards [matsubara] with k hk using by linarith
  · have hn : ∀ᶠ k in 𝓝[>] (0:ℝ), s k ≠ 0 := by
      filter_upwards [pole.def (show (0:ℝ)<1 by norm_num), self_mem_nhdsWithin] with k hk hkpos
      intro hz
      simp [hz] at hk
      exact (ne_of_gt hkpos) hk
    have ht := pole.tendsto_div_nhds_zero
    have ht' := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.div_const γ)
    apply Tendsto.congr' _ (by simpa using ht')
    filter_upwards [hn,self_mem_nhdsWithin] with k hs hk
    change 1 - (k+γ*s k)/s k/γ = _
    field_simp [hs, hγ.ne', (ne_of_gt hk : k ≠ 0)] <;> ring

/-- The controlled simple soft mode in the inverse response. The squared
and mixed terms are bounded jointly in (k,z). The model supplies the pole. -/
theorem slowing_from_pencil {T γ B : ℝ} (hγ : 0 < γ) (variance rem s : ℝ → ℝ)
    (P : ℝ × ℝ → ℝ)
    (matsubara : ∀ᶠ k in 𝓝[>] (0:ℝ), variance k = T/k + rem k)
    (bounded : rem =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)))
    (soft : Tendsto s (𝓝[>] 0) (𝓝 0)) (zero : ∀ᶠ k in 𝓝[>] 0, P (k,s k) = 0)
    (control : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ),
      |P p - (p.1+γ*p.2)| ≤ B*(|p.2|+|p.1|)*|p.2|) :
    (fun k => variance k - T/k) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) ∧
      Tendsto (fun k => (-1/s k)/(γ/k)) (𝓝[>] 0) (𝓝 1) := by
  apply critical_slowing hγ _ _ _ matsubara bounded
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have coeff : Tendsto (fun k : ℝ => B*(|s k|+|k|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (soft.abs.add hk.abs).const_mul B
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [(hk.prodMk_nhds soft).eventually control, zero, coeff.eventually_lt_const hε]
    with k hP hz hsmall
  change |P (k,s k) - (k+γ*s k)| ≤ _ at hP
  rw [hz,zero_sub,abs_neg] at hP
  exact hP.trans (mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg (s k)))

#print axioms slowing_from_pencil
#print axioms uniform_radial_gap
#print axioms critical_slowing
end DeSitter.M1
