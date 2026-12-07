import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
open Filter Set Real MeasureTheory
open scoped Topology
namespace DeSitter.M4

/-- Uniform up to an open endpoint in log momentum. -/
theorem fixed_shell_bound {n A B : ℝ → ℝ} {a b U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ode : ∀ x ∈ Ico a b, HasDerivWithinAt n (A x + B x*n x) (Ici x) x)
    (cont : ContinuousOn n (Ico a b))
    (rates : ∀ x ∈ Ico a b, |A x| ≤ U ∧ |B x| ≤ V) :
    ∀ t ∈ Ico a b, |n t| ≤ gronwallBound |n a| V U (b-a) := by
  intro t ht
  have sub : Icc a t ⊆ Ico a b := fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  have sub' : Ico a t ⊆ Ico a b := fun _ hx => ⟨hx.1,hx.2.trans ht.2⟩
  apply le_trans (norm_le_gronwallBound_of_norm_deriv_right_le (cont.mono sub)
    (fun x hx => ode x (sub' hx)) (le_refl _) (K := V) (ε := U) ?_ t ⟨ht.1,le_rfl⟩)
  · exact gronwallBound_mono (abs_nonneg _) hU hV (sub_le_sub_right ht.2.le a)
  · intro x hx
    obtain ⟨ha,hb⟩ := rates x (sub' hx)
    simpa [Real.norm_eq_abs,abs_mul,add_comm] using
      (abs_add_le (A x) (B x*n x)).trans (add_le_add ha
        (by simpa [abs_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg (n x))))

theorem finite_memory {J : ℝ → ℝ} (hJ : IntegrableOn J (Ioi 0)) :
    Tendsto (fun T => ∫ t in (0:ℝ)..T, J t) atTop (𝓝 (∫ t in Ioi (0:ℝ), J t)) ∧
    Tendsto (fun T => (∫ t in (0:ℝ)..T, J t)/T) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hJ (tendsto_id (α := ℝ))
  exact ⟨h, by simpa [div_eq_mul_inv] using h.mul tendsto_inv_atTop_zero⟩

/-- A translating profile returns uniformly on every bounded time window
while its total excess is conserved. -/
theorem translated_memory (T : ℝ) :
    (∫ x : ℝ, (Ioc T (T+1)).indicator (fun _ => (1:ℝ)) x) = 1 ∧
    ∀ R : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x ∈ Icc (-R) R,
      (Ioc t (t+1)).indicator (fun _ => (1:ℝ)) x = 0 := by
  constructor
  · simp [integral_indicator measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith : T ≤ T+1)]
  · intro R
    filter_upwards [eventually_ge_atTop R] with t ht x hx
    exact indicator_of_notMem (fun h => (not_lt_of_ge (hx.2.trans ht)) h.1) _

/-- The same pulse has a nonzero accumulated memory and disappears on every
bounded observation window translated to late time. -/
theorem pulse_memory :
    (∫ t in Ioi (0:ℝ), exp (-t)) = 1 ∧
    Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T, exp (-t)) atTop (𝓝 1) ∧
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (-R) R, exp (-(T+u)) < ε := by
  refine ⟨integral_exp_neg_Ioi_zero,?_,?_⟩
  · simpa only [integral_exp_neg_Ioi_zero] using (finite_memory (integrableOn_exp_neg_Ioi 0)).1
  · intro R ε hε
    have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop (-R) tendsto_id))
    filter_upwards [h.eventually_lt_const hε] with T ht u hu
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith [hu.1] : -(T+u) ≤ -(T + -R))) ht

theorem complete_flux_memory {J : ℝ → ℝ} (hi : Integrable J) :
    Tendsto (fun T => ∫ u in Iic T, J u) atTop (𝓝 (∫ u, J u)) ∧
    Tendsto (fun T => (∫ u in Iic T, J u)/T) atTop (𝓝 0) := by
  have h := (aecover_Iic (μ := volume) (tendsto_id (α := ℝ))).integral_tendsto_of_countably_generated hi
  exact ⟨h,by simpa [div_eq_mul_inv] using h.mul tendsto_inv_atTop_zero⟩

#print axioms complete_flux_memory
#print axioms pulse_memory
#print axioms fixed_shell_bound
#print axioms finite_memory
#print axioms translated_memory
end DeSitter.M4
