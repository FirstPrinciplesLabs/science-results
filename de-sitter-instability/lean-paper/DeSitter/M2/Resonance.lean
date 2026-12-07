import DeSitter.M2.HalfFourier

open MeasureTheory Filter Set Real
open scoped Topology
namespace DeSitter.M2
noncomputable section

/-- Two endpoint integrations yield the bare survival coefficient. -/
theorem bare_survival {ρ p q : ℝ → ℂ} (h : HalfACData ρ p) (h' : HalfACData p q)
    (zero : ρ 0=0) :
    Tendsto (fun t : ℝ => t^4*‖halfTransform ρ t‖^2) (cocompact ℝ) (𝓝 (‖p 0‖^2)) := by
  have eq t : (Complex.I*t)*(Complex.I*t*halfTransform ρ t) = Complex.I*t*halfTransform p t := by
    rw [half_parts h,zero,zero_add]
  have lim := (half_trace h').norm.pow 2
  simp_rw [← eq] at lim
  convert lim using 1
  funext t; simp [mul_pow]; ring

def fiberAmplitude (ρ : ℝ → ℂ) (w t : ℝ) := ∫ x in (0:ℝ)..w, phase t x*ρ x

/-- The upper endpoint oscillates, so its norm must be taken before passing
to the limit. This is the fiber coefficient for the sharp selected projector. -/
theorem fiber_tail {ρ p : ℝ → ℂ} (h : HalfACData ρ p) (zero : ρ 0=0)
    {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun t : ℝ => t^2*‖fiberAmplitude ρ w t‖^2) (cocompact ℝ) (𝓝 (‖ρ w‖^2)) := by
  let err t := ∫ x in (0:ℝ)..w, phase t x*p x
  have he : Tendsto err (cocompact ℝ) (𝓝 0) := by
    simpa [err,intervalIntegral.integral_of_le hw] using transform_decay (Ioc 0 w) measurableSet_Ioc p
  have id t : Complex.I*t*fiberAmplitude ρ w t = err t-phase t w*ρ w := by
    have e := finite_parts hw (h.ac w hw) h.deriv h.int_f h.int_p t
    simp only [zero,sub_zero] at e
    change _ = (∫ x in (0:ℝ)..w, phase t x*p x)-_
    unfold fiberAmplitude
    linear_combination -e
  have hn : Tendsto (fun t : ℝ => ‖Complex.I*t*fiberAmplitude ρ w t‖) (cocompact ℝ) (𝓝 ‖ρ w‖) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_zero_iff_norm_tendsto_zero.mp he)
    intro t
    have b := abs_norm_sub_norm_le (err t-phase t w*ρ w) (-(phase t w*ρ w))
    simpa [id,Real.dist_eq, norm_mul,sub_neg_eq_add] using b
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using hn.pow 2

/-- The coefficient of the printed positive half-line density at its simple zero. -/
def resonance (Z Λ E₀ γ x : ℝ) := x*exp (-x/Λ)/(Z*((x-E₀)^2+γ^2))

theorem resonance_endpoint {Z Λ E₀ γ : ℝ} (hZ : 0 < Z) (hγ : 0 < γ) :
    resonance Z Λ E₀ γ 0=0 ∧
    HasDerivAt (resonance Z Λ E₀ γ) (1/(Z*(E₀^2+γ^2))) 0 ∧
    0 < 1/(Z*(E₀^2+γ^2)) := by
  refine ⟨by simp [resonance],?_,by positivity⟩
  have n := (hasDerivAt_id (0:ℝ)).mul (((hasDerivAt_id (0:ℝ)).neg.div_const Λ).exp)
  have d := ((((hasDerivAt_id (0:ℝ)).sub_const E₀).pow 2).add_const (γ^2)).const_mul Z
  convert n.div d (by dsimp; positivity) using 1
  · rfl
  · simp; field_simp

/-- The integrated selected law. Domination is displayed as an extra analytic
premise so this lemma can also be used before certifying a particular density. -/
theorem integrated_fiber_tail {ρ p : ℝ → ℂ} (h : HalfACData ρ p) (zero : ρ 0=0)
    (weight : ℝ → ℝ) (N : ℝ)
    (meas : ∀ t, AEStronglyMeasurable (fun w => weight w*‖fiberAmplitude ρ w t‖^2)
      (volume.restrict (Ioi 0)))
    (B : ℝ → ℝ) (hB : IntegrableOn B (Ioi 0))
    (dom : ∀ t : ℝ, ∀ᵐ w ∂volume.restrict (Ioi 0),
      ‖weight w*(t^2*‖fiberAmplitude ρ w t‖^2)‖ ≤ B w) :
    Tendsto (fun t : ℝ => t^2*((∫ w in Ioi 0, weight w*‖fiberAmplitude ρ w t‖^2)/N))
      atTop (𝓝 ((∫ w in Ioi 0, weight w*‖ρ w‖^2)/N)) := by
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := atTop (α := ℝ)) (F := fun t w => t^2*(weight w*‖fiberAmplitude ρ w t‖^2)) B
    (.of_forall fun t => (meas t).const_mul _)
    (.of_forall fun t => by simpa only [mul_left_comm (t^2)] using dom t) hB
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      simpa only [mul_left_comm (weight w)] using
        ((fiber_tail h zero (le_of_lt hw)).mono_left atTop_le_cocompact).const_mul (weight w))
  apply (lim.div_const N).congr
  intro t; rw [integral_const_mul]; ring

#print axioms bare_survival
#print axioms fiber_tail
#print axioms resonance_endpoint
#print axioms integrated_fiber_tail
end
end DeSitter.M2
