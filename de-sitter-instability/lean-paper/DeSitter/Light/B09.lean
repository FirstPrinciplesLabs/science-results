import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

noncomputable section
namespace Light.B09
open Set Filter
open scoped Topology

def lapse (ℓ r : ℝ) := 1 - r^2 / ℓ^2
abbrev patch (ℓ : ℝ) := Ioo (-ℓ) ℓ

private theorem lapse_pos {ℓ r : ℝ} (hℓ : 0 < ℓ) (h : r ∈ patch ℓ) : 0 < lapse ℓ r := by
  have hp := mul_pos (sub_pos.mpr h.2) (show 0 < ℓ + r by linarith [h.1])
  unfold lapse
  rw [sub_pos, div_lt_one (sq_pos_of_pos hℓ)]
  nlinarith

/-- Mixed-tensor divergence in the stationary static chart. The mixed stress
entries in row order are (-ε, j/f²; -j, p). The contracted upper connection
vanishes since the metric determinant is -1. The lower-index connections are
Γʳ_tt = ff'/2, Γᵗ_rt = Γᵗ_tr = f'/(2f), Γʳ_rr = -f'/(2f). -/
def conserved (ℓ : ℝ) (ε p j : ℝ → ℝ) := ∀ r ∈ patch ℓ,
  let f := lapse ℓ r
  let d := deriv (lapse ℓ) r
  (-deriv j r) - ((f*d/2)*(j r/f^2) + (d/(2*f))*(-j r)) = 0 ∧
    deriv p r - ((d/(2*f))*(-ε r) + (-d/(2*f))*p r) = 0

theorem ward {ℓ : ℝ} (hℓ : 0 < ℓ) {ε p j : ℝ → ℝ} (hc : conserved ℓ ε p j)
    {r : ℝ} (hr : r ∈ patch ℓ) (hp : DifferentiableAt ℝ p r) :
    deriv j r = 0 ∧ deriv (fun x => lapse ℓ x * p x) r = deriv (lapse ℓ) r * (p r - ε r)/2 := by
  obtain ⟨h₁,h₂⟩ := hc r hr
  have hf := (lapse_pos hℓ hr).ne'
  field_simp [hf] at h₁ h₂
  have hd : DifferentiableAt ℝ (lapse ℓ) r := by unfold lapse; fun_prop
  rw [deriv_fun_mul hd hp]
  constructor
  · apply (mul_eq_zero.mp (show deriv j r * lapse ℓ r = 0 by linear_combination -h₁/2)).resolve_right hf
  · linear_combination h₂/2

/-- Take |V_R|=q on U_R=1, or |U_L|=q on V_L=1. -/
def radius (ℓ q : ℝ) := ℓ * (1-q)/(1+q)
private theorem radius_mem {ℓ q : ℝ} (hℓ : 0 < ℓ) (hq : 0 < q) : radius ℓ q ∈ patch ℓ := by
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 1+q)).2
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0 < 1+q)).2
    nlinarith [mul_pos hℓ hq]

/-- Bounded covariant Kruskal component in the indicated future chart. -/
def regular (ℓ : ℝ) (component : ℝ → ℝ) (path : ℝ → ℝ) :=
  ∃ C : ℝ, ∀ᶠ q in 𝓝[>] (0 : ℝ), |ℓ^2 * component (path q) / q^2| ≤ C

private theorem const_zero {ℓ c : ℝ} (hℓ : 0 < ℓ) {g path : ℝ → ℝ}
    (hc : ∀ q, 0 < q → g (path q) = c) (hr : regular ℓ g path) : c = 0 := by
  obtain ⟨C,hC⟩ := hr
  have ht : Tendsto (fun q : ℝ => C*q^2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun q : ℝ => C*q^2) := by fun_prop
    simpa using ((hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have h : |ℓ^2*c| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [hC, self_mem_nhdsWithin] with q hq hpos
    have hp : 0 < q := hpos
    rw [hc q hp, abs_div, abs_of_pos (sq_pos_of_pos hp)] at hq
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp hq
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp h)).resolve_left (pow_ne_zero _ hℓ.ne')

/-- Traceless stress has Tvv=(fp-j)/2 and Tuu=(fp+j)/2. Boundedness in the
future-right chart tests Tvv and boundedness in the future-left chart tests Tuu. -/
theorem two_future_vanishing {ℓ : ℝ} (hℓ : 0 < ℓ) {ε p j : ℝ → ℝ}
    (hp : ∀ r ∈ patch ℓ, DifferentiableAt ℝ p r)
    (hj : ∀ r ∈ patch ℓ, DifferentiableAt ℝ j r)
    (hc : conserved ℓ ε p j) (htrace : ∀ r ∈ patch ℓ, p r - ε r = 0)
    (hR : regular ℓ (fun r => (lapse ℓ r*p r-j r)/2) (radius ℓ))
    (hL : regular ℓ (fun r => (lapse ℓ r*p r+j r)/2) (fun q => -radius ℓ q)) :
    ∀ r ∈ patch ℓ, ε r = 0 ∧ p r = 0 ∧ j r = 0 := by
  let H := fun r => lapse ℓ r*p r
  have hd r (hr : r ∈ patch ℓ) : DifferentiableAt ℝ H r :=
    (show DifferentiableAt ℝ (lapse ℓ) r by unfold lapse; fun_prop).mul (hp r hr)
  have h₀ : (0 : ℝ) ∈ patch ℓ := ⟨by linarith, hℓ⟩
  have dc r (hr : r ∈ patch ℓ) := ward hℓ hc hr (hp r hr)
  have hH r (hr : r ∈ patch ℓ) : H r = H 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun x hx => (hd x hx).differentiableWithinAt)
      (fun x hx => by simpa [H,htrace x hx] using (dc x hx).2) hr h₀
  have hJ r (hr : r ∈ patch ℓ) : j r = j 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun x hx => (hj x hx).differentiableWithinAt) (fun x hx => (dc x hx).1) hr h₀
  have hminus : (H 0-j 0)/2 = 0 := by
    apply const_zero hℓ _ hR
    intro q hq
    change (H _ - j _)/2 = _
    rw [hH _ (radius_mem hℓ hq), hJ _ (radius_mem hℓ hq)]
  have hplus : (H 0+j 0)/2 = 0 := by
    apply const_zero hℓ _ hL
    intro q hq
    obtain ⟨ha,hb⟩ := radius_mem hℓ hq
    have hm : -radius ℓ q ∈ patch ℓ := ⟨by linarith, by linarith⟩
    change (H _ + j _)/2 = _
    rw [hH _ hm,hJ _ hm]
  intro r hr
  have hh : lapse ℓ r * p r = 0 := (hH r hr).trans (by linarith)
  have hpr := (mul_eq_zero.mp hh).resolve_left (lapse_pos hℓ hr).ne'
  exact ⟨by linarith [htrace r hr], hpr, (hJ r hr).trans (by linarith)⟩

#print axioms ward
#print axioms two_future_vanishing
end Light.B09
