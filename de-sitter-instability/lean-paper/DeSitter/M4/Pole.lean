import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Real Filter
open scoped Topology
namespace DeSitter.M4

private theorem from_rest {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

/-- The two integrating factors give uniqueness for the forced mode. -/
theorem forced_mode {s j : ℝ} (hs : 0 < s) (X V : ℝ → ℝ)
    (dx : ∀ t, HasDerivAt X (V t) t)
    (dv : ∀ t, HasDerivAt V (s^2*X t+j) t)
    (hx : X 0 = 0) (hv : V 0 = 0) (t : ℝ) :
    X t = j*(cosh (s*t)-1)/s^2 := by
  have first (k : ℝ) (hk : k^2 = s^2) (hn : k ≠ 0) :
      V t + k*X t+j/k = (j/k)*exp (k*t) := by
    have d (u : ℝ) : HasDerivAt (fun x => exp (-(k*x))*(V x+k*X x+j/k)) 0 u := by
      convert ((((hasDerivAt_id u).const_mul k).neg.exp).mul
        (((dv u).add ((dx u).const_mul k)).add_const (j/k))) using 1 <;> first | rfl | skip
      dsimp
      rw [← hk]
      field_simp; ring
    have h := from_rest d t
    simp [hx,hv,exp_neg] at h
    field_simp at h ⊢
    linarith
  have h₁ := first s rfl hs.ne'
  have h₂ := first (-s) (by ring) (neg_ne_zero.mpr hs.ne')
  rw [cosh_eq]
  rw [neg_mul] at h₂
  field_simp at h₁ h₂ ⊢
  nlinarith [h₁,h₂]

/-- The readout conversion and force are the matched central-worldline
couplings, in units H=1. -/
theorem central_seed {s I N : ℝ} (hs : 0 < s) (hI : 0 < I) (hN : 0 < N)
    (bQ b₀ M : ℝ) :
    Tendsto (fun t : ℝ => exp (-(s*t)) *
      (bQ / sqrt (N*I) * ((b₀*M/sqrt (N*I))*(cosh (s*t)-1)/s^2)))
      atTop (𝓝 (bQ*b₀/(2*I*s^2)*(M/N))) := by
  have hz : Tendsto (fun t : ℝ => exp (-(s*t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hs))
  have h := (((tendsto_const_nhds (x := (1:ℝ))).add (hz.pow 2)).div_const 2).sub hz
  have h' := h.const_mul (bQ*b₀*M/(N*I*s^2))
  convert h' using 1
  · funext t
    rw [cosh_eq, exp_neg]
    have hr := sq_sqrt (show 0 ≤ N*I by positivity)
    have hp : 0 < sqrt (N*I) := by positivity
    field_simp
    ring_nf
    grind [exp_neg,Real.exp_ne_zero]
  · norm_num
    ring

#print axioms forced_mode
#print axioms central_seed
end DeSitter.M4
