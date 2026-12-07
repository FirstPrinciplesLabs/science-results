import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace DeSitter.Top10
noncomputable section

def reference (m t : ℝ) (s : ℂ) := 6 * (s*(s+3)+m)/(s*(s+3)+t)

theorem reference_floor {m t : ℝ} {s : ℂ} (hm : 0 < m) (hmt : m < t)
    (ht : t < 9/2) (hs : 0 ≤ s.re) : 6*m/t ≤ ‖reference m t s‖ := by
  let z := s*(s+3)
  let x := s.re
  let w := s.im^2
  let a := x*(x+3)
  have hx : 0 ≤ x := hs
  have hw : 0 ≤ w := sq_nonneg _
  have ha : 0 ≤ a := mul_nonneg hx (by linarith)
  have ht' : 0 < t := lt_trans hm hmt
  have hn (q : ℝ) : ‖z+q‖^2 = (a-w+q)^2 + (2*x+3)^2*w := by
    simp [Complex.sq_norm,Complex.normSq_apply,z,a,x,w,Complex.mul_re,Complex.mul_im]
    ring
  have hden : z+t ≠ 0 := by
    intro hz
    have h := hn t
    rw [hz,norm_zero] at h
    have hw0 : w = 0 := by
      by_contra! hne
      have : 0 < (2*x+3)^2*w := mul_pos (sq_pos_of_pos (by linarith)) (lt_of_le_of_ne hw (Ne.symm hne))
      nlinarith [sq_nonneg (a-w+t)]
    rw [hw0] at h
    nlinarith [sq_pos_of_pos (show 0 < a+t by linarith)]
  have hfac : t^2*‖z+m‖^2-m^2*‖z+t‖^2 =
      (t-m)*((t+m)*w^2+((t+m)*(2*x^2+6*x)+9*t+(9-2*t)*m)*w+
      a*((t+m)*a+2*t*m)) := by rw [hn,hn]; dsimp [a]; ring
  have : 0 ≤ t^2*‖z+m‖^2-m^2*‖z+t‖^2 := by
    rw [hfac]; have : 0 ≤ 9-2*t := by linarith
    have : 0 ≤ t-m := by linarith
    positivity
  have hc : m*‖z+t‖ ≤ t*‖z+m‖ := by
    nlinarith only [this, mul_nonneg hm.le (norm_nonneg (z+t)),
      mul_nonneg ht'.le (norm_nonneg (z+m)), sq_nonneg (t*‖z+m‖-m*‖z+t‖)]
  change 6*m/t ≤ ‖6*(z+m)/(z+t)‖
  rw [norm_div,norm_mul, show ‖(6:ℂ)‖ = 6 by norm_num,div_le_div_iff₀ ht' (norm_pos_iff.mpr hden)]
  linarith

/-- Uniform enclosure on the dimensionless band. All physical numerical inputs are hypotheses. -/
theorem lower_band_exclusion (D : ℂ → ℂ) (m t mLo tHi err : ℝ)
    (hm : 0 < mLo) (hmI : mLo ≤ m) (hmt : m < t) (htI : t ≤ tHi)
    (ht : tHi < 9/2) (hmargin : err < 6*mLo/tHi)
    (hres : ∀ s : ℂ, 0 ≤ s.re → ‖s‖ ≤ 3 → ‖D s-reference m t s‖ ≤ err) :
    ∀ s : ℂ, 0 ≤ s.re → ‖s‖ ≤ 3 → 6*mLo/tHi-err ≤ ‖D s‖ ∧ D s ≠ 0 := by
  intro s hs hb
  have ht0 := lt_trans (hm.trans_le hmI) hmt
  have h1 := reference_floor (hm.trans_le hmI) hmt (lt_of_le_of_lt htI ht) hs
  have h2 : 6*mLo/tHi ≤ 6*m/t := by
    apply div_le_div₀ (by linarith) (by linarith) ht0 htI
  have h3 := norm_sub_le (D s) (D s-reference m t s)
  rw [sub_sub_cancel] at h3
  have hl := hres s hs hb
  exact ⟨by linarith, norm_pos_iff.mp (by linarith)⟩

theorem lower_band_decimal_margin (D : ℂ → ℂ) (m t : ℝ)
    (hm : m ∈ Set.Icc 0.00122545553442 0.00122545553444)
    (ht : t ∈ Set.Icc 0.00153369201080 0.00153369201081)
    (herr : ∀ s : ℂ, 0 ≤ s.re → ‖s‖ ≤ 3 → ‖D s-reference m t s‖ ≤ 0.01005212) :
    ∀ s : ℂ, 0 ≤ s.re → ‖s‖ ≤ 3 → 4.784087 ≤ ‖D s‖ ∧ D s ≠ 0 := by
  intro s hs hb
  have h := lower_band_exclusion D m t 0.00122545553442 0.00153369201081 0.01005212
    (by norm_num) hm.1 (by linarith [hm.2,ht.1]) ht.2 (by norm_num) (by norm_num) herr s hs hb
  exact ⟨le_trans (by norm_num) h.1,h.2⟩

#print axioms lower_band_decimal_margin
#print axioms reference_floor
#print axioms lower_band_exclusion
end
end DeSitter.Top10
