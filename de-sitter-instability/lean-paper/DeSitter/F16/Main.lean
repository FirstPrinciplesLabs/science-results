import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Uniform boundary certificates for the §6 winding count

A loop is the determinant restricted to a parameterized oriented contour. Its integer winding
is the increment of a continuous logarithm divided by `2πi`. All enclosures and the
argument-principle identification for the actual determinant are explicit inputs.
-/

namespace DeSitter.F16

open scoped unitInterval
noncomputable section

/-- The orientation follows increasing parameter, from 0 to 1. -/
structure BoundaryLoop where
  trace : C(I, ℂ)
  closed : trace 1 = trace 0

def BoundaryLoop.Nonvanishing (d : BoundaryLoop) : Prop := ∀ u, d.trace u ≠ 0

def HasWinding (d : BoundaryLoop) (k : ℤ) : Prop :=
  ∃ L : C(I, ℂ), (∀ u, Complex.exp (L u) = d.trace u) ∧
    L 1 - L 0 = (k : ℂ) * (2 * Real.pi * Complex.I)

private theorem log_increment_const {f : I → ℂ} (hc : Continuous f)
    (he : ∀ u, Complex.exp (f u) = 1) (u v : I) : f u = f v :=
  Complex.isCoveringMap_exp.const_of_comp hc (fun a b ↦ Subtype.ext ((he a).trans (he b).symm)) u v

theorem exists_winding (d : BoundaryLoop) (hn : d.Nonvanishing) : ∃ k, HasWinding d k := by
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun u ↦ ⟨d.trace u, hn u⟩, d.trace.continuous.subtype_mk _⟩
  let e := Complex.log (d.trace 0)
  have h0 : γ 0 = ⟨Complex.exp e, Complex.exp_ne_zero _⟩ :=
    Subtype.ext (Complex.exp_log (hn 0)).symm
  let L := Complex.isCoveringMap_exp.liftPath γ e h0
  have hL (u : I) : Complex.exp (L u) = d.trace u :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ e h0) u)
  have he : Complex.exp (L 1 - L 0) = 1 := by
    rw [Complex.exp_sub, hL, hL, d.closed, div_self (hn 0)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  exact ⟨k, L, hL, hk⟩

theorem winding_unique {d : BoundaryLoop} {k j : ℤ}
    (hk : HasWinding d k) (hj : HasWinding d j) : k = j := by
  obtain ⟨L, hL, hincL⟩ := hk
  obtain ⟨M, hM, hincM⟩ := hj
  have hc := log_increment_const (f := fun u ↦ L u - M u) (L.continuous.sub M.continuous)
    (fun u ↦ by rw [Complex.exp_sub, hL, ← hM, div_self (Complex.exp_ne_zero _)]) 1 0
  have h : (k : ℂ) * (2 * Real.pi * Complex.I) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hincL, ← hincM]
    change L 1 - M 1 = L 0 - M 0 at hc
    linear_combination hc
  exact_mod_cast (mul_right_cancel₀ (by simp [Real.pi_ne_zero] : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0) h)

def winding (d : BoundaryLoop) (hn : d.Nonvanishing) : ℤ := (exists_winding d hn).choose

theorem hasWinding_winding (d : BoundaryLoop) (hn : d.Nonvanishing) : HasWinding d (winding d hn) :=
  (exists_winding d hn).choose_spec

/-- Homotopy of closed boundary traces in the punctured plane. The basepoint may move. -/
structure LoopHomotopy (source target : BoundaryLoop) where
  surface : C(I × I, ℂ)
  start : ∀ u, surface (0, u) = source.trace u
  finish : ∀ u, surface (1, u) = target.trace u
  closed : ∀ t, surface (t, 1) = surface (t, 0)
  nonzero : ∀ p, surface p ≠ 0

theorem LoopHomotopy.transport {source target : BoundaryLoop} (H : LoopHomotopy source target)
    {k : ℤ} (hk : HasWinding source k) : HasWinding target k := by
  obtain ⟨L, hL, hinc⟩ := hk
  let B : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨H.surface p, H.nonzero p⟩, H.surface.continuous.subtype_mk _⟩
  have h0 (u : I) : B (0, u) = ⟨Complex.exp (L u), Complex.exp_ne_zero _⟩ :=
    Subtype.ext ((H.start u).trans (hL u).symm)
  let A := Complex.isCoveringMap_exp.liftHomotopy B L h0
  have hA (p : I × I) : Complex.exp (A p) = H.surface p :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts B L h0) p)
  have hA0 (u : I) : A (0, u) = L u := Complex.isCoveringMap_exp.liftHomotopy_zero B L h0 u
  have hc : Continuous fun t : I ↦ A (t, 1) - A (t, 0) := by fun_prop
  have he (t : I) : Complex.exp (A (t, 1) - A (t, 0)) = 1 := by
    rw [Complex.exp_sub, hA, hA, H.closed t, div_self (H.nonzero _)]
  refine ⟨⟨fun u ↦ A (1, u), by fun_prop⟩, fun u ↦ (hA _).trans (H.finish u), ?_⟩
  exact (log_increment_const hc he 1 0).trans (by rwa [hA0, hA0])

theorem LoopHomotopy.winding_eq {source target : BoundaryLoop} (H : LoopHomotopy source target)
    (h₁ : source.Nonvanishing) (h₂ : target.Nonvanishing) : winding source h₁ = winding target h₂ :=
  winding_unique (H.transport (hasWinding_winding source h₁)) (hasWinding_winding target h₂)

/-- Straight interpolation between boundary traces at the same contour point. -/
def straight (base other : BoundaryLoop) : C(I × I, ℂ) :=
  ⟨fun p ↦ base.trace p.2 + ((p.1 : ℝ) : ℂ) * (other.trace p.2 - base.trace p.2), by fun_prop⟩

def straightHomotopy (base other : BoundaryLoop) (hn : ∀ p, straight base other p ≠ 0) :
    LoopHomotopy base other where
  surface := straight base other
  start u := by simp [straight]
  finish u := by simp [straight]
  closed t := by simp only [straight, ContinuousMap.coe_mk, base.closed, other.closed]
  nonzero := hn

/-- Quantitative clearance for the entire straight homotopy, including both boundary traces. -/
theorem straight_clearance {base other : BoundaryLoop} {floor err : ℝ}
    (hfloor : ∀ u, floor ≤ ‖base.trace u‖)
    (herr : ∀ u, ‖other.trace u - base.trace u‖ ≤ err) (p : I × I) :
    floor - err ≤ ‖straight base other p‖ := by
  let δ := ((p.1 : ℝ) : ℂ) * (other.trace p.2 - base.trace p.2)
  have hδ : ‖δ‖ ≤ err := by
    rw [show ‖δ‖ = |(p.1 : ℝ)| * ‖other.trace p.2 - base.trace p.2‖ by simp [δ],
      abs_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (herr _)
  have h := norm_sub_le (base.trace p.2 + δ) δ
  rw [add_sub_cancel_right] at h
  change floor - err ≤ ‖base.trace p.2 + δ‖
  linarith [hfloor p.2]

def homotopyOfMargin {base other : BoundaryLoop} {floor err : ℝ}
    (hfloor : ∀ u, floor ≤ ‖base.trace u‖)
    (herr : ∀ u, ‖other.trace u - base.trace u‖ ≤ err) (hmargin : err < floor) :
    LoopHomotopy base other :=
  straightHomotopy base other fun p ↦ norm_pos_iff.mp
    (lt_of_lt_of_le (sub_pos.mpr hmargin) (straight_clearance hfloor herr p))

/-- The lower bound may be on either trace. Name the trace carrying the floor `base`.
All errors and moduli must be in the same determinant normalization. -/
theorem winding_certificate {base other : BoundaryLoop} {floor err : ℝ}
    (hfloor : ∀ u, floor ≤ ‖base.trace u‖)
    (herr : ∀ u, ‖other.trace u - base.trace u‖ ≤ err) (hmargin : err < floor) :
    ∃ (hb : base.Nonvanishing) (ho : other.Nonvanishing), winding base hb = winding other ho := by
  let H := homotopyOfMargin hfloor herr hmargin
  have hb : base.Nonvanishing := fun u ↦ H.start u ▸ H.nonzero (0, u)
  have ho : other.Nonvanishing := fun u ↦ H.finish u ▸ H.nonzero (1, u)
  exact ⟨hb, ho, H.winding_eq hb ho⟩

/-- `truncated` uses the spectral truncation, `quadrature` adds numerical integration
(and its arithmetic), and `proxy` is the closed contour interpolant. The intermediate traces
need only have pointwise enclosures. The raw and proxy loops are continuous by construction. -/
structure BoundaryBudget (raw proxy : BoundaryLoop) where
  truncated : I → ℂ
  quadrature : I → ℂ
  spectralError : ℝ
  quadratureError : ℝ
  interpolationError : ℝ
  spectral_bound : ∀ u, ‖raw.trace u - truncated u‖ ≤ spectralError
  quadrature_bound : ∀ u, ‖truncated u - quadrature u‖ ≤ quadratureError
  interpolation_bound : ∀ u, ‖quadrature u - proxy.trace u‖ ≤ interpolationError

def BoundaryBudget.total {raw proxy : BoundaryLoop} (B : BoundaryBudget raw proxy) : ℝ :=
  B.spectralError + B.quadratureError + B.interpolationError

theorem BoundaryBudget.error_bound {raw proxy : BoundaryLoop} (B : BoundaryBudget raw proxy) (u : I) :
    ‖raw.trace u - proxy.trace u‖ ≤ B.total := by
  have h₁ := dist_triangle (raw.trace u) (B.truncated u) (B.quadrature u)
  have h₂ := dist_triangle (raw.trace u) (B.quadrature u) (proxy.trace u)
  simp only [dist_eq_norm] at h₁ h₂
  unfold total
  linarith [B.spectral_bound u, B.quadrature_bound u, B.interpolation_bound u]

theorem BoundaryBudget.winding_certificate {raw proxy : BoundaryLoop} (B : BoundaryBudget raw proxy)
    {floor : ℝ} (hfloor : ∀ u, floor ≤ ‖proxy.trace u‖) (hmargin : B.total < floor) :
    ∃ (hp : proxy.Nonvanishing) (hr : raw.Nonvanishing), winding proxy hp = winding raw hr :=
  DeSitter.F16.winding_certificate hfloor B.error_bound hmargin

/-- Positive continuous boundary normalization preserves winding. A positive divisor is
covered by taking its positive reciprocal for `ρ`. No analytic continuation of `ρ` is used. -/
theorem positive_normalization {raw normalized : BoundaryLoop} (ρ : C(I, ℝ))
    (hρ : ∀ u, 0 < ρ u) (hscale : ∀ u, normalized.trace u = (ρ u : ℂ) * raw.trace u)
    (hr : raw.Nonvanishing) :
    ∃ hn : normalized.Nonvanishing, winding raw hr = winding normalized hn := by
  have hs (p : I × I) : straight raw normalized p ≠ 0 := by
    have ha : 0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ρ p.2 := by
      rcases lt_or_eq_of_le p.1.property.2 with h | h
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg p.1.property.1 (hρ _).le)
      · simpa [h] using hρ p.2
    have hfac : straight raw normalized p =
        (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ρ p.2 : ℝ) : ℂ) * raw.trace p.2 := by
      simp only [straight, ContinuousMap.coe_mk, hscale, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
      ring
    rw [hfac]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (hr _)
  let H := straightHomotopy raw normalized hs
  have hn : normalized.Nonvanishing := fun u ↦ H.finish u ▸ H.nonzero (1, u)
  exact ⟨hn, H.winding_eq hr hn⟩

/-- Application to a positively oriented contour. `zeroCount` and `poleCount` include
multiplicity. The argument-principle identity for the raw determinant and the proxy's certified
winding are separate, explicit inputs; the proxy need not be meromorphic in the interior. -/
theorem root_count_certificate {raw proxy : BoundaryLoop} (B : BoundaryBudget raw proxy)
    {floor : ℝ} (hfloor : ∀ u, floor ≤ ‖proxy.trace u‖) (hmargin : B.total < floor)
    (k : ℤ) (zeroCount poleCount : ℕ) (hproxy : HasWinding proxy k)
    (harg : HasWinding raw ((zeroCount : ℤ) - (poleCount : ℤ))) :
    (zeroCount : ℤ) = k + (poleCount : ℤ) := by
  obtain ⟨hp, hr, heq⟩ := B.winding_certificate hfloor hmargin
  have h₁ := winding_unique hproxy (hasWinding_winding proxy hp)
  have h₂ := winding_unique harg (hasWinding_winding raw hr)
  omega

/-- For the §6 dispersion variable `q = s(s+3)`, no positive spectral mass
gives a vanishing resolvent denominator anywhere in the closed right half-plane.
This applies to the complementary pole and to each point of the continuum. -/
theorem spectral_denominator_ne_zero {s : ℂ} {a : ℝ} (hs : 0 ≤ s.re) (ha : 0 < a) :
    s * (s + 3) + (a : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [Complex.mul_im, Complex.mul_re] at hi hr
  have hprod : s.im * (2 * s.re + 3) = 0 := by linarith
  have hpos : 0 < 2 * s.re + 3 := by linarith
  have him := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  rw [him] at hr
  nlinarith [sq_nonneg s.re]

/-- Lower bound for every spectral denominator, uniformly on the §6 half-disk.
With `w = im(s)²`, the imaginary part squared is at least `w²` since `w ≤ 9`. -/
theorem band_resolvent_floor {s : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hs : 0 ≤ s.re) (hb : ‖s‖ ≤ 3) :
    a / Real.sqrt 2 ≤ ‖s * (s + 3) + (a : ℂ)‖ := by
  let b := a + s.re * (s.re + 3)
  let w := s.im ^ 2
  have hab : a ≤ b := by
    dsimp [b]
    linarith [mul_nonneg hs (by linarith : 0 ≤ s.re + 3)]
  have hw : 0 ≤ w := sq_nonneg _
  have hw9 : w ≤ 9 := by
    have h := (sq_le_sq₀ (norm_nonneg s) (by norm_num : (0 : ℝ) ≤ 3)).2 hb
    nlinarith only [h, Complex.sq_norm_sub_sq_re s, sq_nonneg s.re]
  have hwle : w ≤ (2 * s.re + 3) ^ 2 := by
    nlinarith only [hw9, hs, sq_nonneg s.re]
  have hn : ‖s * (s + 3) + (a : ℂ)‖ ^ 2 =
      (b - w) ^ 2 + (2 * s.re + 3) ^ 2 * w := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, b, w]
    ring
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).2
  apply (sq_le_sq₀ ha (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hn]
  nlinarith only [(sq_le_sq₀ ha (ha.trans hab)).2 hab,
    sq_nonneg (b - 2 * w), mul_le_mul_of_nonneg_right hwle hw]

#print axioms exists_winding
#print axioms winding_unique
#print axioms hasWinding_winding
#print axioms LoopHomotopy.transport
#print axioms LoopHomotopy.winding_eq
#print axioms straight_clearance
#print axioms winding_certificate
#print axioms BoundaryBudget.error_bound
#print axioms BoundaryBudget.winding_certificate
#print axioms positive_normalization
#print axioms root_count_certificate
#print axioms spectral_denominator_ne_zero
#print axioms band_resolvent_floor

end
end DeSitter.F16
