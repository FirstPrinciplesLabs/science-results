import DeSitter.M1.Evans
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace DeSitter.M1
open Filter
open scoped Topology
noncomputable section

def neutralPoint (l : ℝ) := 2*(l-1)/(2*l+1)
def interiorTerm (l w x : ℝ) := ((l^2+3*l+6)*x+2*l^2+3*l-15-3/w)/(2*l+3)
def exteriorTerm (l x : ℝ) := -(l+1+(l^2-l+4)/(2*l-1)*x)
def neutralSlope (l w : ℝ) :=
  18*(l-1)*(10*l^2*w+20*l*w+2*l-1)/(5*w*(2*l-1)*(2*l+1)^2*(2*l+3))

private theorem root_gap {l : ℝ} (hl : 2 ≤ l) :
    1-neutralPoint l = 3/(2*l+1) := by
  unfold neutralPoint
  field_simp <;> ring

theorem static_mismatch_root {l : ℝ} (hl : 2 ≤ l) :
    (2*l+1 - 3/(1-neutralPoint l) = 0) ∧
    HasDerivAt (fun x : ℝ => 2*l+1 - 3/(1-x)) (-((2*l+1)^2)/3) (neutralPoint l) := by
  have h : 0 < 2*l+1 := by linarith
  have hgap := root_gap hl
  have hn : 1-neutralPoint l ≠ 0 := by rw [hgap]; positivity
  constructor
  · rw [hgap]; field_simp; ring
  · convert (hasDerivAt_const _ (2*l+1)).sub ((hasDerivAt_const _ (3:ℝ)).div
      ((hasDerivAt_const _ (1:ℝ)).sub (hasDerivAt_id _)) hn) using 1 <;> first | rfl | (simp [hgap, h.ne']; field_simp; ring)

/-- n = floor((l-2)/2) is the terminating upper-parameter index.
Even after multiplication by (1-u²), every surviving Laurent power is negative. -/
theorem exterior_termination (l : ℕ) (hl : 2 ≤ l) :
    ∃ n : ℕ, ((1-(l:ℝ)/2 = -(n:ℝ)) ∨ ((3-(l:ℝ))/2 = -(n:ℝ))) ∧
    (∀ j > n, ordinaryHypergeometricSeries ℝ (1-(l:ℝ)/2) ((3-(l:ℝ))/2)
      (1/2-(l:ℝ)) j = 0) ∧
    ∀ j ≤ n, (2*(j:ℤ) - l - 1 + 2) < 0 := by
  let n := (l-2)/2
  have hor : l = 2*n+2 ∨ l = 2*n+3 := by dsimp [n]; omega
  have hp : 1-(l:ℝ)/2 = -(n:ℝ) ∨ (3-(l:ℝ))/2 = -(n:ℝ) := by
    rcases hor with he|he
    · left; have h : (l:ℝ) = 2*(n:ℝ)+2 := by exact_mod_cast he
      linarith
    · right; have h : (l:ℝ) = 2*(n:ℝ)+3 := by exact_mod_cast he
      linarith
  refine ⟨n,hp,fun j hj => ordinaryHypergeometricSeries_eq_zero_of_neg_nat _ _ _ ?_ hj, ?_⟩
  · rcases hp with h|h
    · left; linarith
    · right; left; linarith
  · intro j hj; omega

private theorem slope_algebra {l w : ℝ} (hl : 2 ≤ l) (hw : 0 < w) :
    (1-neutralPoint l)/(2*l+1) *
      (interiorTerm l w (neutralPoint l)+3/(5*w)-exteriorTerm l (neutralPoint l)) = neutralSlope l w := by
  unfold interiorTerm exteriorTerm neutralPoint neutralSlope
  field_simp [show 2*l-1 ≠ 0 by linarith, show 2*l+3 ≠ 0 by linarith,
    show 2*l+1 ≠ 0 by linarith, hw.ne'] <;> ring

/-- First-order matching along a local neutral branch. The three supplied
expansions are stated as limits of difference quotients. -/
theorem neutral_curve_slope {l w : ℝ} (hl : 2 ≤ l) (hw : 0 < w)
    (x inside jump outside : ℝ → ℝ)
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (neutralPoint l)))
    (hi : Tendsto (fun c => (inside c-l)/c) (𝓝[>] 0) (𝓝 (interiorTerm l w (neutralPoint l))))
    (hj : Tendsto (fun c => (jump c+3/(1-x c))/c) (𝓝[>] 0) (𝓝 (3/(5*w))))
    (he : Tendsto (fun c => (outside c+(l+1))/c) (𝓝[>] 0) (𝓝 (exteriorTerm l (neutralPoint l))))
    (matching : ∀ᶠ c in 𝓝[>] 0, inside c + jump c - outside c = 0) :
    Tendsto (fun c => (x c-neutralPoint l)/c) (𝓝[>] 0) (𝓝 (neutralSlope l w)) := by
  have hp : 0 < 2*l+1 := by linarith
  have hg : neutralPoint l < 1 := by linarith [root_gap hl, div_pos (by norm_num : (0:ℝ)<3) hp]
  have ht := (((tendsto_const_nhds (x := (1:ℝ))).sub hx).div_const (2*l+1)).mul ((hi.add hj).sub he)
  rw [slope_algebra hl hw] at ht
  apply ht.congr'
  filter_upwards [matching, hx.eventually_lt_const hg, self_mem_nhdsWithin] with c hmatch hlt hcpos
  change (1-x c)/(2*l+1)*(((inside c-l)/c+(jump c+3/(1-x c))/c)-(outside c+(l+1))/c) = _
  have ho : outside c = inside c+jump c := by linarith
  rw [ho]
  unfold neutralPoint
  field_simp [hp.ne', (ne_of_gt hcpos : c ≠ 0), show 1-x c ≠ 0 by linarith]
  <;> ring

/-- A jointly regular mismatch also constructs the unique local branch.
Its two partials are the sum of the three supplied first-order coefficients
and the independently differentiated static mismatch. -/
theorem regular_neutral_branch {l w : ℝ} (hl : 2 ≤ l) (hw : 0 < w)
    (D : ℝ × ℝ → ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ) (zero : D (0,neutralPoint l) = 0)
    (joint : HasStrictFDerivAt D L (0,neutralPoint l))
    (hc : L (1,0) = interiorTerm l w (neutralPoint l)+3/(5*w)-exteriorTerm l (neutralPoint l))
    (hx : L (0,1) = -((2*l+1)^2)/3) :
    ∃ x : ℝ → ℝ, x 0 = neutralPoint l ∧
      (∀ᶠ p in 𝓝 (0,neutralPoint l), D p = 0 ↔ x p.1 = p.2) ∧
      HasDerivAt x (neutralSlope l w) 0 := by
  have h : 0 < 2*l+1 := by linarith
  have hn : L (0,1) ≠ 0 := by rw [hx]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.ne')) (by norm_num)
  obtain ⟨x,h0,graph,hd⟩ := implicit_zero D 0 (neutralPoint l) L joint zero hn
  refine ⟨x,h0,graph,?_⟩
  convert hd using 1
  rw [hc,hx,← slope_algebra hl hw,root_gap hl]
  field_simp [h.ne'] <;> ring

/-- A simple static zero and its fixed-x expansion can give the wrong slope.
For positive c the only zero has slope two although the two axis derivatives
of D at the origin predict one. -/
theorem pointwise_matching_counterexample :
    let D := fun c x : ℝ => x-c-(5/2)*c^2*x/(c^2+x^2)
    (∀ x, D 0 x = x) ∧
    (∀ x, HasDerivAt (fun c => D c x) (-1) 0) ∧
    ∀ c > 0, ∀ x, D c x = 0 ↔ x = 2*c := by
  dsimp only
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x; simpa using! (hasDerivAt_id (0:ℝ)).neg
    · have h := (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (5/2:ℝ)).mul_const x
      have g := ((hasDerivAt_id (0:ℝ)).pow 2).add_const (x^2)
      have hd := ((hasDerivAt_const (0:ℝ) x).sub (hasDerivAt_id 0)).sub
        (h.div g (by simpa using pow_ne_zero 2 hx))
      simpa using! hd
  · intro c hc x
    have den : 0 < c^2+x^2 := by positivity
    have pos : 0 < x^2+x*c+c^2/2 := by nlinarith [sq_nonneg (x+c/2),sq_pos_of_pos hc]
    constructor
    · intro eqn
      field_simp [den.ne'] at eqn
      have prod : (x-2*c)*(x^2+x*c+c^2/2) = 0 := by linarith only [eqn]
      linarith [(mul_eq_zero.mp prod).resolve_right pos.ne']
    · rintro rfl; field_simp; ring

#print axioms regular_neutral_branch
#print axioms pointwise_matching_counterexample
#print axioms static_mismatch_root
#print axioms exterior_termination
#print axioms neutral_curve_slope
end
end DeSitter.M1
