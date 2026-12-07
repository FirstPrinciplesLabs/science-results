import Mathlib.Tactic
namespace DeSitter.M2
/-- Forward rates a,b,c follow 0→1→2→0. The reverse rates are x,y,z.
The tree weights construct a positive stationary law. -/
theorem triangle_circulation {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p+q+r=1 ∧
      p*a-q*x=q*b-r*y ∧ q*b-r*y=r*c-p*z ∧
      (p*a-q*x ≠ 0 ↔ a*b*c ≠ x*y*z) := by
  let P := x*c+b*c+x*y
  let Q := a*y+z*y+c*a
  let R := b*z+x*z+a*b
  let D := P+Q+R
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have j : P/D*a-Q/D*x=(a*b*c-x*y*z)/D := by field_simp; dsimp [P,Q]; ring
  refine ⟨P/D,Q/D,R/D,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · field_simp; rfl
  · field_simp; dsimp [P,Q,R]; ring
  · field_simp; dsimp [P,Q,R]; ring
  · rw [j]; simp [hD.ne',sub_ne_zero]

/-- The criterion applies to any stationary probability vector. -/
theorem stationary_current_iff {a b c x y z p q r : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h₁ : p*a-q*x=q*b-r*y) (h₂ : p*a-q*x=r*c-p*z) :
    p*a-q*x ≠ 0 ↔ a*b*c ≠ x*y*z := by
  have id : (p*a-q*x)*(b*c+x*c+x*y)=p*(a*b*c-x*y*z) := by
    linear_combination x*c*h₁+x*y*h₂
  have hd : 0 < b*c+x*c+x*y := by
    -- Positivity of the forward rate b is used here.
    positivity
  constructor
  · intro hn he
    rw [he,sub_self,mul_zero] at id
    exact (mul_ne_zero hn hd.ne') id
  · intro hn he
    rw [he,zero_mul] at id
    exact (mul_ne_zero hp.ne' (sub_ne_zero.mpr hn)) id.symm

/-- Stationarity and normalization force positivity at vertex 0. The cycle
criterion thus applies without a separate full-support premise on the law. -/
theorem probability_current_iff {a b c x y z p q r : ℝ}
    (hb : 0<b) (hc : 0<c) (hx : 0<x) (hy : 0<y)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (mass : p+q+r=1)
    (station1 : p*a-q*x=q*b-r*y) (station2 : p*a-q*x=r*c-p*z) :
    p*a-q*x ≠ 0 ↔ a*b*c ≠ x*y*z := by
  apply stationary_current_iff _ hb hx hy hc station1 station2
  by_contra! h
  have hz : p=0 := le_antisymm h hp
  subst p
  simp only [zero_mul,zero_sub,sub_zero] at station2
  have eq₁ : q*x=0 := by nlinarith [mul_nonneg hq hx.le,mul_nonneg hr hc.le]
  have eq₂ : r*c=0 := by linarith
  have := (mul_eq_zero.mp eq₁).resolve_right hx.ne'
  have := (mul_eq_zero.mp eq₂).resolve_right hc.ne'
  linarith

#print axioms probability_current_iff
#print axioms triangle_circulation
#print axioms stationary_current_iff
end DeSitter.M2
