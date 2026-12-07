import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- G14. Relative storage and its composite tangent gap. dm is the bare
directional derivative along the segment between the two configurations. -/
theorem wall_storage {C a₀ m m₀ dm : ℝ} (hC : 0<C)
    (hm : 0<a₀^2-2*m/C) (hm₀ : 0<a₀^2-2*m₀/C)
    (mass : ℝ → ℝ) (conv : ConvexOn ℝ (Icc 0 1) mass)
    (p0 : mass 0=m₀) (p1 : mass 1=m) (dp : HasDerivAt mass dm 0) :
    let a := fun u => sqrt (a₀^2-2*u/C)
    let F := fun u => C*(a₀-a u)
    HasDerivAt F (1/a m₀) m₀ ∧
    F m-F m₀-(m-m₀)/a m₀ = C*(a m-a m₀)^2/(2*a m₀) ∧
    F m-F m₀-dm/a m₀ = C*(a m-a m₀)^2/(2*a m₀)+(m-m₀-dm)/a m₀ ∧
    0 ≤ F m-F m₀-dm/a m₀ := by
  dsimp only
  have hp := sqrt_pos.mpr hm₀
  have hs := sq_sqrt hm.le
  have hs₀ := sq_sqrt hm₀.le
  have d := ((((hasDerivAt_id m₀).const_mul 2).div_const C).const_sub (a₀^2)).sqrt hm₀.ne'
  have iden : C*(a₀-sqrt (a₀^2-2*m/C))-C*(a₀-sqrt (a₀^2-2*m₀/C))-
      (m-m₀)/sqrt (a₀^2-2*m₀/C) =
      C*(sqrt (a₀^2-2*m/C)-sqrt (a₀^2-2*m₀/C))^2/(2*sqrt (a₀^2-2*m₀/C)) := by
    generalize sqrt (a₀^2-2*m/C) = a at hs ⊢
    generalize sqrt (a₀^2-2*m₀/C) = b at hp hs₀ ⊢
    field_simp [hC.ne'] at hs hs₀
    field_simp [hp.ne']; nlinarith only [hs,hs₀]
  have bare := conv.le_slope_of_hasDerivAt (by simp) (by simp) (by norm_num : (0:ℝ)<1) dp
  simp [slope_def_field,p0,p1] at bare
  have composite : C*(a₀-sqrt (a₀^2-2*m/C))-C*(a₀-sqrt (a₀^2-2*m₀/C))-dm/sqrt (a₀^2-2*m₀/C) =
      C*(sqrt (a₀^2-2*m/C)-sqrt (a₀^2-2*m₀/C))^2/(2*sqrt (a₀^2-2*m₀/C))+
      (m-m₀-dm)/sqrt (a₀^2-2*m₀/C) := by rw [← iden]; ring
  refine ⟨?_,iden,composite,?_⟩
  · convert (d.const_sub a₀).const_mul C using 1 <;> first | rfl | (dsimp; field_simp [hC.ne',hp.ne'])
  · rw [composite]
    have : 0 ≤ m-m₀-dm := by linarith
    positivity

/-- G15. x=Hr_c parametrizes the positive-mass branch from the left at
x=1. Positive physical prefactors and additive reference energies absorb
into the two unknown affine constants. -/
theorem no_affine_clock {y L : ℝ} (_hy : 0<y) (hL : L<1)
    (wall : ∀ x ∈ Ioo L 1, 0 < 1-y^2-x*(1-x^2)/y) :
    ¬ ∃ k d : ℝ, ∀ x ∈ Ioo L 1,
      1-x^2 = k*sqrt (1-y^2-x*(1-x^2)/y)+d := by
  rintro ⟨k,d,eq⟩
  let P : Polynomial ℝ := (1-Polynomial.X^2-Polynomial.C d)^2
  let Q : Polynomial ℝ := Polynomial.C (k^2)*
    (Polynomial.C (1-y^2)-Polynomial.X*(1-Polynomial.X^2)*Polynomial.C y⁻¹)
  have same := Polynomial.eq_of_infinite_eval_eq P Q ((Set.Ioo_infinite hL).mono (by
    intro x hx
    change P.eval x = Q.eval x
    simp [P,Q,← div_eq_mul_inv]
    have he : 1-x^2-d=k*sqrt (1-y^2-x*(1-x^2)/y) := by linarith [eq x hx]
    rw [he,mul_pow,sq_sqrt (wall x hx).le]))
  have ev (x : ℝ) := congrArg (Polynomial.eval x) same
  have e0 := ev 0; have e1 := ev 1; have en := ev (-1); have e2 := ev 2; have em := ev (-2)
  norm_num [P,Q] at e0 e1 en e2 em
  nlinarith only [e2,em,e1,en,e0]

/-- Positive wall lapse. Ratio of the entropy and wall charge derivatives
with respect to x. Near x=1 the common horizon parametrization is regular. -/
theorem clock_derivative_ratio {y x : ℝ} (hy : 0<y)
    (hx : 0<1-y^2-x*(1-x^2)/y) (_hc : 3*x^2-1 ≠ 0) :
    deriv (fun u : ℝ => 1-u^2) x /
      deriv (fun u : ℝ => -sqrt (1-y^2-u*(1-u^2)/y)) x =
      4*y*x*sqrt (1-y^2-x*(1-x^2)/y)/(3*x^2-1) := by
  have de := ((hasDerivAt_id x).pow 2).const_sub 1
  have dw := (((((hasDerivAt_id x).mul de).div_const y).const_sub (1-y^2)).sqrt hx.ne').neg
  have e1 : deriv (fun u : ℝ => 1-u^2) x = -2*x := by convert de.deriv using 1 <;> first | rfl | (dsimp; ring)
  have e2 : deriv (fun u : ℝ => -sqrt (1-y^2-u*(1-u^2)/y)) x =
      -(3*x^2-1)/(2*y*sqrt (1-y^2-x*(1-x^2)/y)) := by
    convert dw.deriv using 1 <;> first | rfl | (dsimp; ring)
  rw [e1,e2,div_div_eq_mul_div]
  field_simp [_hc]; ring

#print axioms wall_storage
#print axioms no_affine_clock
#print axioms clock_derivative_ratio
end DeSitter.M3
