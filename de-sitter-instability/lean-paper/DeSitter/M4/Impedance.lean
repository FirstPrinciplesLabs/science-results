import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
open Complex
namespace DeSitter.M4
noncomputable section

def cotH (H x : ℂ) := cosh (H*x)/sinh (H*x)
def quadPoly (k y : ℂ) := k^2+3*k*y+3*y^2-1
def outgoing (s H x : ℂ) := exp (-s*x)*quadPoly (s/H) (cotH H x)

theorem quadrupole_impedance {s H R x : ℂ} (hH : H ≠ 0) (hR : R ≠ 0)
    (regular : sinh (H*x) ≠ 0) (tube : cotH H x = 1/(H*R))
    (den : (s*R)^2+3*(s*R)+3-(H*R)^2 ≠ 0) :
    outgoing s H x ≠ 0 ∧
    R*(-deriv (outgoing s H) x / outgoing s H x) =
      s*R + 3*(1-(H*R)^2)*(s*R+2)/((s*R)^2+3*(s*R)+3-(H*R)^2) := by
  have hd : HasDerivAt (cotH H) (H*(1-(cotH H x)^2)) x := by
    have h := (hasDerivAt_id x).const_mul H
    convert h.ccosh.div h.csinh regular using 1 <;> first | rfl | skip
    dsimp [cotH]
    field_simp
  have dp := ((((hasDerivAt_const x ((s/H)^2)).add (hd.const_mul (3*(s/H)))).add
    ((hd.pow 2).const_mul 3)).sub_const 1)
  have dq := ((((hasDerivAt_id x).const_mul (-s)).cexp).mul dp).deriv
  change deriv (outgoing s H) x = _ at dq
  have hp : quadPoly (s/H) (cotH H x) * (H*R)^2 =
      (s*R)^2+3*(s*R)+3-(H*R)^2 := by
    rw [tube]; unfold quadPoly; field_simp
  have hn : quadPoly (s/H) (cotH H x) ≠ 0 := fun hz => den (by simpa [hz] using hp.symm)
  refine ⟨mul_ne_zero (exp_ne_zero _) hn,?_⟩
  have hq : outgoing s H x ≠ 0 := mul_ne_zero (exp_ne_zero _) hn
  rw [add_comm (s*R), ← sub_eq_iff_eq_add, eq_div_iff den]
  field_simp [hq]
  rw [dq]
  dsimp [outgoing,quadPoly] at *
  rw [tube] at *
  field_simp [hH,hR]; ring

/-- A real pole outside the growing-frequency half-line, still at 0<h<1. -/
theorem tube_denominator_zero :
    0 < Real.sqrt 3/2 ∧ Real.sqrt 3/2 < 1 ∧
    (-3/2:ℝ)^2+3*(-3/2)+3-(Real.sqrt 3/2)^2 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨by positivity,?_,?_⟩ <;> nlinarith

theorem growing_tube_regular {u : ℂ} {h : ℝ} (hu : 0 ≤ u.re) (hh : 0 < h) (h1 : h < 1) :
    u^2+3*u+3-(h:ℂ)^2 ≠ 0 := by
  intro bad
  have hr := congrArg Complex.re bad
  have hi := congrArg Complex.im bad
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr hi
  have fac : u.im*(2*u.re+3) = 0 := by linarith
  have him := (mul_eq_zero.mp fac).resolve_right (by positivity)
  rw [him] at hr
  nlinarith [sq_nonneg u.re,mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+h)]

#print axioms growing_tube_regular
#print axioms quadrupole_impedance
#print axioms tube_denominator_zero
end
end DeSitter.M4
