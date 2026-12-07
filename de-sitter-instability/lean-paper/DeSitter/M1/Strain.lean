import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

namespace DeSitter.M1
open Filter Matrix
open scoped Topology
noncomputable section

/-- Value and first two ordinary derivatives at zero. Differentiability near
zero permits the product rule to be differentiated once more. -/
structure Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  value : f 0 = a
  near : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) c 0

namespace Jet
variable {f g : ℝ → ℝ} {a b c d e h : ℝ}
theorem add (F : Jet f a b c) (G : Jet g d e h) :
    Jet (fun t => f t + g t) (a+d) (b+e) (c+h) :=
  ⟨by simp [F.value,G.value], F.near.mp (G.near.mono fun _ hg hf => hf.add hg),
   F.first.add G.first, (F.second.add G.second).congr_of_eventuallyEq
     (F.near.mp (G.near.mono fun _ hg hf => deriv_fun_add hf hg))⟩
theorem sub (F : Jet f a b c) (G : Jet g d e h) :
    Jet (fun t => f t - g t) (a-d) (b-e) (c-h) :=
  ⟨by simp [F.value,G.value], F.near.mp (G.near.mono fun _ hg hf => hf.sub hg),
   F.first.sub G.first, (F.second.sub G.second).congr_of_eventuallyEq
     (F.near.mp (G.near.mono fun _ hg hf => deriv_fun_sub hf hg))⟩
theorem mul (F : Jet f a b c) (G : Jet g d e h) :
    Jet (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+2*b*e+a*h) := by
  refine ⟨by simp [F.value,G.value], F.near.mp (G.near.mono fun _ hg hf => hf.mul hg),
    by simpa only [F.value,G.value] using! F.first.mul G.first, ?_⟩
  have H := (F.second.mul G.first).add (F.first.mul G.second)
  have H' := H.congr_of_eventuallyEq (F.near.mp (G.near.mono fun _ hg hf => deriv_fun_mul hf hg))
  convert H' using 1 <;> simp [F.value,G.value,F.first.deriv,G.first.deriv] <;> ring
end Jet

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- At a material point, F is the deformation gradient, U = Du, V = Dv.
The last equality is the quadratic shear energy density for unit modulus. -/
theorem isochoric_strain (F : ℝ → Mat3) (U V : Mat3)
    (jets : ∀ i j, Jet (fun t => F t i j) ((1 : Mat3) i j) (U i j) (V i j))
    (volume : ∀ᶠ t in 𝓝 0, (F t).det = 1) :
    U.trace = 0 ∧ V.trace = (U*U).trace ∧
      ((U.transpose*U).trace + V.trace)/2 =
        (((1/2 : ℝ) • (U+U.transpose)).transpose * ((1/2 : ℝ) • (U+U.transpose))).trace := by
  let triple (i j k : Fin 3) := ((jets 0 i).mul (jets 1 j)).mul (jets 2 k)
  have detJet := (((((triple 0 1 2).sub (triple 0 2 1)).sub (triple 1 0 2)).add
    (triple 1 2 0)).add (triple 2 0 1)).sub (triple 2 1 0)
  have detEq : (fun t => (F t).det) = _ := funext fun t => Matrix.det_fin_three (F t)
  rw [← detEq] at detJet
  have eqConst : (fun t => (F t).det) =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := volume
  have first := detJet.first.unique ((hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq eqConst)
  have second := detJet.second.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
    (by simpa using eqConst.deriv))
  norm_num [Matrix.one_apply] at first second
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith only [first,second,congrArg (fun z : ℝ => z^2) first]

/-- Integration over the reference body with its material volume measure.
Equality holds pointwise before integration, including variable modulus. -/
theorem isochoric_shear_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (modulus : Ω → ℝ)
    (F : Ω → ℝ → Mat3) (U V : Ω → Mat3)
    (jets : ∀ x i j, Jet (fun t => F x t i j) ((1 : Mat3) i j) (U x i j) (V x i j))
    (volume : ∀ x, ∀ᶠ t in 𝓝 0, (F x t).det = 1) :
    (∫ x, modulus x * (((U x).transpose*U x).trace + (V x).trace)/2 ∂μ) =
      ∫ x, modulus x * (let e := (1/2:ℝ) • (U x+(U x).transpose); (e.transpose*e).trace) ∂μ := by
  apply MeasureTheory.integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [mul_div_assoc, (isochoric_strain (F x) (U x) (V x) (jets x) (volume x)).2.2]

#print axioms isochoric_shear_energy
#print axioms isochoric_strain
end
end DeSitter.M1
