import DeSitter.M1.Strain
import DeSitter.Top10.Affine
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Matrix.PosDef

namespace DeSitter.M1
open Real Filter Set MeasureTheory Matrix
open scoped Topology
noncomputable section
namespace Affine

/-- On [0,1], q=y². The extension keeps all logarithm arguments positive. -/
private def q (y : ℝ) := min 1 (y^2)
private theorem qpos (y : ℝ) : 0 ≤ q y := le_min zero_le_one (sq_nonneg y)
private theorem qle (y : ℝ) : q y ≤ 1 := min_le_left _ _
private def axis (s t : ℝ) := exp (2*s*t)
private def denominator (s t y : ℝ) := 1-q y + q y*axis s t
private theorem den_pos (s t y : ℝ) : 0 < denominator s t y := by
  unfold denominator
  rcases (qpos y).eq_or_lt with hz | hp
  · simp [← hz]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (qle _)) (mul_pos hp (exp_pos _))

private def logFactor (s t y : ℝ) := -log (denominator s t y)/2
private def velocity (s t y : ℝ) := -s*q y*axis s t / denominator s t y
private def accel (s t y : ℝ) := -2*s^2*q y*(1-q y)*axis s t / denominator s t y^2

private theorem dAxis (s t : ℝ) : HasDerivAt (axis s) (2*s*axis s t) t := by
  unfold axis
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul (2*s)).exp)
private theorem dDen (s t y : ℝ) : HasDerivAt (fun t => denominator s t y)
    (q y*(2*s*axis s t)) t := by
  simpa [denominator] using ((dAxis s t).const_mul (q y)).const_add (1-q y)
private theorem dLog (s t y : ℝ) : HasDerivAt (fun t => logFactor s t y) (velocity s t y) t := by
  convert (((dDen s t y).log (den_pos s t y).ne').neg.div_const 2) using 1 <;>
    first | rfl | (unfold velocity; ring)
private theorem dVel (s t y : ℝ) : HasDerivAt (fun t => velocity s t y) (accel s t y) t := by
  convert (((dAxis s t).const_mul (-s*q y)).div (dDen s t y) (den_pos s t y).ne') using 1 <;>
    first | rfl | (unfold accel; field_simp [(den_pos s t y).ne']; unfold denominator; ring)

/-- Compact ellipsoid integral in principal logarithmic axes. Substitute
y=(1+ζ)^(-1/2) in the normalized ellipsoid representation. -/
private def density (s : Fin 3 → ℝ) (t y : ℝ) :=
  exp (∑ i, logFactor (s i) t y)
private def speed (s : Fin 3 → ℝ) (t y : ℝ) := ∑ i, velocity (s i) t y
private def density₁ (s : Fin 3 → ℝ) (t y : ℝ) := density s t y * speed s t y
private def density₂ (s : Fin 3 → ℝ) (t y : ℝ) :=
  density₁ s t y * speed s t y + density s t y * ∑ i, accel (s i) t y

private theorem dDensity (s : Fin 3 → ℝ) (t y : ℝ) :
    HasDerivAt (fun t => density s t y) (density₁ s t y) t :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dLog (s i) t y)).exp
private theorem dDensity₁ (s : Fin 3 → ℝ) (t y : ℝ) :
    HasDerivAt (fun t => density₁ s t y) (density₂ s t y) t :=
  (dDensity s t y).mul (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dVel (s i) t y)

private theorem integral_derivative {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ t y, HasDerivAt (fun z => F z y) (G t y) t) (t : ℝ) :
    HasDerivAt (fun z => ∫ y in (0:ℝ)..1, F z y) (∫ y in (0:ℝ)..1, G t y) t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := t-1) (b := t+1) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hg.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (s := Icc (t-1) (t+1)) (bound := fun _ => B) (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun z => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  · exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine .of_forall fun y hy z hz => hB (z,y) ⟨hz, ?_⟩
    exact ⟨hy.1.le.trans' (by norm_num), hy.2.trans (by norm_num)⟩
  · exact intervalIntegrable_const
  · exact .of_forall fun y _ z _ => hd z y

@[fun_prop] private theorem continuous_den (s : ℝ) : Continuous (fun p : ℝ × ℝ => denominator s p.1 p.2) := by
  unfold denominator q axis; fun_prop

private theorem gravityJet (s : Fin 3 → ℝ) (stf : ∑ i, s i = 0) :
    Jet (fun t => ∫ y in (0:ℝ)..1, density s t y) 1 0
      ((-4/15:ℝ)*∑ i, s i^2) := by
  have dn (i) (p : ℝ × ℝ) := (den_pos (s i) p.1 p.2).ne'
  have dens : Continuous (Function.uncurry (density s)) := by
    unfold Function.uncurry density logFactor
    fun_prop (disch := first | exact dn _ _ | exact fun p => dn _ p)
  have vel : Continuous (Function.uncurry (speed s)) := by
    unfold Function.uncurry speed velocity q axis
    fun_prop (disch := first | exact dn _ _ | exact fun p => dn _ p)
  have d1 : Continuous (Function.uncurry (density₁ s)) := dens.mul vel
  have d2 : Continuous (Function.uncurry (density₂ s)) := by
    apply Continuous.add (d1.mul vel)
    apply Continuous.mul dens
    unfold accel q axis
    fun_prop (disch := first | exact pow_ne_zero _ (dn _ _) | exact fun p => pow_ne_zero _ (dn _ p))
  have H := integral_derivative dens d1 (dDensity s)
  have H' := integral_derivative d1 d2 (dDensity₁ s) 0
  have e0 (y) : density s 0 y = 1 := by simp [density,logFactor,denominator,axis]
  have v0 (y) : speed s 0 y = 0 := by
    simp [speed, velocity,denominator,axis,← Finset.sum_mul,stf]
  have e1 (y) : density₁ s 0 y = 0 := by simp [density₁,v0]
  have e2 (y) : density₂ s 0 y = (-2*∑ i, s i^2)*(q y - q y^2) := by
    simp [density₂,e1,e0,accel,denominator,axis,Fin.sum_univ_three]
    ring
  have avg : (∫ y in (0:ℝ)..1, (q y - q y^2)) = 2/15 := by
    have eq : (∫ y in (0:ℝ)..1, (q y - q y^2)) = ∫ y in (0:ℝ)..1, (y^2-y^4) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      dsimp only [q]
      rw [min_eq_right (by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)])]
      ring
    rw [eq,intervalIntegral.integral_sub (f := fun y : ℝ => y^2) (g := fun y : ℝ => y^4) ((continuous_id.pow 2).intervalIntegrable ..) ((continuous_id.pow 4).intervalIntegrable ..)]
    norm_num [integral_pow]
  refine ⟨by simp [e0], .of_forall fun t => (H t).differentiableAt, by simpa [e1] using H 0, ?_⟩
  have hd : deriv (fun t => ∫ y in (0:ℝ)..1, density s t y) =
      fun t => ∫ y in (0:ℝ)..1, density₁ s t y := funext fun t => (H t).deriv
  rw [hd]
  convert H' using 1
  simp_rw [e2, intervalIntegral.integral_const_mul,avg]
  ring

def energy (s : Fin 3 → ℝ) (χ t : ℝ) :=
  1 - (∫ y in (0:ℝ)..1, density s t y) - χ/6*((∑ i, axis (s i) t)-3)

theorem affine_stiffness (s : Fin 3 → ℝ) (stf : ∑ i, s i = 0) (χ : ℝ) :
    deriv (energy s χ) 0 = 0 ∧
    deriv (deriv (energy s χ)) 0 / 2 = (2/15-χ/3)*∑ i, s i^2 := by
  have G := gravityJet s stf
  have H t := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dAxis (s i) t
  have step (t) (h : DifferentiableAt ℝ (fun t => ∫ y in (0:ℝ)..1, density s t y) t) :=
    ((hasDerivAt_const t (1:ℝ)).sub h.hasDerivAt).sub (((H t).sub_const 3).const_mul (χ/6))
  have v := (step 0 G.first.differentiableAt).deriv
  have dv := ((hasDerivAt_const 0 (0:ℝ)).sub G.second).sub
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (dAxis (s i) 0).const_mul (2*s i)).const_mul (χ/6))
  have de : deriv (energy s χ) =ᶠ[𝓝 0] _ := G.near.mono fun t ht => (step t ht).deriv
  have dd := (dv.congr_of_eventuallyEq de).deriv
  constructor
  · change deriv (energy s χ) 0 = _ at v
    rw [v,G.first.deriv]
    simp [axis,← Finset.mul_sum,stf]
  · rw [dd]; simp [axis,Fin.sum_univ_three]; ring

/-- The compact integral used for differentiation equals the original
improper ellipsoid integral in its three principal axes. -/
theorem energy_ellipsoid (s : Fin 3 → ℝ) (χ t : ℝ) :
    energy s χ t = 1 -
      (∫ z in Ioi (0:ℝ), (∏ i, (Real.sqrt (z + exp (2*s i*t)))⁻¹)/2)
      - χ/6*((∑ i, exp (2*s i*t))-3) := by
  let f (y : ℝ) := 1/y^2-1
  have der (y : ℝ) (h : y ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt f (-2/y^3) (Ioo 0 1) y := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_pow 2 y) (pow_ne_zero 2 h.1.ne')).sub_const 1) using 1 <;>
      first | rfl | (field_simp [h.1.ne']; ring)
  have decreasing : AntitoneOn f (Ioo 0 1) := by
    intro a ha b hb hab
    exact sub_le_sub_right (one_div_le_one_div_of_le (sq_pos_of_pos ha.1)
      (pow_le_pow_left₀ ha.1.le hab 2)) 1
  have image : f '' Ioo (0:ℝ) 1 = Ioi (0:ℝ) := by
    ext z; constructor
    · rintro ⟨y,hy,rfl⟩
      change 0 < 1/y^2-1
      have hy2 : y^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < 1+y by linarith [hy.1])]
      exact sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hy.1)).2 (by linarith))
    · intro hz; change 0 < z at hz
      have h : 0 < z+1 := by linarith
      have hs := Real.sq_sqrt h.le
      have hp := Real.sqrt_pos.mpr h
      refine ⟨1/√(z+1), ⟨by positivity,(div_lt_one hp).mpr (by nlinarith)⟩,?_⟩
      simp [f,div_pow,hs]
  let g (z : ℝ) := (∏ i, (√(z+axis (s i) t))⁻¹)/2
  have cv := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo der decreasing g
  rw [image] at cv
  unfold energy
  congr 2
  change (∫ y in (0:ℝ)..1, density s t y) = ∫ z in Ioi (0:ℝ), g z
  rw [cv, intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hy2 : q y = y^2 := min_eq_right (by nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hy.2.le)])
  have factor (i) : (√(f y + axis (s i) t))⁻¹ = y*exp (logFactor (s i) t y) := by
    have hd := den_pos (s i) t y
    have pos := Real.sqrt_pos.mpr hd
    have hlog : exp (logFactor (s i) t y) = (√(denominator (s i) t y))⁻¹ := by
      rw [sqrt_eq_rpow,Real.rpow_def_of_pos hd,← Real.exp_neg]
      unfold logFactor; congr 1; ring
    have hf : f y + axis (s i) t = denominator (s i) t y / y^2 := by
      unfold f denominator; rw [hy2]; field_simp [hy.1.ne']
    rw [hf,Real.sqrt_div hd.le,Real.sqrt_sq hy.1.le,hlog]; field_simp
  dsimp only [smul_eq_mul,g]
  simp_rw [factor,Finset.prod_mul_distrib,← Real.exp_sum]
  simp [density,hy.1.ne']; field_simp [hy.1.ne'] <;> ring

/-- The compact ellipsoid functional along exp(tS), evaluated in its
principal axes, for any real symmetric trace-free tangent S. -/
theorem matrix_stiffness (S : Mat3) (hS : S.IsHermitian) (tr : S.trace = 0) (χ : ℝ) :
    deriv (deriv (energy hS.eigenvalues χ)) 0 / 2 = (2/15-χ/3)*(S*S).trace := by
  have ht : ∑ i, hS.eigenvalues i = 0 := by simpa using hS.trace_eq_sum_eigenvalues.symm.trans tr
  rw [(affine_stiffness _ ht χ).2]
  congr 1
  let T := Unitary.conjStarAlgAut ℝ (Matrix (Fin 3) (Fin 3) ℝ) (star hS.eigenvectorUnitary)
  have diag : T S = diagonal hS.eigenvalues := by simpa [T,Function.comp_def] using hS.conjStarAlgAut_star_eigenvectorUnitary
  have inv (Z : Mat3) : (T Z).trace = Z.trace := by
    change ((star (hS.eigenvectorUnitary : Mat3)) * Z * hS.eigenvectorUnitary).trace = _
    rw [Matrix.trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self,one_mul]
  rw [← inv (S*S),map_mul,diag,diagonal_mul_diagonal]
  simp [Matrix.trace,pow_two]

theorem stiffness_signs (S : Mat3) (hS : S.IsHermitian) (tr : S.trace = 0) (hn : S ≠ 0)
    (χ : ℝ) :
    let a := deriv (deriv (energy hS.eigenvalues χ)) 0 / 2
    (0 < a ↔ χ < 2/5) ∧ (a = 0 ↔ χ = 2/5) ∧ (a < 0 ↔ 2/5 < χ) := by
  dsimp only
  rw [matrix_stiffness S hS tr]
  have h := DeSitter.Top10.spherical_quadrupole (x := 0) (by norm_num) S hS hn
  have pos : 0 < (S*S).trace := by linarith
  have neg (b : ℝ) : b*(S*S).trace < 0 ↔ b < 0 := by
    rw [← zero_mul (S*S).trace, mul_lt_mul_iff_of_pos_right pos, zero_mul]
  simp only [mul_pos_iff_of_pos_right pos, mul_eq_zero, pos.ne', or_false, neg]
  exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

/-- Two diagonal and three off-diagonal components are free. -/
def tangent (v : Fin 5 → ℝ) : Mat3 :=
  !![v 0,v 2,v 3; v 2,v 1,v 4; v 3,v 4,-v 0-v 1]

theorem five_tangent_coordinates (S : Mat3) :
    (S.IsHermitian ∧ S.trace = 0) ↔ ∃! v : Fin 5 → ℝ, tangent v = S := by
  constructor
  · rintro ⟨hs,ht⟩
    let v : Fin 5 → ℝ := ![S 0 0,S 1 1,S 0 1,S 0 2,S 1 2]
    have sym (i j) : S j i = S i j := by simpa using hs.apply i j
    simp [Matrix.trace, Fin.sum_univ_three] at ht
    refine ⟨v, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [tangent,v] <;> first | apply sym | linarith
    · intro w e
      funext i
      fin_cases i <;> simp [v,← e,tangent]
  · rintro ⟨v,rfl,_⟩
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [tangent]
    · simp [Matrix.trace, Fin.sum_univ_three,tangent]

#print axioms energy_ellipsoid
#print axioms five_tangent_coordinates
#print axioms matrix_stiffness
#print axioms stiffness_signs
#print axioms affine_stiffness
end Affine
end
end DeSitter.M1
