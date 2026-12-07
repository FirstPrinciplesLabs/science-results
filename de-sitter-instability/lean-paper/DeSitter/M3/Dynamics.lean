import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- F10. Differentiate in log radius, at fixed action. The supplied
differential of X has coefficients X_H and -B in these coordinates. -/
theorem static_slope (H σ X : ℝ → ℝ) (q m ξ lam A g B XH σ' : ℝ)
    (dH : HasDerivAt H (H q) q) (dσ : HasDerivAt σ σ' q)
    (dX : HasDerivAt X (XH-B*σ') q)
    (gap : σ =ᶠ[𝓝 q] fun u => m+12*ξ*(H u)^2+lam*X u/6)
    (regular : 1+lam*B/6 ≠ 0) :
    let sd := (24*ξ*(H q)^2+lam*XH/6)/(1+lam*B/6)
    let xd := (XH-24*ξ*(H q)^2*B)/(1+lam*B/6)
    let trace := fun u => -m*X u+A*((σ u)^2/2-2*σ u*(H u)^2+29/15*(H u)^4)
    let χ := -(-m*xd+A*((σ q-2*(H q)^2)*sd-4*σ q*(H q)^2+116/15*(H q)^4))
    σ' = sd ∧ HasDerivAt X xd q ∧
      HasDerivAt (fun u => 3*(H u)^2+2*π*g*trace u) (6*(H q)^2-2*π*g*χ) q := by
  dsimp only
  have dg := ((((dH.pow 2).const_mul (12*ξ)).const_add m).add ((dX.const_mul lam).div_const 6)).congr_of_eventuallyEq gap
  have eq := dσ.unique dg
  have es : σ' = (24*ξ*(H q)^2+lam*XH/6)/(1+lam*B/6) := by
    apply (eq_div_iff regular).mpr; nlinarith [eq]
  have ex : XH-B*σ' = (XH-24*ξ*(H q)^2*B)/(1+lam*B/6) := by
    apply (eq_div_iff regular).mpr
    linear_combination -B * (eq_div_iff regular |>.mp es)
  refine ⟨es, ex ▸ dX, ?_⟩
  have dt := (dX.const_mul (-m)).add (((((dσ.pow 2).div_const 2).sub
      ((dσ.const_mul 2).mul (dH.pow 2))).add ((dH.pow 4).const_mul (29/15))).const_mul A)
  convert ((dH.pow 2).const_mul 3).add (dt.const_mul (2*π*g)) using 1
  rw [← es, ← ex]; simp only [Pi.pow_apply]; ring

/-- F12. For the upward-opening reduced Riccati drift the lower root
attracts every initial value below the upper root. Explicit logistic
coordinates also cover initial data below the lower equilibrium. -/
def riccatiOrbit (l h c v t : ℝ) :=
  let r := (v-l)/(h-v)*exp (-c*(h-l)*t)
  (l+h*r)/(1+r)

theorem riccati_basin {l h c v : ℝ} (roots : l < h) (drift : 0 < c) (basin : v < h) :
    HasDerivAt (fun x => c*(x-l)*(x-h)) (c*(l-h)) l ∧ c*(l-h)<0 ∧
    HasDerivAt (fun x => c*(x-l)*(x-h)) (c*(h-l)) h ∧ 0<c*(h-l) ∧
    riccatiOrbit l h c v 0 = v ∧
    (∀ t ≥ 0, HasDerivAt (riccatiOrbit l h c v)
      (c*(riccatiOrbit l h c v t-l)*(riccatiOrbit l h c v t-h)) t) ∧
    Tendsto (riccatiOrbit l h c v) atTop (𝓝 l) := by
  have deriv (x : ℝ) := (((hasDerivAt_id x).sub_const l).const_mul c).mul ((hasDerivAt_id x).sub_const h)
  have hv := sub_pos.mpr basin
  have hc := mul_pos drift (sub_pos.mpr roots)
  let r := (v-l)/(h-v)
  have hr : -1 < r := (lt_div_iff₀ hv).mpr (by linarith)
  have lim : Tendsto (fun t : ℝ => r * exp (-c*(h-l)*t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -c*(h-l)<0 by nlinarith))).const_mul r
  refine ⟨by convert deriv l using 1 <;> first | rfl | simp, by nlinarith, by convert deriv h using 1 <;> first | rfl | simp, hc, ?_, ?_, ?_⟩
  · simp [riccatiOrbit]
    apply (div_eq_iff (by change 1+r ≠ 0; linarith)).mpr
    field_simp [hv.ne']; ring
  · intro t ht
    have e := exp_pos (-c*(h-l)*t)
    have eu : exp (-c*(h-l)*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le ht])
    have den : 1+r*exp (-c*(h-l)*t) ≠ 0 := by
      nlinarith [mul_pos (show 0 < r+1 by linarith) e]
    have d := ((((hasDerivAt_id t).const_mul (-c*(h-l))).exp).const_mul r)
    convert (((d.const_mul h).const_add l).div (d.const_add 1) den) using 1 <;> try rfl
    dsimp only [riccatiOrbit, id_eq]
    change c*((l+h*(r*_))/(1+r*_)-l)*((l+h*(r*_))/(1+r*_)-h) = _
    try dsimp only [Pi.add_apply,Pi.mul_apply,id_eq]
    generalize exp (-c*(h-l)*t) = E at den ⊢
    field_simp [den]; ring
  · unfold riccatiOrbit
    simpa [r,Pi.div_def] using ((lim.const_mul h).const_add l).div (lim.const_add 1) (by norm_num)


/-- Uniqueness on each finite forward interval upgrades the explicit
orbit to attraction of every solution with the same in-basin datum. -/
theorem riccati_return {l h c v : ℝ} (roots : l<h) (drift : 0<c) (basin : v<h)
    (y : ℝ → ℝ) (initial : y 0=v)
    (ode : ∀ t ≥ 0, HasDerivAt y (c*(y t-l)*(y t-h)) t) :
    Tendsto y atTop (𝓝 l) := by
  obtain ⟨_,_,_,_,z0,dz,zlim⟩ := riccati_basin roots drift basin
  let z := riccatiOrbit l h c v
  apply zlim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (ode t ht.1).continuousAt.continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (dz t ht.1).continuousAt.continuousWithinAt
  let amp := fun t => |c*(y t+z t-l-h)|
  have ca : ContinuousOn amp (Icc 0 T) := (continuousOn_const.mul (((cy.add cz).sub continuousOn_const).sub continuousOn_const)).abs
  obtain ⟨t,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) ca
  let K : NNReal := ⟨amp t,abs_nonneg _⟩
  have lip (s : ℝ) (hs : s ∈ Ico 0 T) :
      LipschitzOnWith K (fun x => c*(x-l)*(x-h)) ({y s,z s} : Set ℝ) := by
    apply LipschitzOnWith.of_dist_le_mul
    have hbound : amp s ≤ K := hm ⟨hs.1,hs.2.le⟩
    have bound : dist (c*(y s-l)*(y s-h)) (c*(z s-l)*(z s-h)) ≤ K*dist (y s) (z s) := by
      rw [Real.dist_eq,Real.dist_eq,show c*(y s-l)*(y s-h)-c*(z s-l)*(z s-h) =
        c*(y s+z s-l-h)*(y s-z s) by ring,abs_mul]
      exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    rintro a (rfl|ha) b (rfl|hb)
    · simp
    · simpa only [Set.mem_singleton_iff.mp hb] using bound
    · rw [Set.mem_singleton_iff.mp ha,dist_comm,dist_comm (z s)]; exact bound
    · rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]; simp
  have eq := ODE_solution_unique_of_mem_Icc_right (s := fun s => {y s,z s}) lip cy
    (fun t ht => (ode t ht.1).hasDerivWithinAt) (fun _ _ => by simp) cz
    (fun t ht => (dz t ht.1).hasDerivWithinAt) (fun _ _ => by simp) (initial.trans z0.symm)
  exact (eq (right_mem_Icc.mpr hT)).symm

/-- Chain rule along the fixed-action branch in (log H, sigma) coordinates. -/
theorem wick_branch_derivative (x : ℝ × ℝ → ℝ) (σ : ℝ → ℝ)
    (J : (ℝ × ℝ) →L[ℝ] ℝ) {q XH B sd : ℝ} (dσ : HasDerivAt σ sd q)
    (dx : HasFDerivAt x J (q,σ q)) (partials : ∀ v, J v=XH*v.1-B*v.2) :
    HasDerivAt (fun u => x (u,σ u)) (XH-B*sd) q := by
  have du := (hasDerivAt_id q).prodMk dσ
  convert dx.comp_hasDerivAt q du using 1 <;> first | rfl | simp [partials]


/-- Uniform Lyapunov estimate throughout the lower basin. A perturbation
below the upper root eventually leaves its vicinity by riccati_return. -/
theorem riccati_stability {l h c v t : ℝ} (roots : l<h) (drift : 0<c) (basin : v<h) (ht : 0≤t) :
    |riccatiOrbit l h c v t-l| ≤ |v-l| := by
  let E := exp (-c*(h-l)*t)
  have ep : 0<E := exp_pos _
  have eu : E≤1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_pos drift (sub_pos.mpr roots)).le ht])
  let den := h-v+(v-l)*E
  have lb : (h-l)*E ≤ den := by dsimp [den]; nlinarith [mul_nonneg (sub_pos.mpr basin).le (sub_nonneg.mpr eu)]
  have pd : 0<den := (mul_pos (sub_pos.mpr roots) ep).trans_le lb
  have eq : riccatiOrbit l h c v t-l = (v-l)*((h-l)*E/den) := by
    change (l+h*((v-l)/(h-v)*E))/(1+(v-l)/(h-v)*E)-l = _
    have hne : 1+(v-l)/(h-v)*E=den/(h-v) := by dsimp [den]; field_simp [sub_ne_zero.mpr basin.ne']
    rw [hne]; field_simp [pd.ne',sub_ne_zero.mpr basin.ne']; dsimp [den]; ring
  rw [eq,abs_mul,abs_of_nonneg (div_nonneg (mul_pos (sub_pos.mpr roots) ep).le pd.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one pd).mpr lb)

#print axioms riccati_stability

#print axioms wick_branch_derivative
#print axioms riccati_return

#print axioms static_slope
#print axioms riccati_basin
end DeSitter.M3
