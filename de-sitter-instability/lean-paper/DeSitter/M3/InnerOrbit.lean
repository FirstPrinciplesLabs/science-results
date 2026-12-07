import DeSitter.M3.Friedmann
import DeSitter.Base.Level4Bounce
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- Existence for every inner-branch datum. Continue the regular squared
radius explicitly and restrict it to its positive contracting segment. -/
theorem inner_orbit_to_zero {k u : ℝ} (hk : 0<k) (hc : k<1/4) (hu : 0<u)
    (hi : u<DeSitter.Algebra.innerRoot k) :
    ∃ (y : ℝ → ℝ) (T : ℝ), 0<T ∧ T ≤ u/(2*sqrt (u^2-u+k)) ∧ y 0=u ∧ y T=0 ∧
      ∀ t ∈ Ico 0 T, 0<y t ∧ HasDerivAt y (-2*sqrt ((y t)^2-y t+k)) t := by
  let v := -2*sqrt (u^2-u+k)
  let A := (2*u-1+v)/4
  let B := (2*u-1-v)/4
  have half := hi.trans (DeSitter.Algebra.frw_subcritical hk hc).2.1
  have hh := (DeSitter.Algebra.frw_subcritical hk hc).2.2.2 u hu
  have rate := hh.mpr (Or.inl hi.le)
  have ne : DeSitter.Algebra.frwRateSq k u ≠ 0 := by
    intro he
    rcases ((DeSitter.Algebra.frw_turning_points hu).mp he).2 with h|h
    · exact hi.ne h
    · linarith [(DeSitter.Algebra.frw_subcritical hk hc).2.2.1]
  have qpos : 0<u^2-u+k := by
    have h := mul_pos (lt_of_le_of_ne rate (Ne.symm ne)) hu
    unfold DeSitter.Algebra.frwRateSq at h
    field_simp [hu.ne'] at h; nlinarith
  have hv : v<0 := by dsimp [v]; nlinarith [sqrt_pos.mpr qpos]
  have hv2 : v^2 = 4*(u^2-u+k) := by dsimp [v]; nlinarith [sq_sqrt qpos.le]
  have prod : 16*A*B=1-4*k := by dsimp [A,B]; nlinarith only [hv2]
  have ha : A<0 := by dsimp [A]; linarith
  have hb : B<0 := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le hn]
  have hab : A<B := by dsimp [A,B]; linarith
  let y := DeSitter.Bounce.radiusSq A B
  have initial : y 0=u := by simp [y,DeSitter.Bounce.radiusSq,A,B]; ring
  have speed (t : ℝ) (ht : 0≤t) : DeSitter.Bounce.speed A B t < 0 := by
    have ep := Real.one_le_exp_iff.mpr (show 0≤2*t by linarith)
    have em := exp_le_one_iff.mpr (show -2*t≤0 by linarith)
    dsimp [DeSitter.Bounce.speed]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr ep),
      mul_nonpos_of_nonpos_of_nonneg hb.le (sub_nonneg.mpr em)]
  have energy (t : ℝ) : (DeSitter.Bounce.speed A B t)^2=4*((y t)^2-y t+k) := by
    have e : exp (2*t)*exp (-2*t)=1 := by rw [← exp_add]; ring_nf; simp
    dsimp [y,DeSitter.Bounce.radiusSq,DeSitter.Bounce.speed]
    linear_combination -16*A*B*e-prod
  have ode (t : ℝ) (ht : 0≤t) : HasDerivAt y (-2*sqrt ((y t)^2-y t+k)) t := by
    have en := energy t
    have nonneg : 0≤(y t)^2-y t+k := by nlinarith [sq_nonneg (DeSitter.Bounce.speed A B t)]
    convert (DeSitter.Bounce.explicit_evolution A B t).1 using 1
    nlinarith [sq_sqrt nonneg,speed t ht,sqrt_nonneg ((y t)^2-y t+k)]
  obtain ⟨T,hT,hit⟩ := inner_collapse hk hc hu hi y initial
    (fun t _ => (DeSitter.Bounce.explicit_evolution A B t).1.continuousAt.continuousWithinAt)
    (fun t ht _ => ode t ht.1.le)
  have mono := strictAntiOn_of_deriv_neg (f := y) (convex_Ici 0)
    (fun t _ => (DeSitter.Bounce.explicit_evolution A B t).1.continuousAt.continuousWithinAt)
    (fun t ht => by rw [(DeSitter.Bounce.explicit_evolution A B t).1.deriv]; exact speed t (interior_subset ht))
  exact ⟨y,T,hT.1,hT.2,initial,hit, fun t ht => ⟨hit ▸ mono ht.1 hT.1.le ht.2,ode t ht.1⟩⟩

#print axioms inner_orbit_to_zero
end DeSitter.M3
