import DeSitter.Base.VerifiedAlgebra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- E04. Jet form of the exact change of variables at positive squared radius. -/
theorem trace_system {y v X u : ℝ → ℝ} {t α m I v' u' : ℝ}
    (hy : 0 < y t) (dy : HasDerivAt y (v t) t) (dv : HasDerivAt v v' t)
    (du : HasDerivAt u u' t) (_dx : HasDerivAt X (u t) t) :
    let Z := fun s => v s + α * y s * u s / 2
    v' = 4*y t-2-α*y t*(u'/2+3*(v t/(2*y t))*u t/2-m^2*X t-I) ↔
      v t = Z t - α*y t*u t/2 ∧ HasDerivAt Z
        (4*y t-2+α*m^2*y t*X t+α*y t*I-α*u t*Z t/4+α^2*y t*u t^2/8) t := by
  dsimp only
  have d := dv.add ((((dy.const_mul α).mul du).div_const 2))
  constructor
  · intro h
    refine ⟨by ring, ?_⟩
    convert d using 1
    rw [h]; field_simp [hy.ne']; ring
  · rintro ⟨_, h⟩
    have e := h.unique d
    field_simp [hy.ne'] at e ⊢
    nlinarith only [e]

/-- E06. Any continuation obeying the contracting ODE while positive hits zero
by the initial-radius / initial-speed deadline. -/
theorem inner_collapse {k u : ℝ} (hk : 0 < k) (hcrit : k < 1/4)
    (hu : 0 < u) (hinner : u < DeSitter.Algebra.innerRoot k)
    (y : ℝ → ℝ) (hzero : y 0 = u) :
    let c := 2*sqrt (u^2-u+k)
    let T := u/c
    ContinuousOn y (Icc 0 T) →
    (∀ t ∈ Ioo 0 T, 0 < y t → HasDerivAt y (-2*sqrt ((y t)^2-y t+k)) t) →
    ∃ t ∈ Ioc 0 T, y t = 0 := by
  dsimp only
  let c := 2*sqrt (u^2-u+k)
  let T := u/c
  have hs := sq_sqrt (show 0 ≤ 1-4*k by linarith)
  have hhalf := hinner.trans (DeSitter.Algebra.frw_subcritical hk hcrit).2.1
  unfold DeSitter.Algebra.innerRoot at hinner
  have hroot : sqrt (1-4*k) < 1-2*u := by linarith
  have hq : 0 < u^2-u+k := by
    nlinarith [mul_pos (sub_pos.mpr hroot) (show 0 < 1-2*u+sqrt (1-4*k) by linarith [sqrt_nonneg (1-4*k)])]
  have hc : 0 < c := by dsimp [c]; positivity
  have hT : 0 < T := div_pos hu hc
  intro hcont hode
  by_contra! hn
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < y t := by
    by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' ht.1
      (hcont.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (y t) (y 0) from ⟨h, hzero ▸ hu.le⟩)
    exact hn x ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith), hx.2.trans ht.2⟩ he
  have hd (t : ℝ) (ht : t ∈ interior (Icc 0 T)) := by
    rw [interior_Icc] at ht
    exact hode t ht (hpos _ ⟨ht.1.le,ht.2.le⟩)
  have mono := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).deriv]; linarith [sqrt_nonneg ((y t)^2-y t+k)])
  have comp := antitoneOn_of_deriv_nonpos (f := fun t => y t + c*t)
    (convex_Icc 0 T) (hcont.add (continuous_const.mul continuous_id).continuousOn)
    (fun t ht => ((hd t ht).add ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      change deriv (y + fun x => c * id x) t ≤ 0
      rw [((hd t ht).add ((hasDerivAt_id t).const_mul c)).deriv]
      rw [interior_Icc] at ht
      have hle := mono (left_mem_Icc.mpr hT.le) ⟨ht.1.le,ht.2.le⟩ ht.1.le
      rw [hzero] at hle
      have hh := sqrt_le_sqrt (show u^2-u+k ≤ (y t)^2-y t+k by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-u-y t by linarith)])
      dsimp [c]; linarith)
  have endpt := comp (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  have eqn : c*T = u := by dsimp [T]; field_simp
  simp only [mul_zero, add_zero, eqn, hzero] at endpt
  linarith [hpos T (right_mem_Icc.mpr hT.le)]

/-- E05. Integration by parts on the critical orbit. The endpoint term is
exhibited before taking the improper integral. -/
def criticalY (u t : ℝ) := 1/2+(u-1/2)*exp (-2*t)
def criticalZ (u t : ℝ) := -(2*u-1)*exp (-2*t)
def shiftWeight (u t : ℝ) := exp (-2*t)*(criticalY u t + criticalZ u t/4)

theorem separatrix_shift (u m : ℝ) (X V I : ℝ → ℝ)
    (dX : ∀ t ∈ Ici 0, HasDerivAt X (V t) t)
    (endpoint : Tendsto (fun t => shiftWeight u t * X t) atTop (𝓝 0))
    (hbulk : IntegrableOn (fun t => exp (-2*t)*criticalY u t*((m^2-2)*X t+I t)) (Ioi 0))
    (hforce : IntegrableOn (fun t => exp (-2*t)*(criticalY u t*(m^2*X t+I t-V t)
      -criticalZ u t*V t/4)) (Ioi 0)) :
    let J := ∫ t in Ioi (0:ℝ), exp (-2*t)*(criticalY u t*(m^2*X t+I t-V t)-criticalZ u t*V t/4)
    (2*u-1)*(J/2+u*V 0/4) = (2*u-1)*((2*u+1)*X 0/8+u*V 0/4+
      (∫ t in Ioi (0:ℝ), exp (-2*t)*criticalY u t*((m^2-2)*X t+I t))/2) := by
  let bulk := fun t => exp (-2*t)*criticalY u t*((m^2-2)*X t+I t)
  let force := fun t => exp (-2*t)*(criticalY u t*(m^2*X t+I t-V t)-criticalZ u t*V t/4)
  have d (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt (fun s => shiftWeight u s * X s) (bulk t-force t) t := by
    have e := ((hasDerivAt_id t).const_mul (-2)).exp
    have w := e.mul (((e.const_mul (u-1/2)).const_add (1/2)).add ((e.const_mul (-(2*u-1))).div_const 4))
    convert w.mul (dX t ht) using 1 <;> first | rfl | (dsimp [bulk, force, shiftWeight, criticalY, criticalZ]; ring)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' d (hbulk.sub hforce) endpoint
  change (∫ t in Ioi (0:ℝ), bulk t-force t) = _ at h
  rw [integral_sub hbulk hforce] at h
  have endpoint0 : shiftWeight u 0 = (2*u+1)/4 := by simp [shiftWeight, criticalY,criticalZ]; ring
  rw [endpoint0,zero_sub] at h
  change (2*u-1)*((∫ t in Ioi (0:ℝ), force t)/2+u*V 0/4) = _
  change (∫ t in Ioi (0:ℝ), bulk t) - _ = _ at h
  dsimp only [bulk,force] at *
  linear_combination -(2*u-1)/2*h


/-- W is the first variation of Z+2y-1 with matching radius fixed.
Integrating the growing-mode equation selects the future-stable tangent. -/
theorem critical_load_shift (u m : ℝ) (X V I W : ℝ → ℝ)
    (dX : ∀ t ∈ Ici 0, HasDerivAt X (V t) t)
    (critical : ∀ t ∈ Ici 0, HasDerivAt W (2*W t+
      criticalY u t*(m^2*X t+I t-V t)-criticalZ u t*V t/4) t)
    (stable : Tendsto (fun t => exp (-2*t)*W t) atTop (𝓝 0))
    (endpoint : Tendsto (fun t => shiftWeight u t*X t) atTop (𝓝 0))
    (hbulk : IntegrableOn (fun t => exp (-2*t)*criticalY u t*((m^2-2)*X t+I t)) (Ioi 0))
    (hforce : IntegrableOn (fun t => exp (-2*t)*(criticalY u t*(m^2*X t+I t-V t)
      -criticalZ u t*V t/4)) (Ioi 0)) :
    (-(2*u-1))/2*(W 0-u*V 0/2) = (2*u-1)*((2*u+1)*X 0/8+u*V 0/4+
      (∫ t in Ioi (0:ℝ), exp (-2*t)*criticalY u t*((m^2-2)*X t+I t))/2) := by
  have d (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt (fun s => exp (-2*s)*W s)
      (exp (-2*t)*(criticalY u t*(m^2*X t+I t-V t)-criticalZ u t*V t/4)) t := by
    convert (((hasDerivAt_id t).const_mul (-2)).exp).mul (critical t ht) using 1 <;> first | rfl | (dsimp; ring)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' d hforce stable
  simp only [mul_zero,exp_zero,one_mul,zero_sub] at h
  have shift := separatrix_shift u m X V I dX endpoint hbulk hforce
  dsimp only at shift; rw [h] at shift
  linear_combination shift


/-- For u=1, m=0, X=exp(2t), I=2X, both integrands converge. The surviving
future boundary term changes J by one half. -/
theorem shift_endpoint_counterexample :
    let X := fun t : ℝ => exp (2*t)
    let F := fun t => exp (-2*t)*(criticalY 1 t*(2*X t-2*X t)-criticalZ 1 t*(2*X t)/4)
    (∀ t, HasDerivAt X (2*X t) t) ∧ IntegrableOn F (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), F t)=1/4 ∧ (∫ t in Ioi (0:ℝ), F t) ≠ (2*1+1)*X 0/4 ∧
    Tendsto (fun t => shiftWeight 1 t*X t) atTop (𝓝 (1/2)) := by
  dsimp only
  have prod (t : ℝ) : exp (-2*t)*exp (2*t)=1 := by rw [← exp_add]; ring_nf; simp
  have e : (fun t : ℝ => exp (-2*t)*(criticalY 1 t*(2*exp (2*t)-2*exp (2*t))-criticalZ 1 t*(2*exp (2*t))/4)) =
      fun t => (1/2)*exp (-2*t) := by
    funext t; dsimp [criticalZ]; linear_combination exp (-2*t)/2 * prod t
  rw [e,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  have lim : Tendsto (fun t : ℝ => exp (-2*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  refine ⟨fun t => ?_,(integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0).const_mul _,by norm_num,by norm_num,?_⟩
  · convert ((hasDerivAt_id t).const_mul 2).exp using 1 <;> first | rfl | (dsimp; ring)
  · have h := (lim.const_mul (1/4:ℝ)).const_add (1/2)
    apply (show Tendsto (fun t : ℝ => 1/2+1/4*exp (-2*t)) atTop (𝓝 (1/2)) by simpa using h).congr
    intro t; dsimp [shiftWeight,criticalY,criticalZ]
    linear_combination -(1/2+exp (-2*t)/4)*prod t

#print axioms shift_endpoint_counterexample

#print axioms critical_load_shift

#print axioms trace_system
#print axioms inner_collapse
#print axioms separatrix_shift
end DeSitter.M3
