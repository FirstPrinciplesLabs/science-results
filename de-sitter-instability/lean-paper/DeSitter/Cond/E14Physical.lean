import DeSitter.Cond.E14Phase
import DeSitter.Cond.E14Time
import DeSitter.Cond.E14Fourier

open Filter MeasureTheory Set FourierTransform
open scoped Topology
noncomputable section
namespace DeSitter.Cond.E14

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The one-dimensional H¹ representative and the additional weighted L² input. -/
structure Envelope (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (speed : ℝ → ℝ) where
  h : ℝ → H
  d : ℝ → H
  hL2 : MemLp h 2 volume
  dL2 : MemLp d 2 volume
  ac : ∀ a b, AbsolutelyContinuousOnInterval h a b
  derivative : ∀ᵐ t : ℝ, HasDerivAt h (d t) t
  weightedL2 : MemLp (fun t => (speed t : ℂ) • h t) 2 volume

namespace Envelope
variable {speed : ℝ → ℝ} (e : Envelope H speed)
def signal : Signal H := e.hL2.toLp e.h
def slope : Signal H := e.dL2.toLp e.d
def weighted : Signal H := e.weightedL2.toLp _
private def b : Signal H := Complex.I • e.weighted

omit [CompleteSpace H] in
private lemma weighted_ae : ∀ᵐ t : ℝ, e.b t = ((speed t : ℂ) * Complex.I) • e.h t := by
  filter_upwards [Lp.coeFn_smul Complex.I e.weighted,e.weightedL2.coeFn_toLp] with t hi hw
  change e.weighted t = _ at hw
  change e.b t = Complex.I • e.weighted t at hi
  rw [hi,hw,smul_smul,mul_comm]

private lemma modulated_weak {η : ℝ → ℝ} (hη : Measurable η)
    (heta : ∀ t, HasDerivAt η (speed t) t) (hpos : ∀ t, 0 < speed t) (c : ℝ) :
    WeakDerivative (phase hη c e.signal) (phase hη c (e.slope + (c:ℂ) • e.b)) := by
  obtain ⟨hac,hd⟩ := modulated_AC_derivative e.h e.d η speed c e.ac e.derivative heta hpos
  refine weakDerivative_of_locallyAC _ _ _ ?_ hac ?_
  · filter_upwards [phase_ae hη c e.signal,e.hL2.coeFn_toLp] with t hp hf
    change e.signal t = _ at hf
    rw [hp,hf]
  · filter_upwards [hd,phase_ae hη c (e.slope + (c:ℂ) • e.b),
      Lp.coeFn_add e.slope ((c:ℂ) • e.b),Lp.coeFn_smul (c:ℂ) e.b,
      e.dL2.coeFn_toLp, e.weighted_ae] with t hd hp ha hm hdt hb
    change e.slope t = e.d t at hdt
    simp only [Pi.add_apply] at ha
    simp only [Pi.smul_apply] at hm
    rw [hp,ha,hm,hdt,hb,smul_smul]
    simpa only [Complex.ofReal_mul,mul_assoc] using hd

end Envelope

/-- Actual scaled squared angular-frequency moment of a packet, integrated in
dΩ. The unitary Mathlib Fourier convention uses frequency ν=Ω/(2π). -/
def angularMoment (s : Set ℝ) (ε : ℝ) (f : Signal H) : ℝ :=
  ∫ Ω in s, (ε*Ω)^2 * ‖(𝓕 f) (Ω/(2*Real.pi))‖^2

private lemma change_frequency (s : Set ℝ) (hs : MeasurableSet s)
    (hcone : ∀ x : ℝ, 2*Real.pi*x ∈ s ↔ x ∈ s) (g : ℝ → ℝ) :
    (∫ Ω in s, g Ω) = (2*Real.pi) * ∫ ν in s, g (2*Real.pi*ν) := by
  let a := 2*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have scale := Measure.integral_comp_mul_left (s.indicator g) a
  rw [abs_inv,abs_of_pos ha,smul_eq_mul,integral_indicator hs] at scale
  have hc : (∫ x : ℝ, s.indicator g (a*x)) = ∫ x in s, g (a*x) := by
    rw [←integral_indicator hs]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ s
      · simp [hx,(hcone x).2 hx,a]
      · simp [hx,mt (hcone x).1 hx,a]
  rw [hc] at scale
  change _ = a * _
  rw [scale]
  field_simp

private lemma link {η speed : ℝ → ℝ} (e : Envelope H speed) (hη : Measurable η)
    (heta : ∀ t, HasDerivAt η (speed t) t) (hpos : ∀ t, 0 < speed t)
    (s : Set ℝ) (hs : MeasurableSet s) (hcone : ∀ x : ℝ, 2*Real.pi*x ∈ s ↔ x ∈ s)
    (ε y : ℝ) (hε : ε ≠ 0) :
    angularMoment s ε (phase hη (y/ε) e.signal) =
      2*Real.pi * band s (wave (phase hη (y/ε)) ε y e.slope e.b) := by
  let c := y/ε
  let f := phase hη c e.signal
  let z := phase hη c (e.slope + (c:ℂ) • e.b)
  have hf : ∀ᵐ ν : ℝ, (𝓕 z) ν = (2*Real.pi*Complex.I*(ν:ℂ)) • (𝓕 f) ν :=
    fourier_weak_derivative _ _ (e.modulated_weak hη heta hpos c)
  have alg : wave (phase hη c) ε y e.slope e.b = (ε:ℂ) • 𝓕 z := by
    unfold wave
    change 𝓕 ((phase hη c) _) = (ε:ℂ) • 𝓕 ((phase hη c) _)
    rw [←fourier_smul,←map_smul,smul_add,smul_smul]
    have hcoef : (ε:ℂ)*(c:ℂ) = (y:ℂ) := by exact_mod_cast (show ε*c=y by dsimp [c]; field_simp)
    rw [hcoef]
  rw [angularMoment,change_frequency s hs hcone,band]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae (Lp.coeFn_smul (ε:ℂ) (𝓕 z))] with ν hn hc
  change (ε * (2*Real.pi*ν))^2 * ‖(𝓕 f) ((2*Real.pi*ν)/(2*Real.pi))‖^2 =
    ‖(wave (phase hη c) ε y e.slope e.b) ν‖^2
  rw [alg,hc,Pi.smul_apply,hn,norm_smul,norm_smul]
  rw [mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
  simp only [norm_mul,Complex.norm_two,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,mul_pow,sq_abs]
  ring

/-- Under the two actual wrong-half-line leakage limits, the positive
angular-frequency moment approaches 2π times the third-occupation moment
times ‖η'h‖². The first component is exact at each positive ε: the
two full-line angular moments cancel their derivative cross terms. -/
theorem physical_energy_moment {η speed : ℝ → ℝ} (e : Envelope H speed)
    (heta : ∀ t, HasDerivAt η (speed t) t) (hpos : ∀ t, 0 < speed t)
    (N : ℝ → ℝ) (hN : ∀ y ∈ Ioi (0:ℝ), 0 ≤ N y)
    (hmom : IntegrableOn (fun y : ℝ => (y+y^3)*N y) (Ioi 0))
    (hplus : ∀ y > 0, Tendsto (fun ε => angularMoment (Iic 0) ε (phase
      ((continuous_iff_continuousAt.2 fun t => (heta t).continuousAt).measurable) (y/ε) e.signal))
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (hminus : ∀ y > 0, Tendsto (fun ε => angularMoment (Ioi 0) ε (phase
      ((continuous_iff_continuousAt.2 fun t => (heta t).continuousAt).measurable) (-y/ε) e.signal))
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let P := fun c => phase ((continuous_iff_continuousAt.2 fun t => (heta t).continuousAt).measurable) c e.signal
    (∀ ε > 0, ∀ y : ℝ,
      angularMoment univ ε (P (y/ε)) + angularMoment univ ε (P (-y/ε)) =
        4*Real.pi*(ε^2*‖e.slope‖^2 + y^2*‖e.weighted‖^2)) ∧
    Tendsto (fun ε => ∫ y in Ioi (0:ℝ), y*N y*(angularMoment (Ioi 0) ε (P (y/ε))+
      angularMoment (Ioi 0) ε (P (-y/ε)))) (𝓝[>] (0:ℝ))
      (𝓝 (2*Real.pi * ∫ y in Ioi (0:ℝ), y^3*N y*‖e.weighted‖^2)) := by
  let hη := (continuous_iff_continuousAt.2 fun t => (heta t).continuousAt).measurable
  let P := fun c => phase hη c e.signal
  let a := 2*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : ∀ x : ℝ, a*x ∈ Ioi 0 ↔ x ∈ Ioi 0 := fun x => mul_pos_iff_of_pos_left ha
  have hn : ∀ x : ℝ, a*x ∈ Iic 0 ↔ x ∈ Iic 0 := fun x => by
    change a*x ≤ 0 ↔ x ≤ 0
    simpa using (mul_le_mul_iff_right₀ ha : a*x ≤ a*0 ↔ x ≤ 0)
  have normb : ‖e.b‖ = ‖e.weighted‖ := by simp [Envelope.b,norm_smul]
  have standard (v : Signal H) : band univ v = ‖v‖^2 := by
    simp only [band,Measure.restrict_univ]
    simp_rw [←inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [L2.inner_def,integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  constructor
  · intro ε hε y
    rw [link e hη heta hpos univ MeasurableSet.univ (by simp) ε y hε.ne',
      link e hη heta hpos univ MeasurableSet.univ (by simp) ε (-y) hε.ne',
      standard,standard,←mul_add,paired_parseval,normb]
    ring
  · have conv (s : Set ℝ) (hs : MeasurableSet s) (hc : ∀ x : ℝ, a*x ∈ s ↔ x ∈ s)
        (y : ℝ) (h : Tendsto (fun ε => angularMoment s ε (P (y/ε))) (𝓝[>] (0:ℝ)) (𝓝 0)) :
        Tendsto (fun ε => band s (wave (phase hη (y/ε)) ε y e.slope e.b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have q := h.div_const a
      rw [zero_div] at q
      apply q.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      rw [link e hη heta hpos s hs hc ε y hε.ne']
      exact mul_div_cancel_left₀ _ ha.ne'
    have h := concrete_weighted_positive_frequency hη e.slope e.b N hN hmom
      (fun y hy => conv _ measurableSet_Iic hn y (hplus y hy))
      (fun y hy => conv _ measurableSet_Ioi hp (-y) (hminus y hy))
    have q := h.const_mul a
    simp only [normb] at q
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only [P]
      rw [link e hη heta hpos _ measurableSet_Ioi hp ε y hε.ne',
        link e hη heta hpos _ measurableSet_Ioi hp ε (-y) hε.ne']
      dsimp only [a]; ring

#print axioms physical_energy_moment
end DeSitter.Cond.E14
