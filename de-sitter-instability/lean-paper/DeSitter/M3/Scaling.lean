import DeSitter.M3.JointClock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- Comparability with exp(-a T), with T = log(1/epsilon). -/
def PowerWindow (u : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ l h : ℝ, 0<l ∧ 0<h ∧ ∀ᶠ t in atTop, l*exp (-a*t) ≤ u t ∧ u t ≤ h*exp (-a*t)

private lemma window_limits {u : ℝ → ℝ} {a : ℝ} (ha : 0<a) (h : PowerWindow u a) :
    (∀ᶠ t in atTop, 0<u t) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun t => log (u t)/t) atTop (𝓝 (-a)) := by
  obtain ⟨l,r,hl,hr,H⟩ := h
  have hp := H.mono fun t ht => (mul_pos hl (exp_pos _)).trans_le ht.1
  have decay : Tendsto (fun t : ℝ => exp (-a*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have aux (k : ℝ) := (tendsto_id.const_div_atTop (log k)).sub_const a
  refine ⟨hp,squeeze_zero' (hp.mono fun _ ht => ht.le) (H.mono fun _ ht => ht.2) (by simpa using decay.const_mul r),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using aux l) (by simpa using aux r)
  · filter_upwards [H,hp,eventually_gt_atTop (0:ℝ)] with t ht hp ht0
    have e := Real.log_le_log (mul_pos hl (exp_pos _)) ht.1
    rw [log_mul hl.ne' (exp_pos _).ne',log_exp] at e
    apply (le_div_iff₀ ht0).mpr
    field_simp [ht0.ne'] at *; nlinarith
  · filter_upwards [H,hp,eventually_gt_atTop (0:ℝ)] with t ht hp ht0
    have e := Real.log_le_log hp ht.2
    rw [log_mul hr.ne' (exp_pos _).ne',log_exp] at e
    apply (div_le_iff₀ ht0).mpr
    field_simp [ht0.ne'] at *; nlinarith

/-- A bounded travel-integral error vanishes on division by T. -/
private lemma clock_rate {I model : ℝ → ℝ} {K q : ℝ}
    (bound : ∀ᶠ t in atTop, |I t-model t| ≤ K)
    (lim : Tendsto (fun t => model t/t) atTop (𝓝 q)) :
    Tendsto (fun t => I t/t) atTop (𝓝 q) := by
  have d : Tendsto (fun t => (I t-model t)/t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_id.const_div_atTop K)
    filter_upwards [bound,eventually_gt_atTop (0:ℝ)] with t ht ht0
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht0]; exact div_le_div_of_nonneg_right ht ht0.le
  convert d.add lim using 1 <;> first | (funext t; ring) | (simp only [zero_add])

/-- G11. At threshold f(x) = alpha beta p(x)/gap, p(x)=r_cross^(-n).
The wall factor after emission is the square root of the perturbed lapse.
The result is for the actual two travel integrals on the fixed branch. -/
theorem threshold_clocks {f p : ℝ → ℝ} {L c a b : ℝ} (hL : 0<L) (hc : 0<c)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 L)) (zero : f 0=0) (df : HasDerivAt f c 0)
    (static : ∀ x ∈ Ioc 0 L, 0<f x)
    (ps : ContDiffOn ℝ 1 p (Icc 0 L)) (pp : ∀ x ∈ Icc 0 L, 0<p x)
    (α β x gap : ℝ → ℝ) (ha : 0<a) (hb : 0<b) (hα : PowerWindow α a) (hβ : PowerWindow β b)
    {g : ℝ} (gpos : 0<g) (glim : Tendsto gap atTop (𝓝 g))
    (inside : ∀ᶠ t in atTop, x t ∈ Ioc 0 L)
    (gate : ∀ᶠ t in atTop, f (x t)=α t*β t*p (x t)/gap t) :
    Tendsto (fun t => travel f (sqrt (f L)) L (x t)/t) atTop
      (𝓝 (2*sqrt (f L)/c*(a+b))) ∧
    Tendsto (fun t => travel (fun u => f u+β t*p u) (sqrt (f L+β t*p L)) L (x t)/t)
      atTop (𝓝 (2*sqrt (f L)/c*b)) := by
  obtain ⟨ap,al,ar⟩ := window_limits ha hα
  obtain ⟨bp,bl,br⟩ := window_limits hb hβ
  obtain ⟨m,_,hm,low⟩ := horizon_bounds hL hc smooth zero df static
  obtain ⟨u,_,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) ps.continuousOn
  have gp := glim.eventually (eventually_gt_nhds gpos)
  have xlim : Tendsto x atTop (𝓝 0) := by
    apply squeeze_zero' (inside.mono fun t ht => ht.1.le) (g := fun t => α t*β t*p u/gap t/m)
    · filter_upwards [inside,gate,ap,bp,gp] with t ht eq pa pb pg
      apply (le_div_iff₀ hm).mpr
      rw [mul_comm]; apply (low _ ht).1.trans; rw [eq]
      gcongr; exact hi ⟨ht.1.le,ht.2⟩
    · simpa using (((al.mul bl).mul_const (p u)).div glim gpos.ne').div_const m
  have xin : Tendsto x atTop (𝓝[Icc 0 L] 0) := tendsto_nhdsWithin_iff.mpr ⟨xlim,inside.mono fun _ ht => ⟨ht.1.le,ht.2⟩⟩
  have px := (ps.continuousOn 0 (left_mem_Icc.mpr hL.le)).tendsto.comp xin
  have sl := (hasDerivAt_iff_tendsto_slope_left_right.mp df).2.comp
    (tendsto_nhdsWithin_iff.mpr ⟨xlim,inside.mono fun _ ht => ht.1⟩)
  have slopeLim : Tendsto (fun t => f (x t)/x t) atTop (𝓝 c) := by simpa [Function.comp_def,slope_fun_def_field,zero] using sl
  let H := fun t => p (x t)/gap t/(f (x t)/x t)
  have hH : Tendsto H atTop (𝓝 (p 0/g/c)) := (px.div glim gpos.ne').div slopeLim hc.ne'
  have hp0 := pp 0 (left_mem_Icc.mpr hL.le)
  have h0 := div_pos (div_pos hp0 gpos) hc
  have fac : ∀ᶠ t in atTop, x t = α t*β t*H t := by
    filter_upwards [inside,gate,gp] with t ht eq pg
    dsimp [H]; field_simp [ht.1.ne',(static _ ht).ne',pg.ne']
    linear_combination (eq_div_iff pg.ne').mp eq
  have xrate : Tendsto (fun t => log (x t)/t) atTop (𝓝 (-(a+b))) := by
    have lim := (ar.add br).add ((hH.log h0.ne').mul tendsto_inv_atTop_zero)
    convert lim.congr' (f₂ := fun t => log (x t)/t) ?_ using 2
    · ring
    · filter_upwards [fac,ap,bp,hH.eventually (eventually_gt_nhds h0)] with t eq pa pb ph
      rw [eq,log_mul (mul_pos pa pb).ne' ph.ne',log_mul pa.ne' pb.ne']; ring
  obtain ⟨K,err⟩ := uniform_clock_error hL hc smooth zero df static ps pp
  have coeff (d : ℝ → ℝ) (v : ℝ) (dl : Tendsto d atTop (𝓝 0)) (dp : ∀ᶠ t in atTop, 0≤d t)
      (rl : Tendsto (fun t => log (c*x t+d t*p 0)/t) atTop (𝓝 (-v))) :
      Tendsto (fun t => (∫ u in x t..L,(f u+d t*p u)⁻¹)/t) atTop (𝓝 (v/c)) := by
    apply clock_rate (model := fun t => (log (c*L+d t*p 0)-log (c*x t+d t*p 0))/c)
      ((dp.and inside).mono fun t ht => err (d t) ht.1 (x t) ht.2)
    have up := (((dl.mul_const (p 0)).const_add (c*L)).log (by simpa using (mul_pos hc hL).ne')).mul tendsto_inv_atTop_zero
    convert (up.sub rl).div_const c using 1 <;> first | (funext t; ring) | (simp only [mul_zero, zero_sub,neg_neg])
  have ref := coeff (fun _ => 0) (a+b) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) (by
    have h := xrate.add (tendsto_id.const_div_atTop (log c))
    convert h.congr' (f₂ := fun t => log (c*x t+0*p 0)/t) ?_ using 2
    · ring
    · filter_upwards [inside] with t ht
      rw [zero_mul,add_zero,log_mul hc.ne' ht.1.ne']; (try dsimp); ring)
  have lived := coeff β b bl (bp.mono fun _ h => h.le) (by
    have dh := (((al.mul hH).const_mul c).add_const (p 0))
    have hh := (dh.log (by simpa using hp0.ne')).mul tendsto_inv_atTop_zero
    convert (br.add hh).congr' (f₂ := fun t => log (c*x t+β t*p 0)/t) ?_ using 2
    · ring
    · filter_upwards [fac,bp, dh.eventually (eventually_gt_nhds (by simpa using hp0))] with t eq pb ph
      rw [eq,show c*(α t*β t*H t)+β t*p 0=β t*(c*(α t*H t)+p 0) by ring,log_mul pb.ne' ph.ne']
      ring)
  constructor
  · convert ref.const_mul (2*sqrt (f L)) using 1 <;> first | (funext t; simp [travel]; ring) | ring
  · have wall := (((bl.mul_const (p L)).const_add (f L)).sqrt).const_mul 2
    convert wall.mul lived using 1 <;> first | (funext t; dsimp [travel]; ring) | (simp; ring)


/-- Fixed-radius shell geometry, with inward coordinate x=R-r. -/
theorem shell_threshold_clocks {f : ℝ → ℝ} {R L c a b : ℝ} (n : ℕ) (hL : 0<L) (hR : L<R) (hc : 0<c)
    (smooth : ContDiffOn ℝ 2 f (Icc 0 L)) (zero : f 0=0) (df : HasDerivAt f c 0)
    (static : ∀ x ∈ Ioc 0 L, 0<f x)
    (α β x gap : ℝ → ℝ) (ha : 0<a) (hb : 0<b) (hα : PowerWindow α a) (hβ : PowerWindow β b)
    {g : ℝ} (gpos : 0<g) (glim : Tendsto gap atTop (𝓝 g))
    (inside : ∀ᶠ t in atTop, x t ∈ Ioc 0 L)
    (gate : ∀ᶠ t in atTop, f (x t)=α t*β t/((R-x t)^n*gap t)) :
    Tendsto (fun t => travel f (sqrt (f L)) L (x t)/t) atTop
      (𝓝 (2*sqrt (f L)/c*(a+b))) ∧
    Tendsto (fun t => travel (fun u => f u+β t/(R-u)^n) (sqrt (f L+β t/(R-L)^n)) L (x t)/t)
      atTop (𝓝 (2*sqrt (f L)/c*b)) := by
  let p := fun u => ((R-u)^n)⁻¹
  have pp (x : ℝ) (hx : x ∈ Icc 0 L) : 0<p x := inv_pos.mpr (pow_pos (sub_pos.mpr (hx.2.trans_lt hR)) _)
  have ps : ContDiffOn ℝ 1 p (Icc 0 L) :=
    ((contDiffOn_const.sub contDiffOn_id).pow n).inv (fun x hx => (pow_pos (sub_pos.mpr (hx.2.trans_lt hR)) n).ne')
  have h := threshold_clocks hL hc smooth zero df static ps pp α β x gap ha hb hα hβ gpos glim inside
    (gate.mono fun t ht => by rw [ht]; dsimp [p]; ring)
  simpa only [div_eq_mul_inv,p] using h

#print axioms shell_threshold_clocks

#print axioms threshold_clocks
end DeSitter.M3
