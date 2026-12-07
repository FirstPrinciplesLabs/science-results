import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory Filter Set FourierTransform SchwartzMap
open scoped Topology ComplexConjugate FourierTransform SchwartzMap
namespace DeSitter.Cond.E17
noncomputable section

abbrev L (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure ℝ)
def embed := Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)
private def bar := Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
private def reflect := Lp.compMeasurePreservingₗᵢ ℝ (E := ℂ) (p := 2)
  (fun x : ℝ => -x) (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma reality (χ : L ℝ) : reflect (𝓕 (embed χ)) = bar (𝓕 (embed χ)) := by
  apply (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun c => reflect (𝓕 (embed c)) = bar (𝓕 (embed c))) χ
  · apply isClosed_eq
    · exact reflect.continuous.comp ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp embed.continuous)
    · exact bar.continuous.comp ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp embed.continuous)
  intro s
  let f := s.postcompCLM Complex.ofRealCLM
  have eq : embed (s.toLp 2) = f.toLp 2 := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (s.toLp 2), s.coeFn_toLp 2,
      f.coeFn_toLp 2] with x h h₁ h₂
    change (embed (s.toLp 2 volume)) x = Complex.ofRealCLM ((s.toLp 2 volume) x) at h
    exact h.trans ((congrArg Complex.ofRealCLM h₁).trans h₂.symm)
  change reflect (𝓕 (embed (s.toLp 2))) = bar (𝓕 (embed (s.toLp 2)))
  rw [eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  let mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  let g := (𝓕 f).toLp 2 (volume : Measure ℝ)
  have ha : ∀ᵐ x : ℝ, g x = (𝓕 f) x := (𝓕 f).coeFn_toLp 2 volume
  have ha' : ∀ᵐ x : ℝ, g (-x) = (𝓕 f) (-x) := mp.quasiMeasurePreserving.ae
    (p := fun z => g z = (𝓕 f) z) ha
  filter_upwards [Lp.coeFn_compMeasurePreserving g mp,
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g,ha,ha'] with x h₁ h₂ h₃ h₄
  change (reflect g) x = g (-x) at h₁
  change (bar g) x = conj (g x) at h₂
  change (reflect g) x = (bar g) x
  rw [h₁,h₂,h₃,h₄]
  change 𝓕 (f : ℝ → ℂ) (-x) = conj (𝓕 (f : ℝ → ℂ) x)
  rw [Real.fourier_eq',Real.fourier_eq',←integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp [f,SchwartzMap.postcompCLM_apply,
    Complex.conj_ofReal,←Complex.exp_conj,smul_eq_mul]
  left
  congr 1
  have two : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [two]

private lemma energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : L V) : (∫ x : ℝ, ‖v x‖^2) = ‖v‖^2 := by
  simp_rw [←inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [L2.inner_def,integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]

/-- A normalized positive-clock shift is isometric for every negative
transfer. The representation is given in L², with its joint measurability
encoded by the L² lifts. The real-valued switch may be any L² function. -/
theorem gram_calibration {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (χ : L ℝ) (hχ : χ ≠ 0) (v : ℝ → H) (S : L H)
    (hS : ∀ᵐ x : ℝ, S x = (𝓕 (embed χ)) x • v x)
    (hv : ∀ x < 0, ‖v x‖ = 1) :
    0 < ‖embed χ‖^2/2 ∧ ‖embed χ‖^2/2 ≤ ∫ t : ℝ, ‖(𝓕⁻ S) t‖^2 := by
  let A := 𝓕 (embed χ)
  have hA : ∀ᵐ x : ℝ, ‖A (-x)‖ = ‖A x‖ := by
    let mp := Measure.measurePreserving_neg (volume : Measure ℝ)
    filter_upwards [Lp.coeFn_compMeasurePreserving A mp,Complex.conjCLE.toContinuousLinearMap.coeFn_compLp A] with x hr hc
    change (reflect A) x = A (-x) at hr
    change (bar A) x = conj (A x) at hc
    rw [←hr,show reflect A = bar A from reality χ,hc,Complex.norm_conj]
  have nz : embed χ ≠ 0 := by
    intro e
    apply hχ
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp χ,Lp.coeFn_zero (α := ℝ) (E := ℝ) (p := 2) (μ := volume),
      Lp.coeFn_zero (α := ℝ) (E := ℂ) (p := 2) (μ := volume)] with x he hz hz'
    change (embed χ) x = (χ x : ℂ) at he
    rw [e,hz'] at he
    simpa [hz] using (Complex.ofReal_eq_zero.mp he.symm)
  refine ⟨by positivity, ?_⟩
  have hi (f : L ℂ) := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  have halves : (∫ x in Ioi (0:ℝ), ‖A x‖^2) = ∫ x in Iic (0:ℝ), ‖A x‖^2 := by
    have h := integral_comp_neg_Ioi 0 (fun x : ℝ => ‖A x‖^2)
    simp only [neg_zero] at h
    rw [←h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hA] with x hx using congrArg (·^2) hx.symm
  have sum := integral_add_compl (f := fun x : ℝ => ‖A x‖^2) (s := Ioi 0) measurableSet_Ioi (hi A)
  rw [compl_Ioi,halves,energy,show ‖A‖ = ‖embed χ‖ from Lp.norm_fourier_eq _] at sum
  have eq : (∫ x in Iio (0:ℝ), ‖A x‖^2) = ∫ x in Iio (0:ℝ), ‖S x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hS,ae_restrict_mem (μ := volume) (measurableSet_Iio (a := (0:ℝ)))] with x hs hx
    simp [hs,hv x hx,A,norm_smul]
  rw [integral_Iic_eq_integral_Iio,eq] at sum
  have le := setIntegral_le_integral (s := Iio (0:ℝ))
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp S).aestronglyMeasurable).1 (Lp.memLp S))
    (ae_of_all _ fun x => sq_nonneg ‖S x‖)
  rw [energy] at le ⊢
  change _ ≤ ‖(Lp.fourierTransformₗᵢ ℝ H).symm S‖^2
  rw [LinearIsometryEquiv.norm_map]
  linarith

/-- Physical representation by a normalized half-line wavefunction, extended
by zero to negative clock energies. The negative-transfer norm follows
by translation invariance of Lebesgue measure. -/
theorem half_line_calibration (χ : L ℝ) (hχ : χ ≠ 0)
    (f : L ℂ) (hn : ‖f‖ = 1) (hsupp : ∀ᵐ q : ℝ, q < 0 → f q = 0)
    (v : ℝ → L ℂ) (hshift : ∀ ν, ∀ᵐ q : ℝ,
      v ν q = if q < 0 then 0 else f (q+ν))
    (S : L (L ℂ)) (hS : ∀ᵐ ν : ℝ, S ν = (𝓕 (embed χ)) ν • v ν) :
    0 < ‖χ‖^2/2 ∧ ‖χ‖^2/2 ≤ ∫ t : ℝ, ‖(𝓕⁻ S) t‖^2 := by
  have he : ‖embed χ‖ = ‖χ‖ := by
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
    filter_upwards [Complex.ofRealCLM.coeFn_compLp χ] with x hx
    change (embed χ) x = (χ x:ℂ) at hx
    rw [hx,Complex.norm_real]
  rw [←he]
  apply gram_calibration χ hχ v S hS
  intro ν hν
  have eq : (∫ q : ℝ, ‖v ν q‖^2) = ∫ q : ℝ, ‖f (q+ν)‖^2 := by
    apply integral_congr_ae
    filter_upwards [hshift ν,(measurePreserving_add_right (volume : Measure ℝ) ν).quasiMeasurePreserving.ae hsupp] with q hx hq
    rw [hx]
    by_cases h : q < 0
    · simp [h,hq (by linarith : q+ν < 0)]
    · simp [h]
  rw [integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun q : ℝ => ‖f q‖^2),energy,energy,hn] at eq
  nlinarith [norm_nonneg (v ν)]

/-- When the protocol family contains these translates and the bounded
weight tends to zero in their direction, every positive lower bound fails. -/
theorem translated_calibration (K w : ℝ → ℝ) (hK : Integrable K) (hw : Measurable w)
    (B : ℝ) (hb : ∀ t, |w t| ≤ B) (hlim : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun T => ∫ t : ℝ, w t*K (t-T)) atTop (𝓝 0) := by
  have eq (T : ℝ) : (∫ t : ℝ, w t*K (t-T)) = ∫ x : ℝ, w (x+T)*K x := by
    have h := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun t : ℝ => w t*K (t-T)) T
    simpa using h.symm
  simp_rw [eq]
  rw [← integral_zero ℝ ℝ]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => B*|K x|)
  · exact Eventually.of_forall fun T => (hw.comp (measurable_id.add_const T)).aestronglyMeasurable.mul hK.aestronglyMeasurable
  · exact Eventually.of_forall fun T => ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  · exact hK.norm.const_mul _
  · apply ae_of_all
    intro x
    simpa using (hlim.comp (tendsto_atTop_add_const_left atTop x tendsto_id)).mul_const (K x)

/-- Any admissible family containing all the translates violates every
strictly positive proposed lower bound for the weighted calibration. -/
theorem no_uniform_weighted_bound (K w : ℝ → ℝ) (hK : Integrable K)
    (hw : Measurable w) (B : ℝ) (hb : ∀ t, |w t| ≤ B)
    (hlim : Tendsto w atTop (𝓝 0)) (c : ℝ) (hc : 0 < c) :
    ∃ T, (∫ t : ℝ, w t * K (t-T)) < c :=
  ((translated_calibration K w hK hw B hb hlim).eventually_lt_const hc).exists

#print axioms no_uniform_weighted_bound
#print axioms half_line_calibration
#print axioms gram_calibration
#print axioms translated_calibration
end
end DeSitter.Cond.E17
