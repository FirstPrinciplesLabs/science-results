import DeSitter.Cond.E14

/-! E14. Measurable multiplication by exp(i c η) acts unitarily and strongly
continuously on the time-domain L² space. This allows the parameter measurability
in the weighted leakage theorem to be proved from the occupation moment. -/
noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped Topology FourierTransform
namespace DeSitter.Cond.E14

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {η : ℝ → ℝ}

def multiplier (η : ℝ → ℝ) (c t : ℝ) : ℂ := Circle.exp (c * η t)

@[simp] theorem multiplier_norm (c t : ℝ) : ‖multiplier η c t‖ = 1 := Circle.norm_coe _

private theorem measurable_multiplier (hη : Measurable η) (c : ℝ) : Measurable (multiplier η c) :=
  (continuous_subtype_val.comp Circle.exp.continuous).measurable.comp (hη.const_mul c)

private theorem continuous_multiplier (t : ℝ) : Continuous (fun c ↦ multiplier η c t) :=
  continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_id.mul_const _))

private def applyPhase (hη : Measurable η) (c : ℝ) (f : Signal H) : Signal H :=
  ((Lp.memLp f).congr_norm
    ((measurable_multiplier hη c).aestronglyMeasurable.smul (Lp.memLp f).aestronglyMeasurable)
    (.of_forall fun x ↦ by simp [norm_smul])).toLp (fun t ↦ multiplier η c t • f t)

private theorem applyPhase_ae (hη : Measurable η) (c : ℝ) (f : Signal H) :
    (fun t ↦ applyPhase hη c f t) =ᵐ[volume] fun t ↦ multiplier η c t • f t :=
  MemLp.coeFn_toLp _

private theorem cancel_phase (hη : Measurable η) (c : ℝ) (f : Signal H) :
    applyPhase hη (-c) (applyPhase hη c f) = f := by
  apply Lp.ext
  filter_upwards [applyPhase_ae hη (-c) (applyPhase hη c f), applyPhase_ae hη c f] with t h k
  rw [h,k,smul_smul]
  simp only [multiplier, neg_mul, Circle.exp_neg, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _),
    one_smul]

/-- Multiplication by the actual exponential phase exp(i c η(t)) on L²(dt;H). -/
def phase (hη : Measurable η) (c : ℝ) : Signal H ≃ₗᵢ[ℂ] Signal H where
  toFun := applyPhase hη c
  invFun := applyPhase hη (-c)
  left_inv := cancel_phase hη c
  right_inv f := by simpa using cancel_phase hη (-c) f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [applyPhase_ae hη c (f+g),applyPhase_ae hη c f,applyPhase_ae hη c g,
      Lp.coeFn_add f g,Lp.coeFn_add (applyPhase hη c f) (applyPhase hη c g)] with t ha hf hg hp hq
    simp only [Pi.add_apply] at hp hq
    rw [ha,hp,smul_add,hq,hf,hg]
  map_smul' k f := by
    apply Lp.ext
    filter_upwards [applyPhase_ae hη c (k • f),applyPhase_ae hη c f,Lp.coeFn_smul k f,
      Lp.coeFn_smul k (applyPhase hη c f)] with t ha hf hp hq
    simp only [Pi.smul_apply] at hp hq
    change applyPhase hη c (k • f) t = (k • applyPhase hη c f) t
    rw [ha,hp,hq,hf,smul_comm]
  norm_map' f := by
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
    filter_upwards [applyPhase_ae hη c f] with t ht
    simp [ht,norm_smul]

theorem phase_ae (hη : Measurable η) (c : ℝ) (f : Signal H) :
    (fun t ↦ phase hη c f t) =ᵐ[volume] fun t ↦ Complex.exp (((c * η t : ℝ) : ℂ) * Complex.I) • f t :=
  applyPhase_ae hη c f

private theorem squared_norm (μ : Measure ℝ) (f : Lp H 2 μ) :
    (∫ t, ‖f t‖^2 ∂μ) = ‖f‖^2 := by
  simp_rw [←inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [L2.inner_def,integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]

/-- Strong continuity in the modulation parameter needs only measurability of η. -/
theorem continuous_phase_apply (hη : Measurable η) (f : Signal H) :
    Continuous (fun c : ℝ ↦ phase hη c f) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  let g (c t : ℝ) := ‖multiplier η c t - multiplier η a t‖^2 * ‖f t‖^2
  have hlim : Tendsto (fun c ↦ ∫ t, g c t) (𝓝 a) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ 4 * ‖f t‖^2)
    · exact .of_forall fun c ↦ (((measurable_multiplier hη c).sub
        (measurable_multiplier hη a)).norm.pow_const 2).aestronglyMeasurable.mul
        ((Lp.memLp f).aestronglyMeasurable.norm.pow 2)
    · apply Eventually.of_forall
      intro c
      apply ae_of_all
      intro t
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g c t by dsimp [g]; positivity)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := norm_sub_le (multiplier η c t) (multiplier η a t)
      simp only [multiplier_norm] at h
      nlinarith [norm_nonneg (multiplier η c t - multiplier η a t)]
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
        (Lp.memLp f)).const_mul 4
    · refine .of_forall fun t ↦ ?_
      simpa [g] using ((((continuous_multiplier (η := η) t).continuousAt.tendsto
        (x := a)).sub_const (multiplier η a t)).norm.pow 2).mul_const (‖f t‖^2)
  have heq c : (∫ t, g c t) = ‖phase hη c f - phase hη a f‖^2 := by
    rw [← squared_norm]
    apply integral_congr_ae
    filter_upwards [applyPhase_ae hη c f,applyPhase_ae hη a f,
      Lp.coeFn_sub (phase hη c f) (phase hη a f)] with t hc ha hd
    change phase hη c f t = _ at hc
    change phase hη a f t = _ at ha
    simp only [Pi.sub_apply] at hd
    rw [hd,hc,ha,←sub_smul,norm_smul,mul_pow]
  simpa [Function.comp_def,heq,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hlim

/-- Restricting the L² measure to a frequency band is a continuous linear map.
Its squared norm is the band energy used in the leakage condition. -/
theorem continuous_band (s : Set ℝ) :
    Continuous (band (H := H) s) := by
  let R : Signal H →L[ℝ] Lp H 2 (volume.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := s)))
  have eq (v : Signal H) : band s v = ‖R v‖^2 := by
    rw [← squared_norm]
    apply integral_congr_ae
    have h : (R v : ℝ → H) =ᵐ[volume.restrict s] v :=
      Lp.coeFn_LpToLpOfMeasureLeSMul _ _ v
    filter_upwards [h] with t ht using by rw [ht]
  rw [show band (H := H) s = fun v ↦ ‖R v‖^2 from funext eq]
  fun_prop

variable [CompleteSpace H]

private theorem continuous_modulated_wave (hη : Measurable η) (a k : ℝ → ℝ)
    (ha : Continuous a) (hk : Continuous k) (ε : ℝ) (d b : Signal H) :
    Continuous (fun y ↦ wave (phase hη (a y)) ε (k y) d b) := by
  unfold wave
  simp only [map_add, map_smul]
  apply (Lp.fourierTransformₗᵢ ℝ H).continuous.comp
  exact ((continuous_const (y := (ε : ℂ))).smul ((continuous_phase_apply hη d).comp ha)).add
    ((Complex.continuous_ofReal.comp hk).smul ((continuous_phase_apply hη b).comp ha))

/-- Physical phase specialization. The two scaled wrong-half-line leakage limits
are supplied for the indicated Fourier derivative amplitudes. The scalar
occupation moment alone suffices for their parameter measurability. -/
theorem concrete_weighted_positive_frequency (hη : Measurable η)
    (d b : Signal H) (N : ℝ → ℝ) (hN : ∀ y ∈ Ioi (0:ℝ), 0 ≤ N y)
    (hmom : IntegrableOn (fun y : ℝ ↦ (y+y^3)*N y) (Ioi 0))
    (hplus : ∀ y > 0, Tendsto (fun ε ↦ band (Iic 0) (wave (phase hη (y/ε)) ε y d b))
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (hminus : ∀ y > 0, Tendsto (fun ε ↦ band (Ioi 0) (wave (phase hη (-y/ε)) ε (-y) d b))
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ y in Ioi (0:ℝ), y*N y*
      (band (Ioi 0) (wave (phase hη (y/ε)) ε y d b) +
       band (Ioi 0) (wave (phase hη (-y/ε)) ε (-y) d b)))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in Ioi (0:ℝ), y^3*N y*‖b‖^2)) := by
  apply weighted_positive_frequency d b (fun ε y ↦ phase hη (y/ε)) (fun ε y ↦ phase hη (-y/ε))
    N hN hmom hplus hminus
  intro ε _
  have hm : AEStronglyMeasurable (fun y ↦ y * N y) (volume.restrict (Ioi 0)) := by
    have hdiv : Continuous (fun y : ℝ ↦ (1 + y^2)⁻¹) := by
      apply Continuous.inv₀ (by fun_prop : Continuous (fun y : ℝ ↦ 1 + y^2))
      intro y
      positivity
    refine (hmom.aestronglyMeasurable.mul hdiv.aestronglyMeasurable).congr (.of_forall fun y ↦ ?_)
    change ((y + y^3) * N y) / (1+y^2) = y*N y
    apply (div_eq_iff (by positivity : 1+y^2 ≠ 0)).mpr
    ring
  refine hm.mul (?_ : Continuous _).aestronglyMeasurable
  exact ((continuous_band _).comp (continuous_modulated_wave hη (fun y ↦ y/ε) id
    (continuous_id.div_const _) continuous_id ε d b)).add
    ((continuous_band _).comp (continuous_modulated_wave hη (fun y ↦ -y/ε) Neg.neg
      (continuous_neg.div_const _) continuous_neg ε d b))

#print axioms phase_ae
#print axioms continuous_phase_apply
#print axioms continuous_band
#print axioms concrete_weighted_positive_frequency
end DeSitter.Cond.E14
