import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Real MeasureTheory Filter
open scoped Topology
namespace DeSitter.M4

/-- μ is the common patch measure, including any bounded positive Jacobian.
The test space supplies arbitrarily narrow nonzero packets. -/
theorem narrow_packets {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (q : Ω → ℝ) (weight : E → Ω → ℝ)
    (V : E → ℝ) {q₀ c D δ : ℝ} (hq : 0 < q₀) (hc : 0 < c)
    (hD : 0 < D) (hδ : 0 < δ)
    (hom : ∀ a f, weight (a • f) = fun x => a^2*weight f x)
    (pack : ∀ ε ∈ Ioc (0:ℝ) δ, ∃ f : E, f ≠ 0 ∧
      ∀ᵐ x ∂μ, weight f x ≠ 0 → q₀ < q x ∧ q x ≤ q₀+2*ε)
    (pos : ∀ f, ∀ᵐ x ∂μ, 0 ≤ weight f x)
    (int₀ : ∀ f, Integrable (weight f) μ)
    (int₁ : ∀ f, Integrable (fun x => weight f x / sqrt (log (q x/q₀))) μ)
    (reference : ∀ f : E, ‖f‖^2 ≤ D * ∫ x, weight f x ∂μ)
    (lower : ∀ f, c*(∫ x, weight f x / sqrt (log (q x/q₀)) ∂μ) ≤ V f) :
    (∀ ε ∈ Ioc (0:ℝ) δ, ∃ f : E, ‖f‖ = 1 ∧
        c/(D*sqrt (2/q₀))/sqrt ε ≤ V f) ∧
    ¬ ∃ K : ℝ, ∀ f : E, V f ≤ K*‖f‖^2 := by
  have witness (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) δ) :
      ∃ f : E, ‖f‖ = 1 ∧ c/(D*sqrt (2/q₀))/sqrt ε ≤ V f := by
    obtain ⟨g,hg,hs⟩ := pack ε hε
    let f := ‖g‖⁻¹ • g
    have unit : ‖f‖ = 1 := by simp [f,norm_smul,hg]
    let L := sqrt (2/q₀)*sqrt ε
    have hε₀ := hε.1
    have hL : 0 < L := mul_pos (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr hε.1)
    have cmp : ∀ᵐ x ∂μ, weight f x ≤ L*(weight f x/sqrt (log (q x/q₀))) := by
      filter_upwards [hs,pos f] with x hsx hp
      by_cases hz : weight f x = 0
      · simp [hz]
      have hx := hsx (fun hh => hz (by simp [f,hom,hh]))
      have hone : 1 < q x/q₀ := (one_lt_div hq).mpr hx.1
      have hlog := log_le_sub_one_of_pos (lt_trans zero_lt_one hone)
      have hroot : sqrt (log (q x/q₀)) ≤ L := by
        dsimp [L]
        rw [← sqrt_mul (by positivity : 0 ≤ 2/q₀)]
        apply sqrt_le_sqrt
        apply hlog.trans
        rw [div_sub_one hq.ne']
        field_simp
        linarith [hx.2]
      calc
        _ = sqrt (log (q x/q₀))*(weight f x/sqrt (log (q x/q₀))) := by
          field_simp [ne_of_gt (sqrt_pos.mpr (log_pos hone))]
        _ ≤ _ := mul_le_mul_of_nonneg_right hroot (div_nonneg hp (sqrt_nonneg _))
    have hi := integral_mono_ae (int₀ f) ((int₁ f).const_mul L) cmp
    rw [integral_const_mul] at hi
    have hr := reference f
    rw [unit,one_pow] at hr
    refine ⟨f,unit,?_⟩
    apply le_trans _ (lower f)
    rw [div_div,div_le_iff₀ (by positivity : 0 < D*sqrt (2/q₀)*sqrt ε)]
    calc
      c = c*1 := by ring
      _ ≤ c*(D*(L*(∫ x, weight f x / sqrt (log (q x/q₀)) ∂μ))) :=
        mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hi hD.le)) hc.le
      _ = _ := by dsimp [L]; ring
  refine ⟨witness,?_⟩
  rintro ⟨K,hK⟩
  let C := c/(D*sqrt (2/q₀))
  have hC : 0 < C := by dsimp [C]; positivity
  let a := min (sqrt δ) (C/(|K|+1))
  have ha : 0 < a := lt_min (sqrt_pos.mpr hδ) (div_pos hC (by positivity))
  have hsq : a^2 ≤ δ := (sq_le_sq₀ ha.le (sqrt_nonneg _)).mpr (min_le_left _ _) |>.trans_eq (sq_sqrt hδ.le)
  obtain ⟨f,hf,hv⟩ := witness (a^2) ⟨sq_pos_of_pos ha,hsq⟩
  rw [sqrt_sq ha.le] at hv
  have h := hK f
  rw [hf,one_pow,mul_one] at h
  have hsmall := (le_div_iff₀ (by positivity : 0 < |K|+1)).mp (show a ≤ C/(|K|+1) from min_le_right _ _)
  have := (div_le_iff₀ ha).mp (hv.trans h)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) ha.le]

/-- On the log-coordinate patch x=log(q/q*) in (0,1), constant test
functions sample the full singular density. Their two norms are equivalent. -/
theorem constant_test_space (v : ℝ) :
    (∫ x in (0:ℝ)..1, v^2/sqrt x) = 2*v^2 ∧
    (∫ _ in (0:ℝ)..1, v^2) = v^2 := by
  constructor
  · have hf : (∫ x in (0:ℝ)..1, v^2/sqrt x) =
        v^2 * ∫ x in (0:ℝ)..1, x^(-(1/2):ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      change v^2/sqrt x = v^2*x^(-(1/2):ℝ)
      rw [Real.rpow_neg hx.1,sqrt_eq_rpow,div_eq_mul_inv]
    rw [hf,integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  · simp

#print axioms constant_test_space
#print axioms narrow_packets
end DeSitter.M4
