import DeSitter.M2.HalfFourier
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Complex
open scoped ComplexConjugate Topology
namespace DeSitter.M2
noncomputable section

def switchAmplitude (χ : ℝ → ℝ) (ν : ℝ) : ℂ := ∫ t, phase ν t * χ t

/-- The stationary two-time pairing, with dω spectral normalization. -/
def windowRate (χ : ℝ → ℝ) (S : ℝ → ℂ) (Ω : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, ((χ p.1 * χ p.2 : ℝ) : ℂ) * phase Ω (p.1-p.2) *
    (∫ ω, S ω * phase (-ω) (p.1-p.2))

private lemma phases (Ω ω t u : ℝ) :
    phase Ω (t-u)*phase (-ω) (t-u) = phase (Ω-ω) t*conj (phase (Ω-ω) u) := by
  simp only [phase,← Complex.exp_conj,← Complex.exp_add,map_mul,map_neg,
    Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private def joint (χ : ℝ → ℝ) (S : ℝ → ℂ) (Ω : ℝ) (p : ℝ×ℝ) (ω : ℝ) :=
  (((χ p.1*χ p.2 : ℝ):ℂ)*S ω)*(phase Ω (p.1-p.2)*phase (-ω) (p.1-p.2))

private lemma joint_integrable (χ : ℝ → ℝ) (hχ : Integrable χ) (S : ℝ → ℂ)
    (hS : Integrable S) (Ω : ℝ) :
    Integrable (Function.uncurry (joint χ S Ω)) (volume.prod volume) := by
  have base := (Complex.ofRealCLM.integrable_comp (hχ.mul_prod hχ)).mul_prod hS
  apply base.mul_bdd (show Continuous (fun x : (ℝ×ℝ)×ℝ =>
      phase Ω (x.1.1-x.1.2)*phase (-x.2) (x.1.1-x.1.2)) by unfold phase; fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun x => (show ‖phase Ω (x.1.1-x.1.2)*phase (-x.2) (x.1.1-x.1.2)‖ ≤ 1 by simp)

theorem window_convolution (χ : ℝ → ℝ) (hχ : Integrable χ) (S : ℝ → ℂ)
    (hS : Integrable S) (Ω : ℝ) :
    windowRate χ S Ω = ∫ ω, S ω * (‖switchAmplitude χ (Ω-ω)‖^2 : ℝ) := by
  let F := joint χ S Ω
  calc
    _ = ∫ p : ℝ×ℝ, ∫ ω, F p ω := by
      unfold windowRate
      apply integral_congr_ae
      filter_upwards with p
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [F,joint]; ring
    _ = ∫ ω, ∫ p : ℝ × ℝ, F p ω := integral_integral_swap (joint_integrable χ hχ S hS Ω)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      let f (x : ℝ) := phase (Ω-ω) x * χ x
      have eq (p : ℝ×ℝ) : F p ω = S ω * (f p.1*conj (f p.2)) := by
        simp only [F,joint,phases,f,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
        ring
      simp_rw [eq]
      rw [integral_const_mul]
      change S ω*(∫ a : ℝ×ℝ, f a.1*conj (f a.2) ∂(volume.prod volume)) = _
      rw [integral_prod_mul (μ := volume) (ν := volume) f (fun t => conj (f t))]
      change S ω*((∫ t, f t)*(∫ t, conj (f t))) = _
      rw [integral_conj,Complex.mul_conj,Complex.sq_norm]
      rfl

theorem matched_window_subtraction (χ : ℝ → ℝ) (hχ : Integrable χ)
    (S R : ℝ → ℂ) (hS : Integrable S) (hR : Integrable R) (Ω : ℝ) :
    windowRate χ S Ω - windowRate χ R Ω =
      ∫ ω, (S ω-R ω) * (‖switchAmplitude χ (Ω-ω)‖^2 : ℝ) := by
  rw [← window_convolution χ hχ (fun ω => S ω-R ω) (hS.sub hR) Ω]
  unfold windowRate
  let W (p : ℝ×ℝ) := ((χ p.1*χ p.2:ℝ):ℂ)*phase Ω (p.1-p.2)
  have hi (T : ℝ → ℂ) (hT : Integrable T) :
      Integrable (fun p => W p*(∫ ω, T ω*phase (-ω) (p.1-p.2))) := by
    apply (joint_integrable χ hχ T hT Ω).integral_prod_left.congr
    filter_upwards with p
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    dsimp [joint,W]; ring
  rw [← integral_sub (hi S hS) (hi R hR)]
  apply integral_congr_ae
  filter_upwards with p
  change W p*_ - W p*_ = W p*_
  rw [← mul_sub]
  congr 1
  have it (T : ℝ → ℂ) (ht : Integrable T) : Integrable (fun ω => T ω*phase (-ω) (p.1-p.2)) :=
    ht.mul_bdd (show Continuous (fun ω => phase (-ω) (p.1-p.2)) by unfold phase; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun ω => (norm_phase _ _).le)
  rw [← integral_sub (it S hS) (it R hR)]
  apply integral_congr_ae
  filter_upwards with ω
  ring

#print axioms window_convolution
#print axioms matched_window_subtraction
end
end DeSitter.M2
