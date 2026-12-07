import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- G07. x is distance from the positive edge. The bounded radial Jacobian
and the smooth test are included in F. -/
theorem linear_edge (F n : ℝ → ℝ) {ε B : ℝ} (he : 0<ε)
    (hmeas : AEStronglyMeasurable (fun x => F x*n x) (volume.restrict (Ioc 0 ε)))
    (bound : ∀ x ∈ Ioc 0 ε, |F x*n x| ≤ B*x^(-(1/2):ℝ)) :
    IntervalIntegrable (fun x => F x*n x) volume 0 ε ∧
      |∫ x in (0:ℝ)..ε, F x*n x| ≤ 2*B*sqrt ε := by
  have dom := (intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := ε)
    (by norm_num : -1 < (-(1/2):ℝ)) ).const_mul B
  have integ := (intervalIntegrable_iff_integrableOn_Ioc_of_le he.le).mpr
    (dom.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
      simpa [Real.norm_eq_abs] using bound x hx))
  refine ⟨integ,?_⟩
  rw [intervalIntegral.integral_of_le he.le]
  calc
    |∫ x in Ioc (0:ℝ) ε, F x*n x| ≤ ∫ x in Ioc (0:ℝ) ε, B*x^(-(1/2):ℝ) := norm_integral_le_of_norm_le (f := fun x => F x*n x) dom.1
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by simpa using bound x hx)
    _ = 2*B*sqrt ε := by
      rw [← intervalIntegral.integral_of_le he.le,intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num)),sqrt_eq_rpow]
      norm_num; ring

/-- Compare a power of the actual profile with both constant multiples
of its model power, on any punctured edge interval. -/
private lemma compare_powers (n : ℝ → ℝ) {l u δ ε : ℝ} (hl : 0≤l)
    (hδ : 0<δ) (he : δ≤ε) (hn : ContinuousOn n (Icc δ ε))
    (bounds : ∀ x ∈ Icc δ ε, l*x^(-(1/2):ℝ) ≤ n x ∧ n x ≤ u*x^(-(1/2):ℝ))
    (p : ℕ) :
    l^p*(∫ x in δ..ε, x^((-(1/2):ℝ)*p)) ≤ (∫ x in δ..ε, (n x)^p) ∧
      (∫ x in δ..ε, (n x)^p) ≤ u^p*(∫ x in δ..ε, x^((-(1/2):ℝ)*p)) := by
  have power (c x : ℝ) (hx : 0≤x) : c^p*x^((-(1/2):ℝ)*p) = (c*x^(-(1/2):ℝ))^p := by
    rw [mul_pow,rpow_mul_natCast hx]
  have cont (c : ℝ) : ContinuousOn (fun x : ℝ => c^p*x^((-(1/2):ℝ)*p)) (Icc δ ε) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (hδ.trans_le hx.1)))
  have ii (c : ℝ) := (cont c).intervalIntegrable_of_Icc (μ := volume) he
  have ni := (hn.pow p).intervalIntegrable_of_Icc (μ := volume) he
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on he (ii l) ni
    intro x hx; rw [power l x (hδ.le.trans hx.1)]
    exact pow_le_pow_left₀ (mul_nonneg hl (rpow_nonneg (hδ.le.trans hx.1) _)) (bounds x hx).1 p
  · apply intervalIntegral.integral_mono_on he ni (ii u)
    intro x hx; rw [power u x (hδ.le.trans hx.1)]
    exact pow_le_pow_left₀ ((mul_nonneg hl (rpow_nonneg (hδ.le.trans hx.1) _)).trans (bounds x hx).1) (bounds x hx).2 p

theorem nonlinear_edges (n : ℝ → ℝ) {l u δ ε : ℝ} (hl : 0<l) (hδ : 0<δ) (he : δ≤ε)
    (hn : ContinuousOn n (Icc δ ε))
    (bounds : ∀ x ∈ Icc δ ε, l*x^(-(1/2):ℝ) ≤ n x ∧ n x ≤ u*x^(-(1/2):ℝ)) :
    let L := log (ε/δ)
    let P := 2*(δ^(-(1/2):ℝ)-ε^(-(1/2):ℝ))
    (∫ x in δ..ε, n x^2) ∈ Icc (l^2*L) (u^2*L) ∧
    (∫ x in δ..ε, n x^3) ∈ Icc (l^3*P) (u^3*P) := by
  have nz : (0:ℝ) ∉ uIcc δ ε := by rw [uIcc_of_le he]; exact fun h => hδ.not_ge h.1
  have h2 := compare_powers n hl.le hδ he hn bounds 2
  have h3 := compare_powers n hl.le hδ he hn bounds 3
  have two : (∫ x in δ..ε, x^((-(1/2):ℝ)*(2:ℕ))) = log (ε/δ) := by
    norm_num [Real.rpow_neg_one,integral_inv nz]
  have three : (∫ x in δ..ε, x^((-(1/2):ℝ)*(3:ℕ))) = 2*(δ^(-(1/2):ℝ)-ε^(-(1/2):ℝ)) := by
    rw [integral_rpow (r := (-(1/2):ℝ)*(3:ℕ)) (Or.inr ⟨by norm_num,nz⟩)]
    norm_num; ring
  exact ⟨two ▸ h2,three ▸ h3⟩

#print axioms linear_edge
#print axioms nonlinear_edges
end DeSitter.M3
