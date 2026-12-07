import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace DeSitter.S3
open Real Filter Asymptotics MeasureTheory Set
open scoped Topology
noncomputable section

/-- H15. Eliminate the mass using the homogeneous threshold x=2/5. -/
theorem threshold_temperature {H G R M : ℝ} (hH : 0 < H) (hG : 0 < G)
    (hR : 0 < R) (hM : 0 < M) (critical : H^2*R^3/(G*M)=2/5) :
    (H/(2*π))/(G*M^2/R) = 2*G*H^2/(25*π*(H*R)^5) := by
  have mass : G*M = 5/2*H^2*R^3 := by field_simp at critical; linarith
  have sqmass := congrArg (fun x : ℝ => x^2) mass
  field_simp
  linear_combination -4*sqmass

/-- H15. The parameter g is GH², allowed to vary in the joint limit. -/
theorem diffusion_window (g : ℝ → ℝ) :
    ((fun h => 2*g h/(25*π*h^5)) =o[𝓝[>] (0:ℝ)] (fun h => h^30)) ↔
      g =o[𝓝[>] (0:ℝ)] (fun h => h^35) := by
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  rw [isLittleO_iff_tendsto' (pos.mono fun h hh => (pow_ne_zero 30 hh.ne').elim),
      isLittleO_iff_tendsto' (pos.mono fun h hh => (pow_ne_zero 35 hh.ne').elim)]
  constructor
  · intro lim
    convert lim.const_mul (25*π/2) using 1
    · ext h
      by_cases hz : h = 0
      · simp [hz]
      · field_simp
    · simp
  · intro lim
    convert lim.const_mul (2/(25*π)) using 1
    · ext h
      by_cases hz : h = 0
      · simp [hz]
      · field_simp
    · simp

theorem diffusion_family {p : ℝ} (hp : 0 < p) :
    (fun h : ℝ => 2*h^((35:ℝ)+p)/(25*π*h^5)) =o[𝓝[>] 0] (fun h => h^30) := by
  apply (diffusion_window _).mpr
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply (isLittleO_iff_tendsto' (pos.mono fun h hh => (pow_ne_zero 35 hh.ne').elim)).mpr
  have lim := (Real.continuous_rpow_const hp.le).continuousAt (x := (0:ℝ))
  apply (show Tendsto (fun h : ℝ => h^p) (𝓝[>] 0) (𝓝 0) by
    simpa [Real.zero_rpow hp.ne'] using lim.continuousWithinAt.tendsto).congr'
  filter_upwards [pos] with h hh
  rw [Real.rpow_add hh, show h^(35:ℝ) = h^35 by norm_cast]
  field_simp

/-- H20. d=D-1=k+2 with k≥0. q is physical momentum in Hubble units. -/
def bandCoefficient (k : ℕ) (area Q mass : ℝ) :=
  area/(2*π)^(k+2) * ∫ q in (0:ℝ)..Q, q^(k+1)*sqrt (q^2+mass^2)

private theorem band_rescaling (k : ℕ) {H : ℝ} (hh : 0 < H) (N Q mass : ℝ) :
    (∫ p in (0:ℝ)..H*Q, N*p^(k+1)*sqrt (p^2+(H*mass)^2)) =
    H^(k+3)*N * ∫ q in (0:ℝ)..Q, q^(k+1)*sqrt (q^2+mass^2) := by
  let f := fun p : ℝ => N*p^(k+1)*sqrt (p^2+(H*mass)^2)
  have changeUnits := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := Q) f H
  simp only [mul_zero, smul_eq_mul] at changeUnits
  rw [← changeUnits]
  have pointwise (q : ℝ) : f (H*q) = (N*H^(k+2))*(q^(k+1)*sqrt (q^2+mass^2)) := by
    unfold f
    rw [show (H*q)^2+(H*mass)^2 = H^2*(q^2+mass^2) by ring, sqrt_mul (sq_nonneg H),
      sqrt_sq hh.le, mul_pow, show k+2 = (k+1)+1 by omega, pow_succ]
    ring
  simp_rw [pointwise,intervalIntegral.integral_const_mul]
  rw [show k+3 = (k+2)+1 by omega, pow_succ]
  ring

theorem finite_band_budget (k : ℕ) {G H Q area : ℝ} (mass N tolerance kinetic : ℝ)
    (hg : 0 < G) (hh : 0 < H) (hq : 0 < Q) (ha : 0 < area) :
    let d := (k:ℝ)+2
    let C := bandCoefficient k area Q mass
    let vacuum := d*(d-1)*H^2/(16*π*G)
    let matter := area/(2*π)^(k+2) *
      ∫ p in (0:ℝ)..H*Q, N*p^(k+1)*sqrt (p^2+(H*mass)^2)
    let g := G*H^(k+1)
    0 < C ∧ matter/vacuum = 16*π/(d*(d-1))*g*N*C ∧
      (N ≤ kinetic ∧ matter/vacuum ≤ tolerance ↔ N ≤ min kinetic (tolerance*d*(d-1)/(16*π*C*g))) := by
  have ip : 0 < ∫ q in (0:ℝ)..Q, q^(k+1)*sqrt (q^2+mass^2) := by
    apply intervalIntegral.integral_pos hq (by fun_prop)
    · intro x hx
      have := hx.1
      positivity
    · exact ⟨Q, ⟨hq.le,le_rfl⟩, by positivity⟩
  have cp : 0 < bandCoefficient k area Q mass := mul_pos (by positivity) ip
  dsimp only
  rw [band_rescaling k hh]
  have hd : 0 < (k:ℝ)+2 := by positivity
  have hm : 0 < (k:ℝ)+2-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ratio : area/(2*π)^(k+2) * (H^(k+3)*N *
      (∫ q in (0:ℝ)..Q, q^(k+1)*sqrt (q^2+mass^2))) /
      (((k:ℝ)+2)*((k:ℝ)+2-1)*H^2/(16*π*G)) =
      16*π/(((k:ℝ)+2)*((k:ℝ)+2-1))*(G*H^(k+1))*N*bandCoefficient k area Q mass := by
    unfold bandCoefficient
    rw [show k+3 = (k+1)+2 by omega, pow_add]
    field_simp
    ring
  rw [ratio, le_min_iff, and_congr_right_iff]
  refine ⟨cp, rfl, fun _ => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have := mul_pos hd hm
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ this]
  constructor <;> intro h <;> linarith

/-- H32. Evaluate the free amplification at the proposed read time, then
compare the assumed pointer and amplified observer contributions to that seed. -/
theorem resource_separation {s β δ : ℝ} (growth : 0 < s) (noise : 2*δ < β)
    (seed : β < 1/2) :
    let gain := fun N : ℝ => exp (s*((1/2-δ)*log N/s))
    let signal := fun N : ℝ => N^(-(1:ℝ)/2)*gain N
    (∀ N > 0, signal N = N^(-δ)) ∧
    Tendsto (fun N : ℝ => (N^β)^(-(1:ℝ)/2)/signal N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℝ => (N^β/N)*gain N/signal N) atTop (𝓝 0) := by
  dsimp only
  have gain (N : ℝ) (hN : 0 < N) : exp (s*((1/2-δ)*log N/s)) = N^(1/2-δ) := by
    rw [Real.rpow_def_of_pos hN]
    congr 1
    field_simp
  have signal (N : ℝ) (hN : 0 < N) : N^(-(1:ℝ)/2)*exp (s*((1/2-δ)*log N/s)) = N^(-δ) := by
    rw [gain N hN, ← Real.rpow_add hN]
    congr 1
    ring
  refine ⟨signal, ?_, ?_⟩
  · apply (tendsto_rpow_neg_atTop (show 0 < β/2-δ by linarith)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    rw [signal N hN, ← Real.rpow_mul hN.le, ← Real.rpow_sub hN]
    congr 1
    ring
  · apply (tendsto_rpow_neg_atTop (show 0 < 1/2-β by linarith)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    rw [signal N hN, gain N hN]
    conv_rhs => enter [1,1,2]; rw [← Real.rpow_one N]
    rw [← Real.rpow_sub hN, ← Real.rpow_add hN, ← Real.rpow_sub hN]
    congr 1
    ring

#print axioms threshold_temperature
#print axioms diffusion_window
#print axioms diffusion_family
#print axioms finite_band_budget
#print axioms resource_separation
end
end DeSitter.S3
