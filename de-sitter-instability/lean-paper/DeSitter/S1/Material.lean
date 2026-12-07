import DeSitter.Flagship.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace DeSitter.S1
open Filter Set Real
open scoped Topology

/-- D01. The pressure equation is imposed only in the interior. -/
theorem pressure_profile {p : ℝ → ℝ} {R ρ g H : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hc : ContinuousOn p (Icc 0 R)) (hs : p R = 0)
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt p (-ρ * (g - H^2) * r) r) :
    (∀ r ∈ Icc 0 R, p r = ρ / 2 * (g-H^2) * (R^2-r^2)) ∧
    ((∀ r ∈ Icc 0 R, 0 ≤ p r) ↔ H^2 ≤ g) := by
  let F := fun r : ℝ => p r + ρ / 2 * (g-H^2) * r^2
  have profile (r : ℝ) (hr : r ∈ Icc 0 R) : p r = ρ / 2 * (g-H^2) * (R^2-r^2) := by
    rcases hr.2.eq_or_lt with he | hlt
    · simp [he, hs]
    have D (x : ℝ) (hx : x ∈ Ioo r R) : HasDerivAt F 0 x := by
      convert (hd x ⟨hr.1.trans_lt hx.1, hx.2⟩).add
        (((hasDerivAt_id x).pow 2).const_mul (ρ / 2 * (g-H^2))) using 1
      · rfl
      · simp; ring
    have C : ContinuousOn F (Icc r R) :=
      (hc.mono (Icc_subset_Icc hr.1 le_rfl)).add (by fun_prop)
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope F hlt C (fun x hx => (D x hx).differentiableAt.differentiableWithinAt)
    rw [(D x hx).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at he
    dsimp [F] at he
    rw [hs] at he
    linarith
  refine ⟨profile, ⟨fun hp => ?_, fun hg r hr => ?_⟩⟩
  · have hz := hp 0 ⟨le_rfl, hR.le⟩
    rw [profile 0 ⟨le_rfl, hR.le⟩] at hz
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hz
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < ρ/2)).mp
      ((mul_nonneg_iff_of_pos_right (sq_pos_of_pos hR)).mp hz))
  · rw [profile r hr]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hg))
      (sub_nonneg.mpr (pow_le_pow_left₀ hr.1 hr.2 2))

/-- D02. The static radius S satisfies H² S³ = GM. -/
theorem quadrupole_radius {R S H GM : ℝ} (hR : 0 < R) (hS : 0 < S) (hH : 0 < H)
    (hstatic : H^2 * S^3 = GM)
    (hmarg : DeSitter.Algebra.frequencySq (2 / (H^2 * R^3 / GM)) 2 = 0) :
    R/S = (2/5 : ℝ) ^ (1/3 : ℝ) ∧ 0.7368 < R/S ∧ R/S < 0.7369 := by
  have hg : 0 < GM := hstatic ▸ by positivity
  have hx := (DeSitter.Flagship.fluid_intercept (div_pos (by positivity) hg)).mp hmarg
  have hc : (R/S)^3 = 2/5 := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hS.ne') (by norm_num)]
    apply mul_left_cancel₀ (pow_ne_zero 2 hH.ne')
    rw [div_eq_div_iff hg.ne' (by norm_num)] at hx
    linear_combination hx - 2*hstatic
  have hroot := Real.rpow_inv_natCast_pow (x := (2/5:ℝ)) (n := 3) (by norm_num) (by decide)
  norm_num only [Nat.cast_ofNat, ← one_div] at hroot
  constructor
  · exact (pow_left_inj₀ (div_nonneg hR.le hS.le) (Real.rpow_nonneg (by norm_num) _) (by decide : 3 ≠ 0)).mp
      (hc.trans hroot.symm)
  · constructor
    · by_contra! hn
      have := pow_le_pow_left₀ (div_nonneg hR.le hS.le) hn 3
      norm_num [hc] at this
    · by_contra! hn
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.7369) hn 3
      norm_num [hc] at this

/-- D11. Relativistic slope in the x convention. -/
noncomputable def relativisticSlope (l w : ℝ) : ℝ :=
  18*(l-1)*(10*l^2*w+20*l*w+2*l-1) / (5*w*(2*l-1)*(2*l+1)^2*(2*l+3))

theorem slope_order {l : ℕ} (hl : 2 ≤ l) {w : ℝ} (hw : 0 < w) :
    0 < relativisticSlope (l+1) w ∧ relativisticSlope (l+1) w < relativisticSlope l w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold relativisticSlope
  push_cast
  constructor
  · apply div_pos <;> ring_nf <;> positivity
  · apply (div_lt_div_iff₀ (by ring_nf; positivity) (by ring_nf; positivity)).mpr
    apply sub_pos.mp
    ring_nf
    positivity

theorem critical_density_derivative {x : ℝ → ℝ} {a : ℝ} (hx : 0 < x 0)
    (hd : HasDerivWithinAt x a (Ici 0) 0) (ha : 0 < a) :
    HasDerivWithinAt (fun C => 2 / x C) (-(2*a) / (x 0)^2) (Ici 0) 0 ∧
      -(2*a) / (x 0)^2 < 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx)⟩
  convert (hasDerivWithinAt_const 0 (Ici 0) (2:ℝ)).div hd hx.ne' using 1
  ring

/-- D15. The D14 Schur threshold after solving for u. -/
noncomputable def elasticThreshold (ζ : ℝ) (l : ℕ) : ℝ :=
  DeSitter.Algebra.threshold l - ζ * (4*l+8+6/(l:ℝ))

theorem elastic_tower {ζ : ℝ} (hz : 0 ≤ ζ) :
    StrictAntiOn (elasticThreshold ζ) (Ici 2) := by
  apply strictAntiOn_of_succ_lt ordConnected_Ici
  intro l _ hl _
  change 2 ≤ l at hl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Order.succ_eq_add_one, elasticThreshold, DeSitter.Algebra.threshold, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  apply sub_pos.mp
  ring_nf
  field_simp (disch := positivity)
  ring_nf
  positivity

/-- D16. The affine ansatz supplies the printed frequency and normalizations. -/
theorem affine_marginality {g H μ ρ R : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hR : 0 < R) :
    4*g/5 + 10*μ/(ρ*R^2) - 2*H^2 = 0 ↔
      2*g/H^2 + 25*(μ/(ρ*H^2*R^2)) = 5 := by
  field_simp
  constructor <;> intro h <;> linarith

/-- D30. Virial form of the strict affine criterion. -/
theorem virial_descent {W pressureInt H I : ℝ} (hw : W < 0) (hv : W + 3*pressureInt + H^2*I = 0) :
    2*|W|/5 < H^2*I ↔ 2*pressureInt < H^2*I := by
  rw [abs_of_neg hw]
  constructor <;> intro h <;> linarith

/-- D32. Evaluate the invariant state on q and q² at any positive time.
Real linearity suffices, including for a noncommutative observable algebra. -/
theorem invariant_variance {A : Type*} [Ring A] [Algebra ℝ A] (state : A →ₗ[ℝ] ℝ)
    (flow : A →ₐ[ℝ] A) (q : A) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hinv : ∀ a, state (flow a) = state a) (hmode : flow q = exp (s*t) • q) :
    state (q*q) - (state q)^2 = 0 := by
  have h1 := hinv q
  have h2 := hinv (q*q)
  rw [hmode, map_smul, smul_eq_mul] at h1
  rw [map_mul, hmode, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have he : 1 < exp (s*t) := Real.one_lt_exp_iff.mpr (mul_pos hs ht)
  have m : state q = 0 := by
    apply (mul_eq_zero.mp (show (exp (s*t)-1)*state q = 0 by linarith)).resolve_left
    linarith
  have v : state (q*q) = 0 := by
    apply (mul_eq_zero.mp (show (exp (s*t)^2-1)*state (q*q) = 0 by nlinarith only [h2])).resolve_left
    nlinarith [sq_nonneg (exp (s*t)-1)]
  simp [m,v]

/-- D36. Diagonal Green identity with a positive real mass. -/
theorem growing_mode_real {s : ℂ} {m : ℝ} (hm : 0 < m)
    (hgreen : (s^2 - (star s)^2) * (m:ℂ) = 0) (hs : 0 < s.re) :
    ∃ r : ℝ, 0 < r ∧ s = (r:ℂ) := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hgreen).resolve_right (by exact_mod_cast hm.ne'))
  have hi := congrArg Complex.im he
  simp [pow_two, Complex.mul_im] at hi
  have him : s.im = 0 := (mul_eq_zero.mp (show s.re * s.im = 0 by linarith)).resolve_left hs.ne'
  exact ⟨s.re, hs, Complex.ext rfl (by simpa using him)⟩

#print axioms pressure_profile
#print axioms quadrupole_radius
#print axioms slope_order
#print axioms critical_density_derivative
#print axioms elastic_tower
#print axioms affine_marginality
#print axioms virial_descent
#print axioms invariant_variance
#print axioms growing_mode_real
end DeSitter.S1
