import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

/-! Four leaves, two quadratic records. The scalar fourth moment and its
four-linear polarization are adapted from IAS-GFP01,
QFTStrings/EuclideanFieldTheory/GaussianFourPoint.lean (centered_gaussian_fourth through dual_wick_four).
Only the joint law of four real field readings is needed. -/
namespace Light.C34
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem centered_gaussian_fourth (v : ℝ≥0) :
    (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  let s : ℝ := v
  let F : ℝ → ℝ := fun t => Real.exp (s*t^2/2)
  let F1 : ℝ → ℝ := fun t => (s*t)*F t
  let F2 : ℝ → ℝ := fun t => (s+s^2*t^2)*F t
  let F3 : ℝ → ℝ := fun t => (3*s^2*t+s^3*t^3)*F t
  let F4 : ℝ → ℝ := fun t => (3*s^2+6*s^3*t^2+s^4*t^4)*F t
  have d0 (t : ℝ) : HasDerivAt F (F1 t) t := by
    dsimp [F, F1]
    convert (((hasDerivAt_pow 2 t).const_mul s).div_const 2).exp using 1; ring
  have d1 (t : ℝ) : HasDerivAt F1 (F2 t) t := by
    have hp : HasDerivAt (fun u : ℝ => s*u) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    convert hp.mul (d0 t) using 1; dsimp [F1, F2]; ring
  have d2 (t : ℝ) : HasDerivAt F2 (F3 t) t := by
    have hp : HasDerivAt (fun u : ℝ => s+s^2*u^2) (2*s^2*t) t := by
      convert (hasDerivAt_const t s).add ((hasDerivAt_pow 2 t).const_mul (s^2))
        using 1; ring
    convert hp.mul (d0 t) using 1; dsimp [F1, F2, F3]; ring
  have d3 (t : ℝ) : HasDerivAt F3 (F4 t) t := by
    have hp : HasDerivAt (fun u : ℝ => 3*s^2*u+s^3*u^3)
        (3*s^2+3*s^3*t^2) t := by
      convert ((hasDerivAt_id t).const_mul (3*s^2)).add
        ((hasDerivAt_pow 3 t).const_mul (s^3)) using 1 <;> first | rfl | ring
    convert hp.mul (d0 t) using 1; dsimp [F1, F3, F4]; ring
  have e0 : deriv F = F1 := funext (fun t => (d0 t).deriv)
  have e1 : deriv F1 = F2 := funext (fun t => (d1 t).deriv)
  have e2 : deriv F2 = F3 := funext (fun t => (d2 t).deriv)
  have e3 : deriv F3 = F4 := funext (fun t => (d3 t).deriv)
  have hfour : iteratedDeriv 4 F 0 = 3*s^2 := by
    simp only [iteratedDeriv_succ', e0, e1, e2, e3, iteratedDeriv_zero]
    simp [F4, F]
  have hm := iteratedDeriv_mgf_zero
    (X := fun t : ℝ => t) (μ := gaussianReal 0 v) (by simp) 4
  simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add] at hm
  exact hm.symm.trans hfour

private theorem dual_fourth (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E)
    (hmean : (∫ φ : E, L φ ∂μ) = 0) :
    (∫ φ : E, (L φ) ^ 4 ∂μ) =
      3 * (∫ φ : E, (L φ) ^ 2 ∂μ) ^ 2 := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) L
  rw [hmean] at hmap
  have htrans : (∫ t : ℝ, t ^ 4 ∂μ.map L) =
      ∫ φ : E, (L φ)^4 ∂μ :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hmap, centered_gaussian_fourth] at htrans
  have hv : Var[L; μ] = ∫ φ : E, (L φ)^2 ∂μ := by
    rw [variance_eq_integral (by fun_prop), hmean]
    simp only [sub_zero]
  rw [Real.coe_toNNReal _ (variance_nonneg L μ), hv] at htrans
  exact htrans.symm

private theorem polarize_four (a b c d : ℝ) :
    (a+b+c+d)^4 - (a+b+c-d)^4 - (a+b-c+d)^4 + (a+b-c-d)^4
      - (a-b+c+d)^4 + (a-b+c-d)^4 + (a-b-c+d)^4 - (a-b-c-d)^4
      = 192 * (a*b*c*d) := by ring

private theorem dual_wick_four (μ : Measure E) [IsGaussian μ]
    (A B C D : StrongDual ℝ E)
    (hA : (∫ φ : E, A φ ∂μ) = 0)
    (hB : (∫ φ : E, B φ ∂μ) = 0)
    (hC : (∫ φ : E, C φ ∂μ) = 0)
    (hD : (∫ φ : E, D φ ∂μ) = 0) :
    (∫ φ : E, A φ * B φ * C φ * D φ ∂μ) =
      (∫ φ : E, A φ * B φ ∂μ)
        * (∫ φ : E, C φ * D φ ∂μ)
      + (∫ φ : E, A φ * C φ ∂μ)
        * (∫ φ : E, B φ * D φ ∂μ)
      + (∫ φ : E, A φ * D φ ∂μ)
        * (∫ φ : E, B φ * C φ ∂μ) := by
  let B2 (U V : StrongDual ℝ E) : ℝ := ∫ φ, U φ * V φ ∂μ
  have lp (U : StrongDual ℝ E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
      MemLp U p μ := IsGaussian.memLp_dual μ U p hp
  have hi (U V : StrongDual ℝ E) : Integrable (fun φ => U φ * V φ) μ :=
    (lp U 2 (by simp)).integrable_mul (lp V 2 (by simp))
  have h4i (U V W Z : StrongDual ℝ E) :
      Integrable (fun φ => U φ * V φ * W φ * Z φ) μ := by
    let : ENNReal.HolderTriple 4 4 2 := ⟨by
      apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
      norm_num [ENNReal.toReal_add]⟩
    have hUV : MemLp (fun φ => U φ * V φ) 2 μ := (lp U 4 (by simp)).mul (lp V 4 (by simp))
    have hWZ : MemLp (fun φ => W φ * Z φ) 2 μ := (lp W 4 (by simp)).mul (lp Z 4 (by simp))
    convert hUV.integrable_mul hWZ using 1
    ext φ
    simp only [Pi.mul_apply]
    ring
  have hp4 (U : StrongDual ℝ E) : Integrable (fun φ => (U φ)^4) μ := by
    convert h4i U U U U using 1
    ext φ
    ring
  have caddL (U V W : StrongDual ℝ E) : B2 (U+V) W = B2 U W+B2 V W := by
    simp only [B2, add_apply, add_mul]
    exact integral_add (hi U W) (hi V W)
  have caddR (U V W : StrongDual ℝ E) : B2 U (V+W) = B2 U V+B2 U W := by
    simp only [B2, add_apply, mul_add]
    exact integral_add (hi U V) (hi U W)
  have csmulL (r : ℝ) (U V : StrongDual ℝ E) : B2 (r • U) V = r*B2 U V := by
    simp only [B2, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have csmulR (r : ℝ) (U V : StrongDual ℝ E) : B2 U (r • V) = r*B2 U V := by
    simp only [B2, smul_apply, smul_eq_mul]
    simp_rw [show ∀ φ, U φ * (r * V φ) = r * (U φ * V φ) by intro φ; ring]
    rw [integral_const_mul]
  have csymm (U V : StrongDual ℝ E) : B2 U V = B2 V U := by
    unfold B2
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun φ => mul_comm (U φ) (V φ))
  let S (r s t : ℝ) : StrongDual ℝ E := A+r • B+s • C+t • D
  let Q (r s t : ℝ) : ℝ := B2 A A+r^2*B2 B B+s^2*B2 C C+t^2*B2 D D
    +2*r*B2 A B+2*s*B2 A C+2*t*B2 A D
    +2*r*s*B2 B C+2*r*t*B2 B D+2*s*t*B2 C D
  have hmeanS (r s t : ℝ) : (∫ φ, S r s t φ ∂μ) = 0 := by
    have hU (U : StrongDual ℝ E) : Integrable U μ := IsGaussian.integrable_dual μ U
    simp only [S, add_apply, smul_apply, smul_eq_mul]
    rw [integral_add (((hU A).fun_add ((hU B).const_mul r)).fun_add ((hU C).const_mul s)) ((hU D).const_mul t),
      integral_add ((hU A).fun_add ((hU B).const_mul r)) ((hU C).const_mul s),
      integral_add (hU A) ((hU B).const_mul r)]
    simp only [integral_const_mul, hA, hB, hC, hD, mul_zero, add_zero]
  have hQ (r s t : ℝ) : (∫ φ, (S r s t φ)^2 ∂μ) = Q r s t := by
    simp only [pow_two]
    change B2 (S r s t) (S r s t) = Q r s t
    simp only [S, caddL, caddR, csmulL, csmulR]
    rw [csymm B A, csymm C A, csymm D A, csymm C B, csymm D B, csymm D C]
    dsimp [Q]
    ring
  have hS4 (r s t : ℝ) : (∫ φ, (S r s t φ)^4 ∂μ) = 3*(Q r s t)^2 := by
    rw [dual_fourth μ (S r s t) (hmeanS r s t), hQ]
  let f1 : E → ℝ := fun φ => (S 1 1 1 φ)^4
  let f2 : E → ℝ := fun φ => (S 1 1 (-1) φ)^4
  let f3 : E → ℝ := fun φ => (S 1 (-1) 1 φ)^4
  let f4 : E → ℝ := fun φ => (S 1 (-1) (-1) φ)^4
  let f5 : E → ℝ := fun φ => (S (-1) 1 1 φ)^4
  let f6 : E → ℝ := fun φ => (S (-1) 1 (-1) φ)^4
  let f7 : E → ℝ := fun φ => (S (-1) (-1) 1 φ)^4
  let f8 : E → ℝ := fun φ => (S (-1) (-1) (-1) φ)^4
  have H1 : Integrable f1 μ := hp4 _
  have H2 : Integrable f2 μ := hp4 _
  have H3 : Integrable f3 μ := hp4 _
  have H4 : Integrable f4 μ := hp4 _
  have H5 : Integrable f5 μ := hp4 _
  have H6 : Integrable f6 μ := hp4 _
  have H7 : Integrable f7 μ := hp4 _
  have H8 : Integrable f8 μ := hp4 _
  have I2 := H1.sub H2
  have I3 := I2.sub H3
  have I4 := I3.add H4
  have I5 := I4.sub H5
  have I6 := I5.add H6
  have I7 := I6.add H7
  have hpol : (∫ φ, (f1-f2-f3+f4-f5+f6+f7-f8) φ ∂μ) =
      192 * (∫ φ, A φ * B φ * C φ * D φ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro φ
    simpa [f1, f2, f3, f4, f5, f6, f7, f8, S, sub_eq_add_neg] using
      polarize_four (A φ) (B φ) (C φ) (D φ)
  rw [integral_sub' I7 H8, integral_add' I6 H7, integral_add' I5 H6,
    integral_sub' I4 H5, integral_add' I3 H4, integral_sub' I2 H3,
    integral_sub' H1 H2] at hpol
  change (∫ φ, (S 1 1 1 φ)^4 ∂μ) - (∫ φ, (S 1 1 (-1) φ)^4 ∂μ)
    - (∫ φ, (S 1 (-1) 1 φ)^4 ∂μ) + (∫ φ, (S 1 (-1) (-1) φ)^4 ∂μ)
    - (∫ φ, (S (-1) 1 1 φ)^4 ∂μ) + (∫ φ, (S (-1) 1 (-1) φ)^4 ∂μ)
    + (∫ φ, (S (-1) (-1) 1 φ)^4 ∂μ) - (∫ φ, (S (-1) (-1) (-1) φ)^4 ∂μ)
    = 192 * (∫ φ, A φ * B φ * C φ * D φ ∂μ) at hpol
  simp only [hS4] at hpol
  have halg : 3*(Q 1 1 1)^2-3*(Q 1 1 (-1))^2-3*(Q 1 (-1) 1)^2
      +3*(Q 1 (-1) (-1))^2-3*(Q (-1) 1 1)^2+3*(Q (-1) 1 (-1))^2
      +3*(Q (-1) (-1) 1)^2-3*(Q (-1) (-1) (-1))^2 =
      192*(B2 A B*B2 C D+B2 A C*B2 B D+B2 A D*B2 B C) := by
    dsimp [Q]
    ring
  change (∫ φ, A φ * B φ * C φ * D φ ∂μ) =
    B2 A B*B2 C D+B2 A C*B2 B D+B2 A D*B2 B C
  linarith [halg]

/-- The Gaussian covariance of records AB and CD, allowing coincident readings.
The only disconnected block pairing is AB | CD. -/
theorem quadratic_records (μ : Measure E) [IsGaussian μ] (A B C D : StrongDual ℝ E)
    (hA : ∫ x, A x ∂μ = 0) (hB : ∫ x, B x ∂μ = 0)
    (hC : ∫ x, C x ∂μ = 0) (hD : ∫ x, D x ∂μ = 0) :
    (∫ x, A x * B x * C x * D x ∂μ) - (∫ x, A x * B x ∂μ) * (∫ x, C x * D x ∂μ) =
      (∫ x, A x * C x ∂μ) * (∫ x, B x * D x ∂μ) +
      (∫ x, A x * D x ∂μ) * (∫ x, B x * C x ∂μ) := by
  rw [dual_wick_four μ A B C D hA hB hC hD]
  ring

/-- B147, QFTStrings/PerturbationTheory/SmearedWickSubtraction.lean, wick_two:
the local quadratic subtraction is the variance. Coincident leaves give
two copies of the same crossed contraction. -/
theorem square_records (μ : Measure E) [IsGaussian μ] (A C : StrongDual ℝ E)
    (hA : ∫ x, A x ∂μ = 0) (hC : ∫ x, C x ∂μ = 0) :
    (∫ x, (A x ^ 2 - (∫ y, A y ^ 2 ∂μ)) * (C x ^ 2 - (∫ y, C y ^ 2 ∂μ)) ∂μ) =
      2 * (∫ x, A x * C x ∂μ)^2 := by
  let U := fun x => A x ^ 2
  let V := fun x => C x ^ 2
  have lp (F : StrongDual ℝ E) : MemLp F 4 μ := IsGaussian.memLp_dual μ F 4 (by simp)
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    norm_num [ENNReal.toReal_add]⟩
  have hu : MemLp U 2 μ := by
    simp only [U,pow_two]
    exact (lp A).mul (lp A)
  have hv : MemLp V 2 μ := by
    simp only [V,pow_two]
    exact (lp C).mul (lp C)
  have huv : Integrable (fun x => U x * V x) μ := hu.integrable_mul hv
  have hui := hu.integrable (by norm_num)
  have hvi := hv.integrable (by norm_num)
  let a := ∫ x, U x ∂μ
  let c := ∫ x, V x ∂μ
  change (∫ x, (U x - a) * (V x - c) ∂μ) = _
  simp_rw [show ∀ x, (U x-a)*(V x-c) = U x*V x - U x*c - a*V x + a*c by intro x; ring]
  have hi : Integrable (fun x => U x * V x - U x * c) μ := huv.sub (hui.mul_const c)
  have hj : Integrable (fun x => U x * V x - U x * c - a * V x) μ := hi.sub (hvi.const_mul a)
  rw [integral_add hj (integrable_const _), integral_sub hi (hvi.const_mul a),
    integral_sub huv (hui.mul_const c), integral_mul_const, integral_const_mul, integral_const]
  have h := quadratic_records μ A A C C hA hA hC hC
  simp only [a,c,U,V,pow_two,probReal_univ,one_smul] at h ⊢
  simp_rw [mul_assoc] at h ⊢
  linarith

#print axioms quadratic_records
#print axioms square_records
end
end Light.C34
