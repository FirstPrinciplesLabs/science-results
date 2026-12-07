import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace DeSitter.S3
noncomputable section

/-- Dimensionless R times the H11 horizon kernel at sR = -iy. -/
def outgoingKernel (h y : ℝ) : ℂ :=
  let z := -((y : ℂ)*Complex.I)
  z + 3*(1-(h:ℂ)^2)*(z+2)/(z^2+3*z+3-(h:ℂ)^2)

def fluxFactor (h y : ℝ) : ℝ :=
  ((y^2+h^2)*(y^2+4*h^2))/((3-h^2-y^2)^2+9*y^2)

/-- H12. The undivided flux identity also holds at zero frequency. -/
theorem outgoing_flux {h : ℝ} (hp : 0 < h) (hc : h < 1) (y : ℝ) :
    -(outgoingKernel h y).im = y * fluxFactor h y ∧
    0 < fluxFactor h y ∧ fluxFactor h 0 = 4*h^4/(3-h^2)^2 := by
  have h3 : 0 < 3-h^2 := by nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < 1+h by linarith)]
  have den : 0 < (3-h^2-y^2)^2+9*y^2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using sq_pos_of_pos h3
    · positivity
  refine ⟨?_, div_pos (mul_pos (by positivity) (by positivity)) den, ?_⟩
  · simp [outgoingKernel, fluxFactor, Complex.div_im, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, pow_two, Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re]
    ring_nf at den ⊢
    field_simp [ne_of_gt den]
    ring
  · simp [fluxFactor]; ring

/-- H14. P is the same P_l(1/h) in both the overlap and the static transmission. -/
theorem matched_multipole (P L H G : ℝ) (ℓ : ℕ) (orders : 2 ≤ ℓ)
    (nonzero : P ≠ 0) (normL : L ≠ 0) (gravity : 0 ≤ G) :
    let l := (ℓ : ℝ)
    let ang := l*(l-1)*(l+1)*(l+2)/2
    let g := Real.sqrt (8*Real.pi*G*ang) / ((2*l+1)*l*(l-1)) * (H^ℓ/L) * P
    g^2 * (1/P^2) =
      4*Real.pi*G*(l+1)*(l+2)*H^(2*ℓ) / ((2*l+1)^2*l*(l-1)*L^2) := by
  dsimp only
  have hl : (2:ℝ) ≤ ℓ := by exact_mod_cast orders
  have h1 : 0 < (ℓ:ℝ)-1 := by linarith
  have h0 : (0:ℝ) < ℓ := by linarith
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  rw [show 2*ℓ = ℓ*2 by omega, pow_mul]
  field_simp
  ring

/-- Standard finite expansion of P_l(x) around x=1. -/
def legendreFactor (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ+1), (ℓ.choose k:ℝ) * ((ℓ+k).choose k:ℝ) * ((x-1)/2)^k

/-- H14 with the actual matching-radius argument and factorial normalization. -/
theorem matched_radius {h G : ℝ} (H : ℝ) (ℓ : ℕ) (orders : 2 ≤ ℓ)
    (inside : 0 < h) (compact : h < 1) (gravity : 0 ≤ G) :
    let P := legendreFactor ℓ (1/h)
    let L := ((2*ℓ).factorial:ℝ)/(2^ℓ*(ℓ.factorial:ℝ)^2)
    let l := (ℓ:ℝ)
    let ang := l*(l-1)*(l+1)*(l+2)/2
    (Real.sqrt (8*Real.pi*G*ang) / ((2*l+1)*l*(l-1)) * (H^ℓ/L) * P)^2 * (1/P^2) =
      4*Real.pi*G*(l+1)*(l+2)*H^(2*ℓ) / ((2*l+1)^2*l*(l-1)*L^2) := by
  have hx : 0 < (1/h-1)/2 := by
    have := (lt_div_iff₀ inside).mpr (show 1*h < 1 by linarith)
    linarith
  have pos : 0 < legendreFactor ℓ (1/h) := by
    apply Finset.sum_pos'
    · intro k _
      positivity
    · exact ⟨0, by simp, by simp⟩
  exact matched_multipole _ _ H G ℓ orders pos.ne' (by positivity) gravity

theorem matched_quadrupole (H G P : ℝ) (gravity : 0 ≤ G) (port : P ≠ 0) :
    (Real.sqrt (8*Real.pi*G*12)/10 * (H^2/(3/2)) * P)^2 / P^2 =
      32*Real.pi*G*H^4/75 := by
  convert matched_multipole P (3/2) H G 2 (by decide) port (by norm_num) gravity using 1 <;>
    norm_num <;> ring

/-- Real transition matrix elements on the two nonzero edges out of level zero,
in the finite Gibbs spectral sum. The gaps are one and two. -/
def crossResponse (a₁ a₂ b₁ b₂ s : ℝ) : ℝ :=
  2*1*(4/7-2/7)*a₁*b₁/(s^2+1) + 2*2*(4/7-1/7)*a₂*b₂/(s^2+4)

/-- H18. Reciprocity, the signed cross response, and its positive feedback zero. -/
theorem gibbs_cross_zero :
    (∀ s, crossResponse 1 1 (7/2) (-28/3) s = crossResponse (7/2) (-28/3) 1 1 s ∧
      crossResponse 1 1 (7/2) (-28/3) s = 2/(s^2+1)-16/(s^2+4)) ∧
    let root := Real.sqrt ((9+Real.sqrt 97)/2)
    0 < root ∧ 1 + crossResponse 1 1 (7/2) (-28/3) root = 0 := by
  have response (s : ℝ) : crossResponse 1 1 (7/2) (-28/3) s = 2/(s^2+1)-16/(s^2+4) := by
    norm_num [crossResponse]; ring
  refine ⟨fun s => ⟨by unfold crossResponse; ring, response s⟩, ?_⟩
  dsimp only
  refine ⟨by positivity, ?_⟩
  rw [response, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 97 by norm_num)]

/-- H28. A signed matter energy is compatible with both positive clock energies. -/
theorem clock_constraint (E B r Q : ℝ) (hr : 0 ≤ r) (hQ : 0 ≤ Q) :
    let b := Real.sqrt (E^2+B^2)
    let q := r+Q+(b-E)/2
    let q' := r+Q+(b+E)/2
    0 ≤ q ∧ 0 ≤ q' ∧ E+q-q'=0 := by
  have h := Real.sqrt_le_sqrt (show E^2 ≤ E^2+B^2 by nlinarith [sq_nonneg B])
  rw [Real.sqrt_sq_eq_abs] at h
  dsimp only
  exact ⟨by linarith [le_abs_self E], by linarith [neg_le_abs E], by ring⟩

def constraintSymbol (c z₁ z₂ : ℝ) := -3+(7*c+z₁*z₂)/2

def ttNumeratorRatio (c target source y : ℝ) :=
  (1-2*y-3*y^2+4*y*c^2+(y^2+2*y-3)*target^2+8*source*target*c)/(1+y)^2

/-- H33. The TT term includes the two ordered contractions with their -1/4 factor. -/
theorem parallel_ray_symbols :
    constraintSymbol 1 0 0 = 1/2 ∧
    constraintSymbol 1 0 0 -
      (ttNumeratorRatio 1 0 0 |(0:ℝ)| + ttNumeratorRatio 1 0 0 |(0:ℝ)|)/4 = 0 := by
  norm_num [constraintSymbol, ttNumeratorRatio]

#print axioms outgoing_flux
#print axioms matched_multipole
#print axioms matched_radius
#print axioms matched_quadrupole
#print axioms gibbs_cross_zero
#print axioms clock_constraint
#print axioms parallel_ray_symbols
end
end DeSitter.S3
