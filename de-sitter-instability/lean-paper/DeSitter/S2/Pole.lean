import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace DeSitter.S2

open Filter
open scoped Topology

/-- Susceptibility and determinant of the single-pole action. In the determinant
the gauge factor z-4 has been cancelled, giving its extension at z=4. -/
noncomputable def poleChi (aSq t z : ℂ) := 36*aSq*(z-4)^2/(z+t)
noncomputable def poleDet (κ b t z : ℂ) := 6*(κ+b*(z-4)/(z+t))

/-- F18. Retaining the Newton contact in the once-subtracted susceptibility gives
the constraint-reduced local determinant. Here b = 48πg a². -/
theorem pole_newton_contact {aSq t z : ℂ} (g : ℂ) (ht : 4+t ≠ 0) (hz : z+t ≠ 0)
    (κ : ℂ) :
    poleChi aSq t z = 36*aSq*(t+4)^2*(1/(z+t)-1/(4+t))+36*aSq*(z-4) ∧
    (z ≠ 4 → 6*κ+8*Real.pi*g*poleChi aSq t z/(z-4) =
      poleDet κ (48*Real.pi*g*aSq) t z) := by
  constructor
  · unfold poleChi
    field_simp [ht, hz]
    ring
  · intro h
    unfold poleChi poleDet
    field_simp [hz, sub_ne_zero.mpr h]
    ring

/-- F18. K and mE² are the two Einstein-frame coefficients of the quadratic
action. The equalities use cleared denominators so the proof works over ℂ. -/
theorem pole_factorization {κ b K mE2 t z : ℂ} (hz : z+t ≠ 0)
    (kinetic : κ*K = κ+b) (mass : κ*K*mE2 = κ*t-4*b) :
    poleDet κ b t z = 6*κ*K*(z+mE2)/(z+t) := by
  unfold poleDet
  field_simp [hz]
  linear_combination -z*kinetic - mass

/-- Substitute the kinetic coefficient and mass themselves into the factorization. -/
theorem canonical_pole_det {κ b t z : ℂ} (hκ : κ ≠ 0) (hK : 1+b/κ ≠ 0) (hz : z+t ≠ 0) :
    let K := 1+b/κ
    let mE2 := (t-4*b/κ)/K
    poleDet κ b t z = 6*κ*K*(z+mE2)/(z+t) := by
  dsimp only
  apply pole_factorization hz
  · field_simp [hκ]
  · rw [mul_assoc, mul_div_cancel₀ _ hK]
    field_simp [hκ]

/-- F18. For the matched coefficients the inverse determinant has the chosen
simple-pole residue in the complex z plane. No bound on a continuum is used. -/
theorem matched_inverse_pole {κ b zg t rD A : ℂ}
    (sum : κ+b = A) (pot : κ*t-4*b = -A*zg)
    (matching : zg+t = 6*A*rD) (regular : zg+t ≠ 0) :
    poleDet κ b t zg = 0 ∧
    (∀ z : ℂ, z+t ≠ 0 → poleDet κ b t z = 6*A*(z-zg)/(z+t)) ∧
    Tendsto (fun z => (z-zg)/poleDet κ b t z) (𝓝[≠] zg) (𝓝 rD) := by
  have hA : A ≠ 0 := by rintro rfl; simp_all
  have form (z : ℂ) (hz : z+t ≠ 0) : poleDet κ b t z = 6*A*(z-zg)/(z+t) := by
    unfold poleDet
    field_simp [hz]
    linear_combination z*sum + pot
  refine ⟨by simp [form zg regular], form, ?_⟩
  have lim : Tendsto (fun z : ℂ => (z+t)/(6*A)) (𝓝[≠] zg) (𝓝 ((zg+t)/(6*A))) :=
    ((continuous_id.add continuous_const).div_const _).continuousAt.continuousWithinAt
  have value : (zg+t)/(6*A) = rD := (div_eq_iff (mul_ne_zero (by norm_num) hA)).mpr
    (by rw [matching]; ring)
  rw [← value]
  apply lim.congr'
  have nearby : ∀ᶠ z in 𝓝[≠] zg, z+t ≠ 0 :=
    ((continuous_id.add continuous_const).continuousAt.tendsto.eventually_ne regular).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [nearby, self_mem_nhdsWithin] with z hz hzg
  rw [form z hz]
  have hdiff : z-zg ≠ 0 := sub_ne_zero.mpr hzg
  field_simp [hz, hdiff, hA]

/-- F18. Positive inverse matching parameters, including the induced canonical
mass, expressed in the real normalization of the model. -/
theorem pole_parameter_map {zg t rD g : ℝ} (root : 0 < zg) (below : zg < 4)
    (atom : 0 < t) (residue : 0 < rD) (coupling : 0 < g) :
    let A := (zg+t)/(6*rD)
    let κ := A*(4-zg)/(4+t)
    let aSq := A*(zg+t)/(48*Real.pi*g*(4+t))
    let b := 48*Real.pi*g*aSq
    let K := 1+b/κ
    0 < A ∧ 0 < κ ∧ 0 < aSq ∧ 0 < K ∧ κ+b = A ∧
      κ*t-4*b = -A*zg ∧ (t-4*b/κ)/K = -zg ∧
      poleDet κ b t zg = 0 ∧
      Tendsto (fun z : ℂ => (z-zg)/poleDet κ b t z) (𝓝[≠] (zg : ℂ)) (𝓝 (rD : ℂ)) := by
  dsimp only
  let A := (zg+t)/(6*rD)
  let κ := A*(4-zg)/(4+t)
  let aSq := A*(zg+t)/(48*Real.pi*g*(4+t))
  let b := 48*Real.pi*g*aSq
  have hA : 0 < A := by dsimp [A]; positivity
  have hκ : 0 < κ := div_pos (mul_pos hA (sub_pos.mpr below)) (by positivity)
  have ha : 0 < aSq := by dsimp [aSq]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hK : 0 < 1+b/κ := by positivity
  have simplifyB : b = A*(zg+t)/(4+t) := by
    dsimp [b,aSq]
    field_simp [Real.pi_ne_zero, coupling.ne']
  have sum : κ+b = A := by
    rw [simplifyB]; dsimp [κ]; field_simp; ring
  have pot : κ*t-4*b = -A*zg := by
    rw [simplifyB]; dsimp [κ]; field_simp; ring
  have scale : zg+t = 6*A*rD := by dsimp [A]; field_simp
  have hreg : (zg:ℂ)+(t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (add_pos root atom))
  have matched := matched_inverse_pole (κ := (κ:ℂ)) (b := (b:ℂ)) (zg := (zg:ℂ))
    (t := (t:ℂ)) (A := (A:ℂ)) (rD := (rD:ℂ))
    (by exact_mod_cast sum) (by exact_mod_cast pot) (by exact_mod_cast scale) hreg
  refine ⟨hA, hκ, ha, hK, sum, pot, ?_, matched.1, matched.2.2⟩
  change (t-4*b/κ)/(1+b/κ) = -zg
  apply (div_eq_iff hK.ne').2
  field_simp [hκ.ne']
  linear_combination pot + zg * sum

#print axioms pole_newton_contact
#print axioms pole_factorization
#print axioms canonical_pole_det
#print axioms pole_parameter_map
#print axioms matched_inverse_pole
end DeSitter.S2
