import DeSitter.Hard.ElasticQuadrupole

namespace DeSitter.Flagship

/-- Recover the intercept from the earlier zero-shear ball. -/
theorem fluid_intercept {x : ℝ} (hx : 0 < x) :
    DeSitter.Algebra.frequencySq (2/x) 2 = 0 ↔ x = 2/5 := by
  rw [← ElasticQuadrupole.fluid_limit, ElasticQuadrupole.marginal]
  constructor
  · intro h
    field_simp [hx.ne'] at h
    linarith
  · rintro rfl
    norm_num

/-- First-order matching after the bulk, surface and horizon calculations. -/
theorem matching_slope (a : ℝ)
    (h : (16*(2/5 : ℝ)-4)/7 + 3/5 + (3+2*(2/5)) - 25/3*a = 0) :
    a = 498/875 := by linarith

/-- Linearization of u*x=2 on the marginal curve at u=5. -/
theorem mean_density_shift (b : ℝ) (h : b*(2/5)+5*(498/875)=0) :
    b = -(249/35) := by linarith

/-- The exact crossing test compares the affine energy with the spherical energy. -/
theorem affine_negative (F B x : ℝ) (hB : 0 < B) :
    1 - F - x*B/6 < 0 ↔ 6*(1-F)/B < x := by
  rw [div_lt_iff₀ hB]
  constructor <;> intro h <;> linarith

#print axioms fluid_intercept
#print axioms matching_slope
#print axioms mean_density_shift
#print axioms affine_negative
end DeSitter.Flagship
