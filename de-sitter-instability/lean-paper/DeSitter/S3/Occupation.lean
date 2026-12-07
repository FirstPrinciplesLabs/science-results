import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace DeSitter.S3
open Set Real Filter
open scoped Topology
noncomputable section

/-- H19. The ODE itself keeps the branch starting at N₀>0 away from zero
on any forward interval on which it exists. -/
theorem occupation_integral {N : ℝ → ℝ} {Γ a t : ℝ} (hg : 0 < Γ) (h0 : 0 < N a)
    (ht : a ≤ t) (ode : ∀ x ∈ Icc a t, HasDerivAt N (Γ*N x^3) x) :
    0 < N t ∧ 1/(N t)^2 = 1/(N a)^2 - 2*Γ*(t-a) := by
  have squared (x) (hx : x ∈ Icc a t) :
      HasDerivAt (fun y => N y^2) (2*Γ*N x^4) x := by
    convert (ode x hx).pow 2 using 1
    ring
  have mono : MonotoneOn (fun x => N x^2) (Icc a t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t)
      (fun x hx => (squared x hx).continuousAt.continuousWithinAt)
      (fun x hx => (squared x (interior_subset hx)).hasDerivWithinAt)
      (fun x _ => by positivity)
  have nonzero (x) (hx : x ∈ Icc a t) : N x ≠ 0 := by
    have bound := mono (left_mem_Icc.mpr ht) hx hx.1
    intro hz
    dsimp at bound
    rw [hz] at bound
    nlinarith [sq_pos_of_pos h0]
  have positive : 0 < N t := by
    by_contra! hn
    obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' ht
      (fun x hx => (ode x hx).continuousAt.continuousWithinAt) (show 0 ∈ Icc (N t) (N a) from ⟨hn,h0.le⟩)
    exact nonzero x hx hz
  have conserved (x) (hx : x ∈ Icc a t) :
      HasDerivAt (fun y => 1/(N y)^2 + 2*Γ*y) 0 x := by
    convert (((hasDerivAt_const x (1:ℝ)).fun_div (squared x hx) (pow_ne_zero _ (nonzero x hx))).add
      ((hasDerivAt_id x).const_mul (2*Γ))) using 1 <;> first | rfl | skip
    field_simp [nonzero x hx]
    ring
  have eq := constant_of_has_deriv_right_zero
    (fun x hx => (conserved x hx).continuousAt.continuousWithinAt)
    (fun x hx => (conserved x (mem_Icc_of_Ico hx)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  exact ⟨positive, by linarith⟩

def denseSolution (Γ N₀ a t : ℝ) := (sqrt (1/N₀^2 - 2*Γ*(t-a)))⁻¹

theorem occupation_eq_solution {N : ℝ → ℝ} {Γ a t : ℝ} (hg : 0 < Γ) (h0 : 0 < N a)
    (ht : a ≤ t) (ode : ∀ x ∈ Icc a t, HasDerivAt N (Γ*N x^3) x) :
    N t = denseSolution Γ (N a) a t := by
  obtain ⟨pos,eq⟩ := occupation_integral hg h0 ht ode
  rw [denseSolution, ← eq]
  simp [sqrt_sq pos.le]

theorem occupation_pole {Γ N₀ : ℝ} (a : ℝ) (hg : 0 < Γ) :
    Tendsto (denseSolution Γ N₀ a) (𝓝[<] (a+1/N₀^2/(2*Γ))) atTop := by
  let pole := a+1/N₀^2/(2*Γ)
  let rad := fun t : ℝ => 1/N₀^2-2*Γ*(t-a)
  have zero : rad pole = 0 := by dsimp [rad,pole]; field_simp; ring
  have cont : Continuous (fun t => sqrt (rad t)) := by unfold rad; fun_prop
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [zero, sqrt_zero] using (cont.continuousAt (x := pole)).continuousWithinAt
      (s := Iio pole) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply sqrt_pos.mpr
    have before : t-a < 1/N₀^2/(2*Γ) := sub_lt_iff_lt_add'.mpr ht
    have := (lt_div_iff₀ (show 0 < 2*Γ by positivity)).mp before
    linarith

/-- The explicit positive continuation on the interval before the pole. -/
theorem dense_solution_ode {Γ N₀ a t : ℝ} (hg : 0 < Γ) (hn : 0 < N₀)
    (before : t < a + 1/N₀^2/(2*Γ)) :
    denseSolution Γ N₀ a a = N₀ ∧
    HasDerivAt (denseSolution Γ N₀ a) (Γ*(denseSolution Γ N₀ a t)^3) t := by
  have rad : 0 < 1/N₀^2 - 2*Γ*(t-a) := by
    have h := (lt_div_iff₀ (show 0 < 2*Γ by positivity)).mp (sub_lt_iff_lt_add'.mpr before)
    linarith
  constructor
  · simp [denseSolution, sqrt_sq hn.le]
  · have d := (hasDerivAt_const t (1/N₀^2)).sub (((hasDerivAt_id t).sub_const a).const_mul (2*Γ))
    convert (d.sqrt rad.ne').inv (sqrt_pos.mpr rad).ne' using 1 <;> first | rfl | skip
    simp only [denseSolution, Pi.sub_apply, id_eq, zero_sub, mul_one, neg_neg, neg_div, inv_pow]
    field_simp [(sqrt_pos.mpr rad).ne']

/-- H19. Every finite higher control level has an exact pre-pole hitting time. -/
theorem control_threshold {Γ N₀ K : ℝ} (a : ℝ) (hg : 0 < Γ) (hn : 0 < N₀) (hk : N₀ < K) :
    let t := a+(1/N₀^2-1/K^2)/(2*Γ)
    a < t ∧ t < a+1/N₀^2/(2*Γ) ∧ denseSolution Γ N₀ a t = K := by
  have kpos := hn.trans hk
  have compare : 1/K^2 < 1/N₀^2 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_nonneg (K-N₀)])
  dsimp only
  refine ⟨by linarith [div_pos (sub_pos.mpr compare) (show 0 < 2*Γ by positivity)],
    add_lt_add_right (div_lt_div_of_pos_right (sub_lt_self _ (by positivity : 0 < 1/K^2)) (by positivity : 0 < 2*Γ)) a, ?_⟩
  unfold denseSolution
  rw [show 1/N₀^2-2*Γ*(a+(1/N₀^2-1/K^2)/(2*Γ)-a) = 1/K^2 by field_simp; ring]
  simp [sqrt_sq kpos.le]

#print axioms occupation_integral
#print axioms occupation_eq_solution
#print axioms occupation_pole
#print axioms dense_solution_ode
#print axioms control_threshold
end
end DeSitter.S3
