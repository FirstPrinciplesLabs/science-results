import DeSitter.M1.Matching
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! D09, outline v4 result 3.8. The three radial boundary expansions are
inputs from material-observer-flagship/sections/05-relativistic-static.tex,
lines 64–80, at w = 1 and ℓ = 2. Compactness approaches zero from above.
The joint C¹ extension of the mismatch is the regularity input for the IFT. -/

namespace DeSitter.D09

open Filter Asymptotics
open scoped Topology

noncomputable section

/-- The surface condition is interior plus the moving-density jump equals exterior. -/
def mismatch (inside jump outside : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  inside p + jump p - outside p

private def staticMismatch (x : ℝ) := 5 - 3 / (1 - x)

private def compactnessCoefficient (x : ℝ) := (16*x - 4)/7 + 3/5 + (3 + 2*x)

private theorem boundary_limits {f : ℝ → ℝ} {b a : ℝ}
    (h : (fun c => f c - b - c*a) =o[𝓝[>] 0] fun c => c) :
    Tendsto f (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun c => (f c - b)/c) (𝓝[>] 0) (𝓝 a) := by
  have hc : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrem := h.tendsto_zero_of_tendsto hc
  constructor
  · have ht := (hrem.add (hc.mul_const a)).add_const b
    simpa only [sub_add_cancel, zero_mul, zero_add] using ht
  · have ht := h.tendsto_div_nhds_zero.add_const a
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with c hcpos
    change (f c - b - c*a)/c + a = (f c - b)/c
    field_simp [(ne_of_gt hcpos : c ≠ 0)]
    ring

/-- The three fixed-x, right-hand expansions and a jointly C¹ mismatch give
a locally unique neutral curve and both paper coefficients. Joint regularity
refers to an extension across C = 0. Only positive C enters the expansions. -/
theorem hard_quadrupole_neutral_curve (inside jump outside : ℝ × ℝ → ℝ)
    (regular : ContDiffAt ℝ 1 (mismatch inside jump outside) (0, 2/5))
    (interior : ∀ᶠ x in 𝓝 (2/5 : ℝ),
      (fun c => inside (c,x) - 2 - c*((16*x-4)/7)) =O[𝓝[>] 0] fun c => c^2)
    (surface : ∀ᶠ x in 𝓝 (2/5 : ℝ),
      (fun c => jump (c,x) - (-3/(1-x)) - c*(3/5)) =O[𝓝[>] 0] fun c => c^2)
    (exterior : ∀ᶠ x in 𝓝 (2/5 : ℝ),
      (fun c => outside (c,x) - (-3) - c*(-(3+2*x))) =o[𝓝[>] 0] fun c => c) :
    ∃ x : ℝ → ℝ, x 0 = 2/5 ∧
      (∀ᶠ p in 𝓝 ((0, 2/5) : ℝ × ℝ), mismatch inside jump outside p = 0 ↔ x p.1 = p.2) ∧
      ((fun c => x c - 2/5 - c*(498/875)) =o[𝓝[>] 0] fun c => c) ∧
      ((fun c => 2/(x c) - 5 - c*(-249/35)) =o[𝓝[>] 0] fun c => c) := by
  let D := mismatch inside jump outside
  let x₀ : ℝ := 2/5
  let L := fderiv ℝ D (0,x₀)
  have hd : HasStrictFDerivAt D L (0,x₀) := regular.hasStrictFDerivAt one_ne_zero
  have hquad : (fun c : ℝ => c^2) =o[𝓝[>] 0] fun c => c :=
    (isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds
  have expansions : ∀ᶠ x in 𝓝 x₀,
      Tendsto (fun c => D (c,x)) (𝓝[>] 0) (𝓝 (staticMismatch x)) ∧
      Tendsto (fun c => (D (c,x) - staticMismatch x)/c) (𝓝[>] 0)
        (𝓝 (compactnessCoefficient x)) := by
    filter_upwards [interior, surface, exterior] with x hi hj he
    apply boundary_limits
    apply (((hi.trans_isLittleO hquad).add (hj.trans_isLittleO hquad)).sub he).congr_left
    intro c
    dsimp [D, mismatch, staticMismatch, compactnessCoefficient]
    ring
  have toAxis : Tendsto (fun x : ℝ => ((0 : ℝ), x)) (𝓝 x₀) (𝓝 (0,x₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have axis : (fun x => D (0,x)) =ᶠ[𝓝 x₀] staticMismatch := by
    filter_upwards [expansions, toAxis.eventually (regular.eventually (by norm_num))] with x he hr
    have hc : Tendsto (fun c : ℝ => (c,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
      (show Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    exact tendsto_nhds_unique (hr.continuousAt.tendsto.comp hc) he.1
  have value : D (0,x₀) = staticMismatch x₀ := axis.self_of_nhds
  have root : D (0,x₀) = 0 := by
    rw [value]
    norm_num [staticMismatch, x₀]
  have dC : HasDerivAt (fun c => D (c,x₀)) (L (1,0)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x₀)) rfl
  have hc : L (1,0) = 166/35 := by
    have hc' : Tendsto (fun c => (D (c,x₀) - staticMismatch x₀)/c)
        (𝓝[>] 0) (𝓝 (L (1,0))) := by
      simpa [← value, div_eq_inv_mul] using dC.tendsto_slope_zero_right
    have eqn := tendsto_nhds_unique hc' expansions.self_of_nhds.2
    norm_num [compactnessCoefficient, x₀] at eqn
    exact eqn
  have dX : HasDerivAt (fun x => D (0,x)) (L (0,1)) x₀ :=
    hd.hasFDerivAt.comp_hasDerivAt x₀ ((hasDerivAt_const x₀ (0:ℝ)).prodMk (hasDerivAt_id x₀))
  have hx : L (0,1) = -25/3 := by
    have hs : HasDerivAt staticMismatch (-25/3) x₀ := by
      unfold staticMismatch
      convert (DeSitter.M1.static_mismatch_root (l := 2) (by norm_num)).2 using 1 <;>
        norm_num [x₀, DeSitter.M1.neutralPoint]
    exact dX.unique (hs.congr_of_eventuallyEq axis)
  obtain ⟨x, xzero, graph, slope⟩ := DeSitter.M1.implicit_zero D 0 x₀ L hd root
    (by rw [hx]; norm_num)
  have xderiv : HasDerivAt x (498/875) 0 := by
    convert slope using 1
    rw [hc,hx]
    norm_num
  have uderiv : HasDerivAt (fun c => 2/x c) (-249/35) 0 := by
    convert (hasDerivAt_const 0 (2:ℝ)).div xderiv (by rw [xzero]; norm_num [x₀]) using 1
    rw [xzero]
    norm_num [x₀]
  refine ⟨x, xzero, graph, ?_, ?_⟩
  · simpa [xzero, x₀, smul_eq_mul] using xderiv.isLittleO.mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · convert uderiv.isLittleO.mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 1 <;>
      norm_num [xzero, x₀, smul_eq_mul]

#print axioms mismatch
#print axioms hard_quadrupole_neutral_curve

end
end DeSitter.D09
