import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Asymptotics Set
open scoped Topology

namespace Cond.D09

private abbrev half := Ici (0:ℝ)

private theorem zero_mem_half : (0:ℝ) ∈ half := Set.self_mem_Ici

private theorem flat {e : ℝ → ℝ}
    (he : e =o[𝓝[half] 0] fun c => c) : HasDerivWithinAt e 0 half 0 := by
  have h0 : e 0 = 0 := he.isBigO.eq_zero_imp.self_of_nhdsWithin zero_mem_half rfl
  simpa [hasDerivWithinAt_iff_isLittleO, h0] using he

private def mismatch (i o j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := i p + j p - o p

/-- Fixed-x boundary expansions as C tends to zero from the physical side.
Differentiable matching consists of a jointly differentiable mismatch and a
differentiable local root branch. The x derivative is determined from the
zero-compactness slice, without differentiating any big-O remainder in x. -/
theorem matching_slopes (x : ℝ → ℝ) (i o j : ℝ × ℝ → ℝ)
    (hi : ∀ᶠ y in 𝓝 (x 0), (fun c => i (c,y) - (2+c*(16*y-4)/7))
      =O[𝓝[half] 0] (fun c => c^2))
    (ho : ∀ᶠ y in 𝓝 (x 0), (fun c => o (c,y) - (-3-c*(3+2*y)))
      =o[𝓝[half] 0] (fun c => c))
    (hj : ∀ᶠ y in 𝓝 (x 0), (fun c => j (c,y) - (-3/(1-y)+3*c/5))
      =O[𝓝[half] 0] (fun c => c^2))
    (hm : DifferentiableAt ℝ (mismatch i o j) (0,x 0))
    (hx : DifferentiableWithinAt ℝ x half 0)
    (root : ∀ᶠ c in 𝓝[half] 0, mismatch i o j (c,x c) = 0) :
    x 0 = 2/5 ∧ HasDerivWithinAt x (498/875) half 0 ∧
      HasDerivWithinAt (fun c => 2/x c) (-249/35) half 0 := by
  let z := x 0
  let F := mismatch i o j
  let A := fderiv ℝ F (0,z)
  let v := derivWithin x half 0
  have hd : HasFDerivAt F A (0,z) := hm.hasFDerivAt
  have hv : HasDerivWithinAt x v half 0 := hx.hasDerivWithinAt
  have slice : (fun y => F (0,y)) =ᶠ[𝓝 z] (fun y => 5-3/(1-y)) := by
    filter_upwards [hi, ho, hj] with y h1 h2 h3
    have t1 := h1.eq_zero_imp.self_of_nhdsWithin zero_mem_half (by norm_num : (0:ℝ)^2=0)
    have t2 := h2.isBigO.eq_zero_imp.self_of_nhdsWithin zero_mem_half rfl
    have t3 := h3.eq_zero_imp.self_of_nhdsWithin zero_mem_half (by norm_num : (0:ℝ)^2=0)
    change i (0,y)+j (0,y)-o (0,y) = _
    simp only [zero_mul, mul_zero, zero_div, add_zero, sub_zero] at t1 t2 t3
    rw [neg_div] at t3
    linarith
  have hroot : F (0,z) = 0 := root.self_of_nhdsWithin zero_mem_half
  have hzval : F (0,z) = 5-3/(1-z) := slice.self_of_nhds
  have hn : 1-z ≠ 0 := by
    rintro h
    simp [h, hroot] at hzval
  have hz : z = 2/5 := by
    rw [hroot] at hzval
    field_simp [hn] at hzval
    linarith
  have derY : HasDerivAt (fun y : ℝ => 5-3/(1-y)) (-(3/(1-z)^2)) z := by
    convert (hasDerivAt_const z (5:ℝ)).sub ((hasDerivAt_const z (3:ℝ)).div
      ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)) hn) using 1
    · rfl
    · change _ = 0 - (0*(1-z) - 3*(0-1))/(1-z)^2
      ring
  have colY : A (0,1) = -(3/(1-z)^2) :=
    (hd.comp_hasDerivAt z ((hasDerivAt_const z (0:ℝ)).prodMk (hasDerivAt_id z))).unique
      (derY.congr_of_eventuallyEq slice)
  have powSmall : (fun c : ℝ => c^2) =o[𝓝[half] 0] fun c => c :=
    (isLittleO_pow_id (by decide)).mono nhdsWithin_le_nhds
  have dI := (flat (hi.self_of_nhds.trans_isLittleO powSmall)).add
    (((((hasDerivAt_id (0:ℝ)).mul_const (16*z-4)).div_const 7).const_add 2).hasDerivWithinAt (s:=half))
  have dJ := (flat (hj.self_of_nhds.trans_isLittleO powSmall)).add
    (((((hasDerivAt_id (0:ℝ)).const_mul 3).div_const 5).const_add (-3/(1-z))).hasDerivWithinAt (s:=half))
  have dO := (flat ho.self_of_nhds).add
    (((hasDerivAt_const (0:ℝ) (-3:ℝ)).sub ((hasDerivAt_id (0:ℝ)).mul_const (3+2*z))).hasDerivWithinAt (s:=half))
  change HasDerivWithinAt (fun c => (i (c,z) - _) + _) _ half 0 at dI
  change HasDerivWithinAt (fun c => (j (c,z) - _) + _) _ half 0 at dJ
  change HasDerivWithinAt (fun c => (o (c,z) - _) + _) _ half 0 at dO
  simp only [z, id_eq, Pi.sub_apply, sub_add_cancel, zero_add, one_mul, mul_one, zero_sub] at dI dJ dO
  have du := uniqueDiffWithinAt_Ici (0:ℝ)
  have hC : HasDerivWithinAt (fun c => F (c,z)) (A (1,0)) half 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (l' := A) 0 hd ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 z)) rfl).hasDerivWithinAt
  have hC' : HasDerivWithinAt (fun c => F (c,z))
      ((16*z-4)/7 + 3/5 - -(3+2*z)) half 0 := (dI.add dJ).sub dO
  have colC := du.eq_deriv half hC hC'
  have hAlong : HasDerivWithinAt (fun c => F (c,x c)) (A (1,v)) half 0 :=
    HasFDerivAt.comp_hasDerivWithinAt_of_eq (l := F) (l' := A) 0 hd ((hasDerivAt_id (0:ℝ)).hasDerivWithinAt.prodMk hv) rfl
  have hAlong' : HasDerivWithinAt (fun c => F (c,x c)) 0 half 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq root hroot
  have along := du.eq_deriv half hAlong hAlong'
  have split : ((1,v) : ℝ × ℝ) = (1,0) + v • (0,1) := by simp
  rw [split, map_add, map_smul, colC, colY] at along
  simp [hz] at along
  have slope : v = 498/875 := by linarith
  refine ⟨hz, slope ▸ hv, ?_⟩
  convert (hasDerivAt_const (0:ℝ) (2:ℝ)).hasDerivWithinAt.div hv (by change z ≠ 0; rw [hz]; norm_num) using 1
  change _ = (0*z - 2*v)/z^2
  rw [hz,slope]
  norm_num

#print axioms matching_slopes
end Cond.D09
