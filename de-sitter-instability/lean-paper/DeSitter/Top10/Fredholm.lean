import DeSitter.Top10.Residue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic
open Filter ContinuousLinearMap
open scoped Topology Ring
namespace DeSitter.Top10
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

/-- Simple Fredholm crossing in kernel/range coordinates. The range of the
unperturbed operator is exactly the closed hyperplane annihilated by w. -/
theorem fredholm_transfer_residue {P : ℂ → Op} {a : ℂ} {A : Op} (hP : HasDerivAt P A a)
    (v : E) (w : E →L[ℂ] ℂ) (hv : P a v = 0)
    (hk : ∀ x, P a x = 0 → ∃ c : ℂ, x = c • v)
    (hrange : ∀ y, w y = 0 ↔ ∃ x, P a x = y)
    (ht : w (A v) ≠ 0)
    {C : ℂ → E →L[ℂ] ℂ} {B : ℂ → E}
    (hc : ContinuousAt C a) (hb : ContinuousAt B a) :
    Tendsto (fun s => (s-a)*C s ((P s)⁻¹ʳ (B s))) (𝓝[≠] a)
      (𝓝 (C a v * w (B a) / w (A v))) := by
  let u := A v
  let W := (w u)⁻¹ • w
  let L := W.comp A
  let J := L.smulRight v
  let N := W.smulRight v
  have hWu : W u = 1 := by simp [W,u,ht]
  have hLv : L v = 1 := hWu
  have hWP x : W (P a x) = 0 := by simp [W,(hrange _).mpr ⟨x,rfl⟩]
  let Q := dslope P a
  have hQ : ContinuousAt Q a := continuousAt_dslope_same.mpr hP.differentiableAt
  have hQa : Q a = A := by simp [Q,hP.deriv]
  let R := fun s => P s * (1-J) + Q s * J
  have hR : ContinuousAt R a := (hP.continuousAt.mul continuousAt_const).add (hQ.mul continuousAt_const)
  have hRapply (x : E) : R a x = P a x + L x • u := by
    simp [R,hQa,J,u, mul_apply_eq_comp,hv]
  have hWR (x : E) : W (R a x) = L x := by simp [hRapply,hWP,hWu]
  have hunit : IsUnit (R a) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · apply (injective_iff_map_eq_zero (R a)).mpr
      intro x hx
      have hlx : L x = 0 := by rw [← hWR,hx,map_zero]
      have hpx : P a x = 0 := by simpa [hRapply,hlx] using hx
      obtain ⟨c,rfl⟩ := hk x hpx
      simp [hLv] at hlx
      simp [hlx]
    · intro y
      have hy : w (y-W y • u) = 0 := by simp [W,smul_eq_mul,u]; field_simp; ring
      obtain ⟨z,hz⟩ := (hrange _).mp hy
      refine ⟨z + (W y-L z) • v,?_⟩
      simp [hRapply,hv,hLv,hz]
  have hNR : N * R a = J := by ext x; change W (R a x) • v = L x • v; rw [hWR]
  have hcont : ContinuousAt (fun s => (R s)⁻¹ʳ) a := by
    exact (show ContinuousAt Ring.inverse (R a) from NormedRing.inverse_continuousAt hunit.unit).comp hR
  have hr : ∀ᶠ s in 𝓝[≠] a, IsUnit (R s) :=
    (hR.tendsto.mono_left nhdsWithin_le_nhds) (Units.isOpen.mem_nhds hunit)
  let M := fun s : ℂ => (s-a) • (1-J)+J
  have hm : ContinuousAt M a := by dsimp [M]; fun_prop
  have hval : M a * (R a)⁻¹ʳ = N := by
    simp only [M,sub_self,zero_smul,zero_add,← hNR,Ring.mul_inverse_cancel_right _ _ hunit]
  have hlim : Tendsto (fun s => (s-a) • (P s)⁻¹ʳ) (𝓝[≠] a) (𝓝 N) := by
    rw [← hval]
    apply ((hm.mul hcont).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,hr] with s hsa hur
    have hpJ : P a * J = 0 := by ext x; simp [J,mul_apply_eq_comp,hv]
    have hPsplit : P s = P a+(s-a) • Q s := by simp [Q]
    have hPJ : P s * J = (s-a) • (Q s*J) := by rw [hPsplit,add_mul,hpJ,zero_add,smul_mul_assoc]
    have hδ : s-a ≠ 0 := sub_ne_zero.mpr hsa
    let scale := fun d : ℂ => (1-J) + d • J
    have hscale (d : ℂ) (x : E) : scale d x = x-L x • v+d • (L x • v) := rfl
    have hpair (d e : ℂ) (hde : d*e=1) : scale d * scale e = 1 := by
      ext x
      change scale d (scale e x) = x
      simp [hscale,hLv,smul_smul, ← mul_assoc,hde]
    have hsu : IsUnit (scale (s-a)) :=
      ⟨⟨_,scale (s-a)⁻¹,hpair _ _ (mul_inv_cancel₀ hδ),hpair _ _ (inv_mul_cancel₀ hδ)⟩,rfl⟩
    have hjj : J*J = J := by ext x; simp [J,mul_apply_eq_comp,hLv]
    have hleft : (1-J)*J=0 := by rw [sub_mul,one_mul,hjj,sub_self]
    have hright : J*(1-J)=0 := by rw [mul_sub,mul_one,hjj,sub_self]
    have hid : (1-J)*(1-J)=1-J := by rw [mul_sub,mul_one,hleft,sub_zero]
    have hfactor : R s * scale (s-a) = P s := by
      simp only [R,scale,add_mul,mul_add,mul_smul_comm,mul_assoc,hid,hleft,hright,hjj,
        mul_zero,add_zero,zero_add]
      rw [← hPJ,mul_sub,mul_one,sub_add_cancel]
    have hs := hfactor ▸ hur.mul hsu
    have hprod : P s * M s = (s-a) • R s := by
      simp only [M,R,mul_add,mul_smul_comm,hPJ,smul_add]
    calc
      M s * (R s)⁻¹ʳ = (P s)⁻¹ʳ * (P s * M s) * (R s)⁻¹ʳ := by rw [Ring.inverse_mul_cancel_left _ _ hs]
      _ = (s-a) • (P s)⁻¹ʳ := by rw [hprod,mul_smul_comm,smul_mul_assoc,Ring.mul_inverse_cancel_right _ _ hur]
  have ev₁ : Continuous (fun z : Op × E => z.1 z.2) := by fun_prop
  have ev₂ : Continuous (fun z : (E →L[ℂ] ℂ) × E => z.1 z.2) := by fun_prop
  have xlim := ev₁.continuousAt.tendsto.comp (hlim.prodMk_nhds (hb.tendsto.mono_left nhdsWithin_le_nhds))
  have result := ev₂.continuousAt.tendsto.comp ((hc.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds xlim)
  simpa [Function.comp_def,N,W,u,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using result

omit [CompleteSpace E] in
/-- Apply the operator Ward identity to the null mode before taking the ratio. -/
theorem pole_ward_ratio (P : Op) (v : E) (a κ b : ℂ)
    (flux energy ref contact : E →L[ℂ] ℂ) (hv : P v = 0)
    (hward : flux + a • energy = contact.comp P)
    (ht : κ ≠ 0) (href : ref v*b/κ ≠ 0) :
    (flux v*b/κ)/(ref v*b/κ) = -a*energy v/ref v := by
  have h := congrArg (fun L : E →L[ℂ] ℂ => L v) hward
  have hm : flux v + a*energy v = 0 := by simpa [hv] using h
  exact ward_residue_ratio a _ _ _ b κ hm ht href

/-- The inventory's double-zero counterexample in the local coordinate z=s-1. -/
theorem double_zero_transfers (z : ℂ) (hz : z ≠ 0) :
    (-(1+z))/z^2 = -1/z^2-1/z ∧ (1+2*z)/z^2 = 1/z^2+2/z := by
  constructor <;> field_simp
  ring

#print axioms pole_ward_ratio
#print axioms double_zero_transfers
#print axioms fredholm_transfer_residue
end
end DeSitter.Top10
