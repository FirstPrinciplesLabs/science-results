import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

namespace DeSitter.S2

open Filter Asymptotics
open scoped Topology

/-- G08. At a common areal radius the Kottler lapse is affine in the mass.
The two signed jumps are +α and -β. -/
theorem signed_shell_crossing {r fB μA μB α β μN : ℝ} (n : ℕ)
    (radius : 0 < r) (lapse : 0 < fB)
    (dtr : (fB - (μA-μB)/r^n)*fB = (fB-α/r^n)*(fB+β/r^n)) :
    μA - (μB+α-β) = α*β/(r^n*fB) ∧
    (0 < μN-μB-α+β →
      (μN < μA ↔ fB < α*β/(r^n*(μN-μB-α+β)))) := by
  let u := r^n
  have hu : 0 < u := pow_pos radius n
  change (fB-(μA-μB)/u)*fB = (fB-α/u)*(fB+β/u) at dtr
  have mass : (μA-(μB+α-β))*(u*fB) = α*β := by
    field_simp [hu.ne'] at dtr
    linarith
  refine ⟨(eq_div_iff (mul_pos hu lapse).ne').mpr mass, ?_⟩
  intro gap
  rw [lt_div_iff₀ (mul_pos hu gap), ← mass]
  change μN < μA ↔ fB * (u*(μN-μB-α+β)) < (μA-(μB+α-β))*(u*fB)
  rw [show fB*(u*(μN-μB-α+β)) = (μN-(μB+α-β))*(u*fB) by ring,
    mul_lt_mul_iff_left₀ (mul_pos hu lapse), sub_lt_sub_iff_right]

/-- G12. τ is lived time along the identified events. The response law is imposed
in its own argument x → 0⁺ and is pulled back along the event family in the proof. -/
theorem lived_endpoint_power (x T response : ℝ → ℝ) (τstar Cx Ch κ A p : ℝ) (m : ℕ)
    (hCh : 0 < Ch) (hm : 0 < m) (hp : 0 < p) (hA : 0 < A)
    (reference : x ~[𝓝[<] τstar] (fun τ => Cx * Real.exp (-κ * T τ)))
    (contact : x ~[𝓝[<] τstar] (fun τ => Ch * (τstar-τ)^m))
    (signal : response ~[𝓝[>] 0] (fun u => A / u^p)) :
    ((fun τ => Cx * Real.exp (-κ * T τ)) ~[𝓝[<] τstar] (fun τ => Ch*(τstar-τ)^m)) ∧
    ((response ∘ x) ~[𝓝[<] τstar] (fun τ => (A / Ch^p) / (τstar-τ)^((m:ℝ)*p))) ∧
    0 < (m:ℝ)*p ∧ 0 < A/Ch^p := by
  refine ⟨reference.symm.trans contact, ?_, mul_pos (by exact_mod_cast hm) hp,
    div_pos hA (Real.rpow_pos_of_pos hCh _)⟩
  have diff : Tendsto (fun τ : ℝ => τstar-τ) (𝓝[<] τstar) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := τstar)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := τstar) (s := Set.Iio τstar)))
  have model := (tendsto_const_nhds (x := Ch)).mul (diff.pow m)
  have zero : Tendsto x (𝓝[<] τstar) (𝓝 0) :=
    contact.symm.tendsto_nhds (by simpa [zero_pow hm.ne'] using model)
  have pos : ∀ᶠ τ in 𝓝[<] τstar, 0 < τstar-τ :=
    by
      filter_upwards [self_mem_nhdsWithin] with τ h
      exact sub_pos.mpr h
  have inside := contact.eventually_pos (pos.mono (fun _ h => mul_pos hCh (pow_pos h m)))
  have pulled := signal.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨zero, inside⟩)
  have absContact := contact.congr_right
    (show (fun τ => Ch*(τstar-τ)^m) =ᶠ[𝓝[<] τstar] (fun τ => Ch*|τstar-τ|^m) from
      pos.mono fun _ h => by simp [abs_of_pos h])
  have powered := absContact.rpow (r := p) (fun τ => by dsimp; positivity)
  have constA : (fun _ : ℝ => A) ~[𝓝[<] τstar] (fun _ => A) := IsEquivalent.refl
  apply (pulled.trans (constA.div powered)).congr_right
  filter_upwards [pos] with τ h
  change A/(Ch*|τstar-τ|^m)^p = (A/Ch^p)/(τstar-τ)^((m:ℝ)*p)
  rw [abs_of_pos h, Real.mul_rpow hCh.le (pow_nonneg h.le m), Real.rpow_natCast_mul h.le]
  ring

/-- G13. Uniform comparison on moving windows implies convergence of the comparison
error along every eventual selection. Two distinct limiting signals witness failure. -/
theorem moving_window_nonuniform {ι α Y : Type*} [MetricSpace Y] {l : Filter ι} [l.NeBot]
    (F : ι → α → Y) (baseline : α → Y) (pick : ι → α) (window : ι → Set α)
    {a b : Y} (different : a ≠ b) (inside : ∀ᶠ i in l, pick i ∈ window i)
    (signal : Tendsto (fun i => F i (pick i)) l (𝓝 a))
    (reference : Tendsto (fun i => baseline (pick i)) l (𝓝 b)) :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ window i, dist (F i x) (baseline x) < ε := by
  intro uniform
  have hd := dist_pos.mpr different
  have separated := (signal.dist reference).eventually_const_lt (show dist a b / 2 < dist a b by linarith)
  obtain ⟨i, hi, hs, hu⟩ := (inside.and (separated.and (uniform (dist a b / 2) (by linarith)))).exists
  exact (hu (pick i) hi).not_gt hs

#print axioms signed_shell_crossing
#print axioms lived_endpoint_power
#print axioms moving_window_nonuniform
end DeSitter.S2
