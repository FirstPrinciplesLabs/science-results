import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace DeSitter.S3
open Filter
open scoped Topology
noncomputable section

/-- B03. Equivariance transports invariance to the restriction. -/
theorem invariant_restriction {T A B K : Type*} (incl : A → B)
    (small : T → A → A) (large : T → B → B) (ω : B → K)
    (equivariant : ∀ t x, incl (small t x) = large t (incl x))
    (invariant : ∀ t x, ω (large t x) = ω x) (t : T) (x : A) :
    (ω ∘ incl) (small t x) = (ω ∘ incl) x := by
  simp [equivariant, invariant]

/-- B04. The same additive finite subtraction is used in both states. -/
theorem thermal_bookkeeping (reference other counter H : ℝ)
    (thermal : other - reference = H^4/(480*Real.pi^2)) :
    (other + counter) - (reference + counter) = other - reference ∧
    (reference + counter + 2*(H^4/(480*Real.pi^2))) - (other + counter)
      = H^4/(480*Real.pi^2) := by constructor <;> linarith

/-- B05. Hydrostatic balance evaluated at an arbitrary point of positive lapse. -/
theorem hydrostatic_balance {f : ℝ → ℝ} {x d : ℝ} (C : ℝ)
    (hf : HasDerivAt f d x) (pos : 0 < f x) :
    deriv (fun z => C / f z^2 / 3) x +
      d * (C / f x^2 + C / f x^2 / 3) / (2*f x) = 0 := by
  have hp := (((hasDerivAt_const x C).fun_div (hf.pow 2) (pow_ne_zero _ pos.ne')).div_const 3).deriv
  simp only [Pi.pow_apply] at hp
  rw [hp]
  field_simp
  ring

/-- B10. Positive absolute temperature and its reciprocal define local beta. -/
theorem redshifted_reset {N T Q I : ℝ} (_lapse : 0 < N) (temp : 0 < T)
    (reset : I ≤ (T/N)⁻¹ * Q) : T*I ≤ N*Q := by
  rw [inv_div, div_mul_eq_mul_div, le_div_iff₀ temp] at reset
  linarith

/-- Counterexamples for a free beta and for signed reciprocal temperature. -/
theorem reset_missing_temperature :
    (1:ℝ) ≤ 2*(1/2) ∧ ¬ (1:ℝ)*1 ≤ 1*(1/2) ∧
    (1:ℝ) ≤ (-1:ℝ)⁻¹*(-2) ∧ ¬ (-1:ℝ)*1 ≤ 1*(-2) := by norm_num

/-- C06. Differentiate at the origin across both frequency signs. -/
theorem balance_slope {S : ℝ → ℝ} {d β : ℝ} (hd : HasDerivAt S d 0)
    (balance : ∀ ν, S (-ν) = Real.exp (-β*ν)*S ν) : d = β*S 0/2 := by
  have hd0 : HasDerivAt S d (-0) := by simpa using hd
  have left := hd0.comp 0 (hasDerivAt_neg (0:ℝ))
  have right := (((hasDerivAt_id (0:ℝ)).const_mul (-β)).exp.mul hd)
  have hl : HasDerivAt (fun ν => S (-ν)) (-d) 0 := by simpa [Function.comp_def] using left
  rw [show (fun ν => S (-ν)) = _ from funext balance] at hl
  have eq := hl.unique right
  simp at eq
  linarith

/-- C14. E is a retraction onto Q preserving the reference trace. The analytic
return hypothesis has already been evaluated in the normal preparation. -/
theorem return_iff_restriction {A Q K ι : Type*} [TopologicalSpace K] [T2Space K]
    {l : Filter ι} [l.NeBot] (inc : Q → A) (E : A → Q) (ω τ : A → K)
    (flow : ι → A → A) (retract : ∀ q, E (inc q) = q)
    (preserve : ∀ x, τ (inc (E x)) = τ x)
    (returns : ∀ x, Tendsto (fun t => ω (flow t x)) l (𝓝 (ω (inc (E x))))) :
    (∀ x, Tendsto (fun t => ω (flow t x)) l (𝓝 (τ x))) ↔ ∀ q, ω (inc q) = τ (inc q) := by
  constructor
  · intro h q
    simpa [retract] using tendsto_nhds_unique (returns (inc q)) (h (inc q))
  · intro h x
    simpa [h, preserve] using returns x

/-- In a stationary trace, joint pointwise return evaluated in the trace
already implies trace preservation of the limiting expectation. -/
theorem trace_preserved_by_return {A ι : Type*} {l : Filter ι} [l.NeBot]
    (flow : ι → A → A) (E : A → A) (τ : A → ℝ)
    (stationary : ∀ i x, τ (flow i x) = τ x)
    (returns : ∀ x, Tendsto (fun i => τ (flow i x)) l (𝓝 (τ (E x)))) :
    ∀ x, τ (E x) = τ x := by
  intro x
  exact tendsto_nhds_unique (returns x) (by simp [stationary])

/-- The weighted conditional expectation on the two-point algebra fixes all
constants but changes the uniform trace of the first atom. Iterating this
projection gives a discrete evolution already at its limit after one step. -/
theorem biased_expectation :
    let E := fun x : ℝ × ℝ => (3*x.1+x.2)/4
    let τ := fun x : ℝ × ℝ => (x.1+x.2)/2
    (∀ q : ℝ, E (q,q) = q ∧ τ (q,q) = q) ∧
    (∀ x : ℝ × ℝ, Tendsto (fun n : ℕ => τ (if n = 0 then x else (E x,E x)))
      atTop (𝓝 (E x))) ∧ E (1,0) ≠ τ (1,0) := by
  dsimp only
  refine ⟨fun q => ⟨by ring, by ring⟩, ?_, by norm_num⟩
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [hn.ne']

/-- C15. Applies both to tracial L² and to a norm-isometric dual action. -/
theorem isometric_return {X ι : Type*} [MetricSpace X] {l : Filter ι} [l.NeBot]
    (flow : ι → X → X) (iso : ∀ i, Isometry (flow i)) (x ref : X)
    (fixed : ∀ i, flow i ref = ref) :
    (∀ i, dist (flow i x) ref = dist x ref) ∧
    (Tendsto (fun i => flow i x) l (𝓝 ref) ↔ x = ref) := by
  have hd i : dist (flow i x) ref = dist x ref := by
    simpa only [fixed i] using (iso i).dist_eq x ref
  refine ⟨hd, ⟨fun h => dist_eq_zero.mp ?_, ?_⟩⟩
  · have ht := h.dist (tendsto_const_nhds (x := ref))
    simpa [hd] using tendsto_nhds_unique (tendsto_const_nhds (x := dist x ref))
      (by simpa only [hd] using ht : Tendsto (fun _ : ι => dist x ref) l (𝓝 (dist ref ref)))
  · rintro rfl
    simp [fixed]

/-- C15 in the functional norm. Precomposition with a surjective isometry
is isometric on bounded functionals, hence also on normal functionals. -/
theorem functional_norm_return {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {l : Filter ι} [l.NeBot] (α : ι → V ≃ₗᵢ[ℂ] V) (ω τ : V →L[ℂ] ℂ)
    (fixed : ∀ i, τ.comp (α i).toLinearIsometry.toContinuousLinearMap = τ) :
    Tendsto (fun i => ω.comp (α i).toLinearIsometry.toContinuousLinearMap) l (𝓝 τ) ↔ ω = τ := by
  let pull := fun (e : V ≃ₗᵢ[ℂ] V) (f : V →L[ℂ] ℂ) =>
    f.comp e.toLinearIsometry.toContinuousLinearMap
  have bound (e : V ≃ₗᵢ[ℂ] V) (f g : V →L[ℂ] ℂ) : dist (pull e f) (pull e g) ≤ dist f g := by
    simp only [dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [pull] using (f-g).le_opNorm (e x)
  have undo (e : V ≃ₗᵢ[ℂ] V) (f : V →L[ℂ] ℂ) : pull e.symm (pull e f) = f := by
    ext x
    simp [pull]
  have iso (i) : Isometry (pull (α i)) := by
    rw [isometry_iff_dist_eq]
    intro f g
    apply le_antisymm (bound _ _ _)
    simpa only [undo] using (bound (α i).symm (pull (α i) f) (pull (α i) g))
  exact (isometric_return (fun i => pull (α i)) iso ω τ fixed).2

/-- A Heisenberg history acts on the terminal effect, last operation first. -/
def historyEffect {A : Type*} (steps : List (A → A)) (terminal : A) :=
  steps.foldr (fun step x => step x) terminal

private theorem translateHistory {A J : Type*} (move : A → A) (step shifted : J → A → A)
    (cov : ∀ j x, shifted j (move x) = move (step j x)) (js : List J) (x : A) :
    historyEffect (js.map shifted) (move x) = move (historyEffect (js.map step) x) := by
  induction js with
  | nil => rfl
  | cons j js ih => exact (congrArg (shifted j) ih).trans (cov j _)

/-- C16. The same translation moves every step and the terminal effect. -/
theorem selected_history_return {A J ι : Type*} {l : Filter ι}
    (move : ι → A → A) (step : J → A → A) (shifted : ι → J → A → A)
    (ω τ : A → ℝ) (cov : ∀ i j x, shifted i j (move i x) = move i (step j x))
    (returns : ∀ x, Tendsto (fun i => ω (move i x)) l (𝓝 (τ x)))
    (events selection : List J) (terminal : A)
    (positive : 0 < τ (historyEffect (selection.map step) terminal)) :
    let law := fun js i => ω (historyEffect (js.map (shifted i)) (move i terminal))
    let limit := fun js => τ (historyEffect (js.map step) terminal)
    (∀ js, Tendsto (law js) l (𝓝 (limit js))) ∧
      Tendsto (fun i => law events i / law selection i) l (𝓝 (limit events / limit selection)) := by
  dsimp only
  simp only [translateHistory _ _ _ (cov _)]
  exact ⟨fun js => returns _, (returns _).div (returns _) positive.ne'⟩

/-- C21. Ratio convention R(+x)/R(-x). -/
theorem three_gap_balance (up down : ℝ → ℝ) (β a b : ℝ)
    (positive : ∀ x ∈ [a,b,a+b], 0 < down x)
    (balance : ∀ x ∈ [a,b,a+b], up x = Real.exp (-β*x)*down x) :
    (up a/down a)*(up b/down b) = up (a+b)/down (a+b) := by
  have ratio x (hx : x ∈ [a,b,a+b]) : up x/down x = Real.exp (-β*x) := by
    rw [balance x hx, mul_div_cancel_right₀ _ (positive x hx).ne']
  rw [ratio a (by simp), ratio b (by simp), ratio (a+b) (by simp), ← Real.exp_add]
  congr 1
  ring

private theorem pair_directed_terms {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (diag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  let upper := fun i j => if i < j then f i j else 0
  let lower := fun i j => if i < j then f j i else 0
  have split i j : f i j = upper i j + lower j i := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp_all [upper,lower,lt_asymm]
  calc
    _ = ∑ i, ∑ j, (upper i j + lower j i) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
    _ = (∑ i, ∑ j, upper i j) + ∑ i, ∑ j, lower i j := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => lower j i)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [upper,lower,h]

/-- C25. Start with all directed transitions. The total order enumerates
the levels once, e.g. by nondecreasing energy with arbitrary ties. -/
theorem gibbs_signed_power {ι : Type*} [Fintype ι] [LinearOrder ι]
    (energy : ι → ℝ) (strength : ι → ι → ℝ) (R : ℝ → ℝ) (β Z g : ℝ)
    (hermitian : ∀ i j, strength j i = strength i j) :
    let pop := fun i => Real.exp (-β*energy i)/Z
    let gap := fun i j => energy j-energy i
    let directed := fun i j => gap i j * pop i * (g^2 * strength i j * R (gap i j))
    (∑ i, ∑ j, directed i j) = g^2 * ∑ i, ∑ j, if i < j then
      gap i j*pop i*strength i j*(R (gap i j)-Real.exp (-β*gap i j)*R (-gap i j)) else 0 := by
  extract_lets pop gap directed
  rw [pair_directed_terms directed (by simp [directed,gap]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_true, hij, directed, pop, gap, hermitian j i]
    rw [show -β*energy j = -β*(energy j-energy i) + -β*energy i by ring, Real.exp_add,
      show energy i-energy j = -(energy j-energy i) by ring]
    ring
  · simp [hij]

#print axioms invariant_restriction
#print axioms thermal_bookkeeping
#print axioms hydrostatic_balance
#print axioms redshifted_reset
#print axioms reset_missing_temperature
#print axioms balance_slope
#print axioms return_iff_restriction
#print axioms trace_preserved_by_return
#print axioms biased_expectation
#print axioms isometric_return
#print axioms functional_norm_return
#print axioms selected_history_return
#print axioms three_gap_balance
#print axioms gibbs_signed_power
end
end DeSitter.S3
