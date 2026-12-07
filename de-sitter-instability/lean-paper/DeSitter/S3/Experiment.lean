import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Tactic

namespace DeSitter.S3
open scoped TensorProduct

/-- A01. Product-vector expectations for every local linear observable. -/
theorem orthogonal_spectators {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : E) (u v : F)
    (orth : inner ℂ u v = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℂ (x ⊗ₜ[ℂ] u) (x ⊗ₜ[ℂ] v) = 0 ∧
    ∀ A : E →ₗ[ℂ] E,
      inner ℂ (x ⊗ₜ[ℂ] u) (TensorProduct.map A LinearMap.id (x ⊗ₜ[ℂ] u)) =
      inner ℂ (x ⊗ₜ[ℂ] v) (TensorProduct.map A LinearMap.id (x ⊗ₜ[ℂ] v)) := by
  simp [orth, inner_self_eq_norm_sq_to_K, hu, hv]

section Gates
variable {F O T J : Type*} [Fintype J]
variable (field : T → J → F) (observer : T → J → O)

/-- Choose a local tensor summand at each gate, preserving the order of both
words. The branch indices may also encode finite memory and control registers. -/
def branchSum {V : Type*} [AddCommMonoid V] (layers : List T)
    (readout : List F → List O → V) : V :=
  match layers with
  | [] => readout [] []
  | t :: rest => ∑ j, branchSum rest (fun fs os =>
      readout (field t j :: fs) (observer t j :: os))

variable [Ring F] [Algebra ℂ F] [Ring O] [Algebra ℂ O]

/-- Distributive expansion of a product of arbitrary finite sums of local
tensor operators. Each summand is one field word times one observer word. -/
theorem finite_gate_expansion (layers : List T) :
    ((layers.map fun t => ∑ j, (field t j ⊗ₜ[ℂ] observer t j)).prod) =
    branchSum field observer layers (fun fs os => fs.prod ⊗ₜ[ℂ] os.prod) := by
  have general (ts : List T) (A : F) (B : O) :
      (A ⊗ₜ[ℂ] B) * ((ts.map fun t => ∑ j, (field t j ⊗ₜ[ℂ] observer t j)).prod) =
      branchSum field observer ts (fun fs os => (A*fs.prod) ⊗ₜ[ℂ] (B*os.prod)) := by
    induction ts generalizing A B with
    | nil => simp [branchSum]
    | cons t ts ih =>
      simp only [List.map_cons, List.prod_cons, branchSum, ← mul_assoc, Finset.mul_sum,
        Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]
      exact Finset.sum_congr rfl fun j _ => ih (A*field t j) (B*observer t j)
  simpa only [← Algebra.TensorProduct.one_def, one_mul] using
    general layers (1 : F) (1 : O)
end Gates

/-- A04. One coefficient of the finite expansion. Lists give the latest-first
field insertions in each ket. The observer words may include memory and earlier
common preparation. A finite sum over branch labels preserves this expansion. -/
theorem one_pass_coefficient {F O : Type*}
    [Ring F] [Algebra ℂ F] [StarRing F] [StarModule ℂ F]
    [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]
    (joint : (F ⊗[ℂ] O) →ₗ[ℂ] ℂ) (ω : F → ℂ) (σ : O → ℂ)
    (factorized : ∀ f o, joint (f ⊗ₜ[ℂ] o) = ω f * σ o)
    (minus plus : List F) (m p effect : O) :
    joint (star (minus.prod ⊗ₜ[ℂ] m) * ((1:F) ⊗ₜ[ℂ] effect) * (plus.prod ⊗ₜ[ℂ] p)) =
      ω (((minus.map star).reverse ++ plus).prod) * σ (star m * effect * p) := by
  have adj (word : List F) : star word.prod = (word.map star).reverse.prod := by
    induction word with
    | nil => simp
    | cons f fs ih => simp [ih]
  simp only [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    factorized, adj, List.prod_append]

/-- An allowable cut is specified by the number of entries on the bra side. -/
def OneFold {T : Type*} [Preorder T] (word : List T) : Prop :=
  ∃ k ≤ word.length, (word.take k).Pairwise (· ≤ ·) ∧ (word.drop k).Pairwise (· ≥ ·)

theorem branch_time_order {T : Type*} [Preorder T] (minus plus : List T)
    (hm : minus.Pairwise (· ≥ ·)) (hp : plus.Pairwise (· ≥ ·)) :
    OneFold (minus.reverse ++ plus) := by
  refine ⟨minus.reverse.length, by simp, ?_, ?_⟩
  · simpa using hm.reverse
  · simpa using hp

theorem alternating_excluded {T : Type*} [LinearOrder T] {e l : T} (hl : e < l) :
    ¬ OneFold [e,l,e,l] ∧ ¬ OneFold [l,e,l,e] := by
  constructor <;> rintro ⟨k, hk, left, right⟩ <;>
    change k ≤ 4 at hk <;> interval_cases k <;>
    simp_all [List.pairwise_cons, hl.not_ge]

#print axioms orthogonal_spectators
#print axioms finite_gate_expansion
#print axioms one_pass_coefficient
#print axioms branch_time_order
#print axioms alternating_excluded
end DeSitter.S3
