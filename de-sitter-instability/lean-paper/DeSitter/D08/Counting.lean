import Mathlib.Algebra.Polynomial.Roots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace DeSitter.D08
open Polynomial

/-- Count the positive real roots with repetition, by partitioning the labelled crossings
by their parameter. A fibre can have arbitrarily many distinct labels. -/
theorem positive_roots_card_of_local_count {ι : Type*} [Fintype ι]
    (p : ℝ[X]) (e : ι → ℝ → ℝ)
    (hm : ∀ a : ℝ, 0 < a → p.rootMultiplicity a = Nat.card {i // e i a = 0}) :
    (p.roots.filter (0 < ·)).card = Nat.card {v : ι × ℝ // 0 < v.2 ∧ e v.1 v.2 = 0} := by
  classical
  let roots := p.roots.filter (0 < ·)
  have hmem {i : ι} {a : ℝ} (ha : 0 < a) (hi : e i a = 0) : a ∈ roots.toFinset := by
    have : Nonempty {j // e j a = 0} := ⟨⟨i, hi⟩⟩
    have hpos : 0 < Nat.card {j // e j a = 0} := Nat.card_pos
    rw [← hm a ha, ← p.count_roots] at hpos
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.count_pos.mp hpos, ha⟩)
  let split : {v : ι × ℝ // 0 < v.2 ∧ e v.1 v.2 = 0} ≃
      (Σ a : ↥roots.toFinset, {i // e i a.1 = 0}) :=
    { toFun := fun ⟨⟨i,a⟩, ha, hi⟩ => ⟨⟨a, hmem ha hi⟩, ⟨i, hi⟩⟩
      invFun := fun ⟨a,i⟩ => ⟨(i.1,a.1), (Multiset.mem_filter.mp
        (Multiset.mem_toFinset.mp a.2)).2, i.2⟩
      left_inv := by rintro ⟨⟨i, a⟩, ha, hi⟩; rfl
      right_inv := by rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩; rfl }
  rw [Nat.card_congr split, Nat.card_sigma, Finset.sum_coe_sort roots.toFinset (fun a : ℝ => Nat.card {i // e i a = 0})]
  change roots.card = _
  rw [← roots.toFinset_sum_count_eq]
  apply Finset.sum_congr rfl
  intro a ha
  have hpos := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  exact (Multiset.count_filter_of_pos hpos).trans ((p.count_roots (a := a)).trans (hm a hpos))

#print axioms positive_roots_card_of_local_count
end DeSitter.D08
