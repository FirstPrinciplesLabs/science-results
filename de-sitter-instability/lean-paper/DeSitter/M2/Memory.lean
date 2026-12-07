import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Finset Real Set
namespace DeSitter.M2
variable {ι : Type*} [Fintype ι]

def generator (k : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :=
  ∑ j, k i j*(u j-u i)

/-- Detailed balance evaluated against a test function. Component indicators
and the evolving likelihood ratio will use the same Dirichlet form. -/
theorem dirichlet_balance (weight : ι → ℝ) (k : ι → ι → ℝ)
    (rev : ∀ i j, weight i*k i j=weight j*k j i) (u v : ι → ℝ) :
    2*∑ i, weight i*v i*generator k u i =
    -(∑ i, ∑ j, weight i*k i j*(v j-v i)*(u j-u i)) := by
  let J := fun i j => weight i*v i*(k i j*(u j-u i))
  have flip : (∑ i, ∑ j, J i j) = ∑ i, ∑ j, J j i := sum_comm
  conv_lhs => arg 2; simp only [generator,mul_sum]
  change 2*(∑ i, ∑ j, J i j) = _
  rw [two_mul]; nth_rw 2 [flip]
  rw [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  dsimp [J]
  linear_combination v j*(u j-u i)*(rev i j)

theorem component_weight (weight : ι → ℝ) (k : ι → ι → ℝ)
    (rev : ∀ i j, weight i*k i j=weight j*k j i) (c : ι → ℝ)
    (block : ∀ i j, k i j ≠ 0 → c i=c j)
    (u : ℝ → ι → ℝ) (flow : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => u s i) (generator k (u t) i) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : ∑ i, weight i*c i*u t i = ∑ i, weight i*c i*u 0 i := by
  let f (s : ℝ) := ∑ i, weight i*c i*u s i
  have df s (hs : 0 ≤ s) : HasDerivWithinAt f (∑ i, weight i*c i*generator k (u s) i) (Ici 0) s :=
    HasDerivWithinAt.fun_sum (fun i _ => (flow s hs i).const_mul (weight i*c i))
  apply constant_of_has_deriv_right_zero (f := f)
    (fun s hs => (df s hs.1).continuousWithinAt.mono Icc_subset_Ici_self) _ t ⟨ht,le_rfl⟩
  intro s hs
  have eq : ∑ i, weight i*c i*generator k (u s) i=0 := by
    have h := dirichlet_balance weight k rev (u s) c
    have zero (i j : ι) : weight i*k i j*(c j-c i)*(u s j-u s i)=0 := by
      by_cases hz : k i j=0
      · simp [hz]
      · simp [block i j hz]
    simp only [zero,sum_const_zero,neg_zero] at h
    linarith
  rw [←eq]
  exact (df s hs.1).mono (Ici_subset_Ici.mpr hs.1)

/-- The block spectral gap in variational form bounds the norm of any
block-centered solution. Block centering at later times follows from conservation. -/
theorem block_gap_decay {κ : Type*} [DecidableEq κ] (component : ι → κ)
    (weight : ι → ℝ) (_hweight : ∀ i, 0 < weight i) (k : ι → ι → ℝ)
    (rev : ∀ i j, weight i*k i j=weight j*k j i)
    (edge : ∀ i j, k i j ≠ 0 → component i=component j)
    (γ : ℝ) (_hγ : 0 < γ)
    (gap : ∀ v : ι → ℝ, (∀ b, ∑ i, weight i*(if component i=b then 1 else 0)*v i=0) →
      2*γ*(∑ i, weight i*v i^2) ≤ ∑ i, ∑ j, weight i*k i j*(v j-v i)^2)
    (u : ℝ → ι → ℝ) (flow : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => u s i) (generator k (u t) i) (Ici 0) t)
    (center : ∀ b, ∑ i, weight i*(if component i=b then 1 else 0)*u 0 i=0)
    {t : ℝ} (ht : 0 ≤ t) :
    √(∑ i, weight i*u t i^2) ≤ exp (-γ*t)*√(∑ i, weight i*u 0 i^2) := by
  let E := fun s => ∑ i, weight i*u s i^2
  let D := fun s => ∑ i, weight i*(2*u s i*generator k (u s) i)
  have hd s (hs : 0≤s) : HasDerivWithinAt E (D s) (Ici 0) s := by
    simpa [E,D] using HasDerivWithinAt.fun_sum (u := univ) fun i _ => ((flow s hs i).pow 2).const_mul (weight i)
  have bound s (hs : 0≤s) : D s+2*γ*E s ≤ 0 := by
    have g := gap (u s) fun b => (component_weight weight k rev
      (fun i => if component i=b then 1 else 0)
      (fun i j h => by rw [edge i j h]) u flow hs).trans (center b)
    have e := dirichlet_balance weight k rev (u s) (u s)
    have hD : D s=2*∑ i, weight i*u s i*generator k (u s) i := by
      dsimp [D]; rw [mul_sum]; apply sum_congr rfl; intros; ring
    rw [hD,e]
    simpa [E,pow_two,mul_assoc] using (show -(∑ i, ∑ j, weight i*k i j*(u s j-u s i)^2)+2*γ*(∑ i, weight i*u s i^2) ≤ 0 by linarith)
  let f := fun s => exp (2*γ*s)*E s
  have df s (hs : 0≤s) : HasDerivWithinAt f (exp (2*γ*s)*(D s+2*γ*E s)) (Ici 0) s := by
    convert (((hasDerivAt_id s).const_mul (2*γ)).exp.hasDerivWithinAt.mul (hd s hs)) using 1 <;> first | rfl | simp; ring
  have mono : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun s hs => (df s hs).continuousWithinAt)
    · intro s hs
      exact ((df s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((df s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (bound s (interior_subset hs))
  have h := mono (a := (0:ℝ)) (b := t) (by simp) ht ht
  change exp (2*γ*t)*E t ≤ exp (2*γ*0)*E 0 at h
  simp only [mul_zero,exp_zero,one_mul] at h
  have e : E t ≤ exp (-γ*t)^2*E 0 := by
    apply le_of_mul_le_mul_left (a := exp (2*γ*t)) _ (exp_pos _)
    rwa [← mul_assoc,sq,← exp_add,← exp_add,show 2*γ*t+(-γ*t+-γ*t)=0 by ring,exp_zero,one_mul]
  have sqr := Real.sqrt_le_sqrt e
  simpa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (exp_pos _).le,E] using sqr

#print axioms dirichlet_balance
#print axioms component_weight
#print axioms block_gap_decay
end DeSitter.M2
