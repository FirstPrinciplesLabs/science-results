import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real Set
namespace DeSitter.Cond.C09
noncomputable section

/-- Coordinate-space action of Π S_{−x} Π on a word, with the outermost
(leftmost) label first. The empty word acts on the half-line. -/
def word (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], q => if 0 ≤ q then f q else 0
  | x :: xs, q => if 0 ≤ q then word f xs (q+x) else 0

/-- Largest downward excursion among the partial sums, including zero. -/
def edge : List ℝ → ℝ
  | [] => 0
  | x :: xs => max 0 (edge xs - x)

theorem edge_le_iff_prefixes (xs : List ℝ) (q : ℝ) :
    edge xs ≤ q ↔ ∀ u v : List ℝ, xs = u ++ v → 0 ≤ q + u.sum := by
  induction xs generalizing q with
  | nil =>
    constructor
    · intro h u v he
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      simpa [edge] using h
    · intro h; simpa [edge] using h [] [] rfl
  | cons x xs ih =>
    simp only [edge, max_le_iff, sub_le_iff_le_add, ih]
    constructor
    · rintro ⟨h0, h⟩ u v he
      cases u with
      | nil => simpa using h0
      | cons y u =>
        obtain ⟨rfl, he'⟩ := List.cons.inj he
        simpa [List.sum_cons, add_assoc] using h u v he'
    · intro h
      refine ⟨by simpa using h [] (x::xs) rfl, ?_⟩
      intro u v he
      simpa [List.sum_cons, add_assoc] using h (x::u) v (by simp [he])

theorem word_apply (xs : List ℝ) (q : ℝ) (f : ℝ → ℝ) :
    word f xs q = if edge xs ≤ q then f (q+xs.sum) else 0 := by
  induction xs generalizing q with
  | nil => simp [word, edge]
  | cons x xs ih =>
    simp only [word, ih, edge, max_le_iff, sub_le_iff_le_add, List.sum_cons, add_assoc]
    split_ifs <;> simp_all

def packet (a q : ℝ) := sqrt (2*a) * exp (-a*q)

theorem ordered_overlap (a : ℝ) (ha : 0 < a) (xs : List ℝ) :
    (∫ q, packet a q * word (packet a) xs q) =
      exp (-a * xs.sum - 2*a*edge xs) := by
  have point : (fun q => packet a q * word (packet a) xs q) =
      (Ici (edge xs)).indicator
        (fun q => (2*a*exp (-a*xs.sum)) * exp ((-(2*a))*q)) := by
    funext q
    rw [word_apply]
    by_cases h : edge xs ≤ q
    · simp only [h, ite_true, indicator_of_mem (show q ∈ Ici (edge xs) from h)]
      simp only [packet]
      calc
        _ = (sqrt (2*a))^2 * (exp (-a*q) * exp (-a*(q+xs.sum))) := by ring
        _ = _ := by
          rw [sq_sqrt (by positivity), ← exp_add, mul_assoc (2*a), ← exp_add]
          congr 2
          ring
    · simp [h, indicator, mem_Ici]
  rw [point, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2*a) < 0)]
  have hne : a ≠ 0 := ne_of_gt ha
  calc
    _ = exp (-a * xs.sum) * exp (-(2*a) * edge xs) := by field_simp
    _ = _ := by rw [← exp_add]; congr 1; ring

#print axioms edge_le_iff_prefixes
#print axioms word_apply
#print axioms ordered_overlap
end
end DeSitter.Cond.C09
