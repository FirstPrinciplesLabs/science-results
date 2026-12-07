import DeSitter.M3.Stieltjes
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace DeSitter.M3


/-- F06. Project t+z onto s+3. Its real projection is bounded below by
t(Re(s)+3), even when the real part of z itself is negative. -/
theorem resolvent_band (s : ℂ) {S t : ℝ} (hs : 0≤s.re) (hS : ‖s‖≤S) (ht : 0<t) :
    let z := s*(s+3)
    (t:ℂ)+z ≠ 0 ∧ t/‖(t:ℂ)+z‖ ≤ sqrt (1+S^2/9) := by
  let z := s*(s+3)
  let w := s+3
  have ha : 0<s.re+3 := by linarith
  have hproj : t*(s.re+3) ≤ ‖(t:ℂ)+z‖*‖w‖ := calc
    _ ≤ (((t:ℂ)+z)*star w).re := by
      simp [z,w,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
      nlinarith [mul_nonneg hs (sq_nonneg (s.re+3)),mul_nonneg hs (sq_nonneg s.im)]
    _ ≤ ‖((t:ℂ)+z)*star w‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul,norm_star]
  have hnorm : 0 < ‖(t:ℂ)+z‖ := by
    by_contra! hn; have := le_antisymm hn (norm_nonneg _); rw [this,zero_mul] at hproj
    nlinarith [mul_pos ht ha]
  have hi : s.im^2 ≤ S^2 := by
    have hi := Complex.abs_im_le_norm s
    nlinarith [sq_abs s.im, sq_le_sq' (by linarith [abs_nonneg s.im] : -S ≤ |s.im|) (hi.trans hS)]
  let C := sqrt (1+S^2/9)
  have hC : C^2 = 1+S^2/9 := sq_sqrt (by positivity)
  have hn : ‖w‖^2 = (s.re+3)^2+s.im^2 := by simp [w,Complex.sq_norm,Complex.normSq_apply]; ring
  have hw : ‖w‖ ≤ (s.re+3)*C := by
    have hs2 : 9 ≤ (s.re+3)^2 := by nlinarith [sq_nonneg s.re]
    have hsq : ‖w‖^2 ≤ ((s.re+3)*C)^2 := by
      rw [mul_pow,hC,hn]; nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg S)]
    exact le_of_sq_le_sq hsq (mul_nonneg ha.le (sqrt_nonneg _))
  refine ⟨norm_pos_iff.mp hnorm,(div_le_iff₀ hnorm).mpr ?_⟩
  apply (le_of_mul_le_mul_right _ ha)
  nlinarith [mul_le_mul_of_nonneg_left hw hnorm.le]

private lemma weight_bound (s : ℂ) {S t : ℝ} (hs : 0≤s.re) (hS : ‖s‖≤S) (ht : 0<t) :
    let z := s*(s+3)
    let C := sqrt (1+S^2/9)
    ‖(z-10)*(z*((t:ℂ)+18)/((t:ℂ)+z))‖ ≤ ‖z-10‖*(‖z‖+‖18-z‖*(1+C)) := by
  let z := s*(s+3)
  let C := sqrt (1+S^2/9)
  change ‖(z-10)*(z*((t:ℂ)+18)/((t:ℂ)+z))‖ ≤ ‖z-10‖*(‖z‖+‖18-z‖*(1+C))
  obtain ⟨hne,hb⟩ := resolvent_band s hs hS ht
  change (t:ℂ)+z ≠ 0 at hne
  have e : z*((t:ℂ)+18)/((t:ℂ)+z) = z+(18-z)*(1-(t:ℂ)/((t:ℂ)+z)) := by
    field_simp [hne]; ring
  rw [e,norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖(t:ℂ)/((t:ℂ)+z)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa [norm_div,abs_of_pos ht,z,C] using add_le_add_right hb 1

/-- F06 on the original positive spectral measure. The four-node moment
dominates the full interpolation error, even with support down to zero. -/
theorem band_remainder (μ : Measure ℝ) (support : ∀ᵐ t ∂μ, 0<t)
    (moment : Integrable momentKernel μ) (s : ℂ) (S : ℝ) (hs : 0≤s.re) (hS : ‖s‖≤S) :
    let z := s*(s+3)
    let C := sqrt (1+S^2/9)
    let Z := S*(S+3)
    let R := fun t => z*(z-10)*remainderKernel t z
    Integrable R μ ∧ ‖∫ t, R t ∂μ‖ ≤ ((Z+10)*(Z+(18+Z)*(1+C)))*(∫ t, momentKernel t ∂μ) := by
  let z := s*(s+3)
  let C := sqrt (1+S^2/9)
  let Z := S*(S+3)
  let K := ‖z-10‖*(‖z‖+‖18-z‖*(1+C))
  have pt (t : ℝ) (ht : 0<t) : ‖z*(z-10)*remainderKernel t z‖ ≤ K*momentKernel t := by
    have h18 : (t:ℂ)+18 ≠ 0 := by exact_mod_cast (show t+18 ≠ 0 by linarith)
    have eq : z*(z-10)*remainderKernel t z =
        ((z-10)*(z*((t:ℂ)+18)/((t:ℂ)+z)))*(momentKernel t : ℂ) := by
      dsimp [remainderKernel,momentKernel]; push_cast
      have h4 : (t:ℂ)+4 ≠ 0 := by exact_mod_cast (show t+4 ≠ 0 by linarith)
      have h10 : (t:ℂ)+10 ≠ 0 := by exact_mod_cast (show t+10 ≠ 0 by linarith)
      field_simp [h18,h4,h10,(Complex.ofReal_ne_zero.mpr ht.ne'),(resolvent_band s hs hS ht).1]
    have pos : 0≤momentKernel t := by dsimp [momentKernel]; positivity
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right (weight_bound s hs hS ht) pos
  have dom := moment.const_mul K
  have maj := support.mono fun t ht => pt t ht
  have integ : Integrable (fun t => z*(z-10)*remainderKernel t z) μ :=
    dom.mono' (by apply Measurable.aestronglyMeasurable; unfold remainderKernel; fun_prop) maj
  refine ⟨integ,?_⟩
  have h := norm_integral_le_of_norm_le dom maj
  rw [integral_const_mul K] at h
  apply h.trans
  have mp := integral_nonneg_of_ae (support.mono fun t ht => show 0 ≤ momentKernel t by dsimp [momentKernel]; positivity)
  apply mul_le_mul_of_nonneg_right _ mp
  have hz : ‖z‖ ≤ Z := by
    dsimp [z,Z]; rw [norm_mul]
    apply mul_le_mul hS _ (norm_nonneg _) ((norm_nonneg _).trans hS)
    exact (norm_add_le _ _).trans (by norm_num; linarith)
  have h10 : ‖z-10‖ ≤ Z+10 := (norm_sub_le _ _).trans (by norm_num; linarith)
  have h18 : ‖18-z‖ ≤ 18+Z := (norm_sub_le _ _).trans (by norm_num; linarith)
  change K ≤ (Z+10)*(Z+(18+Z)*(1+C))
  have nonneg : 0≤S := (norm_nonneg s).trans hS
  have zpos : 0 ≤ Z := by dsimp [Z]; positivity
  dsimp [K]; gcongr

#print axioms resolvent_band
#print axioms band_remainder
end DeSitter.M3
