import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace DeSitter.Top10.Stress
open Complex ComplexConjugate
noncomputable section

-- Polarization with the second solution either u or its conjugate gives F or E.
def energy (u v p q k : ℂ) := p*q + k*u*v
def pressure (u v p q b m : ℂ) := p*q - (b/3+m)*u*v

theorem mode_balance {u v p q b : ℝ → ℂ} {t : ℝ} (h m : ℂ)
    (hu : HasDerivAt u (p t) t) (hv : HasDerivAt v (q t) t)
    (hp : HasDerivAt p (-3*h*p t-(b t+m)*u t) t)
    (hq : HasDerivAt q (-3*h*q t-(b t+m)*v t) t)
    (hb : HasDerivAt b (-2*h*b t) t) :
    HasDerivAt (fun τ => energy (u τ) (v τ) (p τ) (q τ) (b τ+m))
      (-3*h*(energy (u t) (v t) (p t) (q t) (b t+m) +
        pressure (u t) (v t) (p t) (q t) (b t) m)) t := by
  convert (hp.mul hq).add (((hb.add_const m).mul hu).mul hv) using 1 <;>
    first | rfl | simp [energy, pressure]; ring

-- V is the product of the other two legs. The polynomial form works without dividing by u.
theorem leg_source (u p V A : ℂ) (k a G : ℝ)
    (hw : (a:ℂ)*(u*conj p-conj u*p)=I) :
    let U := u*V
    let Ad := (G*a:ℝ)*conj U
    let Bd := -(G*a:ℝ)*V*conj u*A
    let E := energy u (conj u) p (conj p) k
    let F := energy u u p p k
    E.re * (Ad * conj A).re + (F * Bd).re = -G*(A*p*V).im := by
  dsimp [energy]
  have he : ((p * conj p + (k:ℂ) * u * conj u).re : ℂ) =
      p * conj p + (k:ℂ) * u * conj u := by
    apply Complex.ext
    · simp
    · simp [Complex.mul_im, Complex.mul_re]
      ring
  have eqn : (p * conj p + (k:ℂ)*u*conj u) * ((G*a:ℝ) * (u*V)*A) +
      (p*p+(k:ℂ)*u*u)*(-(G*a:ℝ)*V*conj u*A) = (G:ℂ)*I*(A*p*V) := by
    push_cast
    linear_combination (G:ℂ)*A*p*V * hw
  have r := congrArg Complex.re eqn
  rw [← he] at r
  simp [Complex.mul_re, Complex.mul_im, map_mul] at r ⊢
  linear_combination r

-- E,e are the real number-channel coefficients and F,f the complex pair coefficients.
-- The balance and source premises below are exactly the two leg lemmas above.
theorem triangle_ward {t h d g' : ℝ} (G : ℝ → ℝ) (A U : ℝ → ℂ)
    (E e : Fin 3 → ℝ → ℝ) (F f B : Fin 3 → ℝ → ℂ)
    (Ad Ud : ℂ) (Bd : Fin 3 → ℂ) (leg : Fin 3 → ℂ)
    (hG : HasDerivAt G g' t) (hA : HasDerivAt A Ad t) (hU : HasDerivAt U Ud t)
    (hB : ∀ i, HasDerivAt (B i) (Bd i) t)
    (hE : ∀ i, HasDerivAt (E i) (-3*h*(E i t+e i t)) t)
    (hF : ∀ i, HasDerivAt (F i) (-3*(h:ℂ)*(F i t+f i t)) t)
    (hs : ∀ i, E i t * (Ad*conj (A t)).re + (F i t*Bd i).re =
      -G t*(A t*leg i).im) (hlegs : Ud = ∑ i, leg i) (hreal : (Ad*U t).im=0) :
    let rho := fun τ => d/12*((∑ i, (E i τ*normSq (A τ)/2+(F i τ*B i τ).re)) +
      G τ*(A τ*U τ).im)
    let P := d/12*((∑ i, (e i t*normSq (A t)/2+(f i t*B i t).re)) - G t*(A t*U t).im)
    HasDerivAt rho (d*g'*(A t*U t).im/12-3*h*(rho t+P)) t := by
  dsimp only
  have ar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hA
  have ai := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hA
  have hn : HasDerivAt (fun τ => normSq (A τ)) (2*(Ad*conj (A t)).re) t := by
    convert (ar.mul ar).add (ai.mul ai) using 1 <;> first | rfl | simp [Complex.mul_re]; ring
  have hleg (i : Fin 3) := (((hE i).mul hn).div_const 2).add
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hF i).mul (hB i)))
  have hI := hG.mul (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hA.mul hU))
  have hall := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hleg i)).add hI).const_mul (d/12)
  convert hall using 1 <;> try rfl
  simp only [Fin.sum_univ_three, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.add_re, Complex.add_im, hreal, zero_add, hlegs, mul_add]
  
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.add_re, Complex.add_im] at s0 s1 s2 ⊢
  linear_combination -d/12 * s0 - d/12 * s1 - d/12 * s2

abbrev Modes := Fin 3 → ℝ → ℂ
def product (u : Modes) (t : ℝ) := u 0 t*u 1 t*u 2 t
def other (u : Modes) (i : Fin 3) (t : ℝ) := u (i+1) t*u (i+2) t

/-- Each of the three legs contributes a number and pair term. -/
def freeStress (form : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (u p B : Modes) (A : ℝ → ℂ)
    (t : ℝ) (k : Fin 3 → ℝ) :=
  ∑ i, ((form (u i t) (conj (u i t)) (p i t) (conj (p i t)) (k i)).re*normSq (A t)/2 +
    (form (u i t) (u i t) (p i t) (p i t) (k i)*B i t).re)

private theorem conj_deriv {u : ℝ → ℂ} {t : ℝ} {v : ℂ} (h : HasDerivAt u v t) :
    HasDerivAt (fun τ => conj (u τ)) (conj v) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

set_option maxHeartbeats 1600000 in
/-- Finite-cutoff triangle, directly from the ODEs. The real number a3 is a(t)^3
and b is the squared physical momentum. Bd uses the polynomial spectator form. -/
theorem prepared_triangle (u p B : Modes) (b : Fin 3 → ℝ → ℝ) (G : ℝ → ℝ) (A : ℝ → ℂ)
    (t h a3 m d g' : ℝ) (hG : HasDerivAt G g' t)
    (hu : ∀ i, HasDerivAt (u i) (p i t) t)
    (hp : ∀ i, HasDerivAt (p i) (-3*(h:ℂ)*p i t-((b i t:ℂ)+m)*u i t) t)
    (hb : ∀ i, HasDerivAt (b i) (-2*h*b i t) t)
    (hw : ∀ i, (a3:ℂ)*(u i t*conj (p i t)-conj (u i t)*p i t)=I)
    (hA : HasDerivAt A ((G t*a3:ℝ)*conj (product u t)) t)
    (hB : ∀ i, HasDerivAt (B i) (-(G t*a3:ℝ)*other u i t*conj (u i t)*A t) t) :
    let rho := fun τ => d/12*(freeStress energy u p B A τ (fun i => b i τ+m) +
      G τ*(A τ*product u τ).im)
    let P := d/12*(freeStress (fun v w l r k => pressure v w l r k m) u p B A t
      (fun i => b i t) - G t*(A t*product u t).im)
    HasDerivAt rho (d*g'*(A t*product u t).im/12-3*h*(rho t+P)) t := by
  let E := fun i τ => (energy (u i τ) (conj (u i τ)) (p i τ) (conj (p i τ)) ((b i τ:ℂ)+m)).re
  let e := fun i τ => (pressure (u i τ) (conj (u i τ)) (p i τ) (conj (p i τ)) (b i τ) m).re
  let F := fun i τ => energy (u i τ) (u i τ) (p i τ) (p i τ) ((b i τ:ℂ)+m)
  let f := fun i τ => pressure (u i τ) (u i τ) (p i τ) (p i τ) (b i τ) m
  have hb' i : HasDerivAt (fun τ => (b i τ:ℂ)) (-2*(h:ℂ)*b i t) t := by
    exact_mod_cast (hb i).ofReal_comp
  have hE i : HasDerivAt (E i) (-3*h*(E i t+e i t)) t := by
    have hc := conj_deriv (hp i)
    simp only [map_sub,map_mul,map_neg,map_ofNat,map_add,Complex.conj_ofReal] at hc
    have hbal := mode_balance (v := fun τ => conj (u i τ)) (q := fun τ => conj (p i τ)) (b := fun τ => (b i τ:ℂ)) (h:ℂ) (m:ℂ) (hu i) (conj_deriv (hu i)) (hp i) hc (hb' i)
    simpa [E,e,Function.comp_def,Complex.mul_re,Complex.mul_im] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hbal
  have hF i : HasDerivAt (F i) (-3*(h:ℂ)*(F i t+f i t)) t :=
    mode_balance _ _ (hu i) (hu i) (hp i) (hp i) (hb' i)
  have same (i : Fin 3) : product u t = u i t*other u i t := by
    fin_cases i <;> simp [product,other,Fin.reduceFinMk] <;> ring
  have hU : HasDerivAt (product u) (∑ i, p i t*other u i t) t := by
    convert ((hu 0).mul (hu 1)).mul (hu 2) using 1 <;> first | rfl |
      simp [Fin.sum_univ_three,other]; ring
  have hs i := leg_source (u i t) (p i t) (other u i t) (A t) (b i t+m) a3 (G t) (hw i)
  simp only [← same,Complex.ofReal_add] at hs
  have hr : (((G t*a3:ℝ):ℂ)*conj (product u t)*product u t).im=0 := by
    simp [Complex.mul_re,Complex.mul_im]; ring
  simpa only [freeStress,Complex.ofReal_add,E,e,F,f] using
    triangle_ward (h := h) (d := d) G A (product u) E e F f B _ _ _
      (fun i => p i t*other u i t) hG hA hU hB hE hF (fun i => by simpa only [← mul_assoc] using hs i) rfl hr

/-- Sum the triangle identities with one common cutoff. At a fixed switch
(g'=0), setting the last term to zero gives the FLRW conservation equation. -/
theorem common_cutoff {ι : Type*} (cut : Finset ι) (ρ : ι → ℝ → ℝ)
    (P d imAU : ι → ℝ) (t h g' : ℝ)
    (hr : ∀ i ∈ cut, HasDerivAt (ρ i) (d i*g'*imAU i/12-3*h*(ρ i t+P i)) t) :
    HasDerivAt (fun τ => ∑ i ∈ cut, ρ i τ)
      (g'*(∑ i ∈ cut, d i*imAU i/12)-3*h*((∑ i ∈ cut, ρ i t)+∑ i ∈ cut, P i)) t ∧
    (g'=0 → deriv (fun τ => ∑ i ∈ cut, ρ i τ) t +
      3*h*((∑ i ∈ cut, ρ i t)+∑ i ∈ cut, P i) = 0) := by
  have hd := HasDerivAt.fun_sum hr
  have heq : (∑ i ∈ cut, (d i*g'*imAU i/12-3*h*(ρ i t+P i))) =
      g'*(∑ i ∈ cut, d i*imAU i/12)-3*h*((∑ i ∈ cut, ρ i t)+∑ i ∈ cut, P i) := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hd
  refine ⟨hd,?_⟩
  intro hzero
  rw [hd.deriv,hzero]; ring

#print axioms common_cutoff
#print axioms prepared_triangle
#print axioms mode_balance
#print axioms leg_source
#print axioms triangle_ward
end
end DeSitter.Top10.Stress
