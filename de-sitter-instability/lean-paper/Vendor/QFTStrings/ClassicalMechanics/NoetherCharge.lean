/- Vendored from Xingyang Yu's QFTStrings library.
   Original path: QFTStrings/ClassicalMechanics/NoetherCharge.lean -/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-dimensional Noether charge with a boundary term

Time, position, and velocity are real. The symmetry is a vertical, time-dependent
coordinate displacement with fixed time. Euler–Lagrange dynamics is an explicit input.
This is a coordinate specialization, not a theorem about general fields or actions.
-/

noncomputable section
namespace QFTStrings.ClassicalMechanics.NoetherCharge

abbrev ScalarField := ℝ → ℝ → ℝ
abbrev Lagrangian := ℝ → ℝ → ℝ → ℝ

/-- Genuine time derivative of a coordinate field, with position held fixed. -/
def partialTime (F : ScalarField) (t x : ℝ) : ℝ := deriv (fun s => F s x) t
/-- Genuine position derivative of a coordinate field, with time held fixed. -/
def partialPosition (F : ScalarField) (t x : ℝ) : ℝ := deriv (F t) x
/-- Genuine position derivative of a Lagrangian, with time and velocity fixed. -/
def Lq (L : Lagrangian) (t x v : ℝ) : ℝ := deriv (fun y => L t y v) x
/-- Genuine velocity derivative of a Lagrangian, with time and position fixed. -/
def Lv (L : Lagrangian) (t x v : ℝ) : ℝ := deriv (L t x) v
/-- Velocity of a real trajectory. -/
def velocity (q : ℝ → ℝ) (t : ℝ) : ℝ := deriv q t
/-- Canonical momentum evaluated on a trajectory. -/
def momentum (L : Lagrangian) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Lv L t (q t) (velocity q t)
/-- Boundary-corrected Noether charge. -/
def charge (L : Lagrangian) (q : ℝ → ℝ) (ξ B : ScalarField) (t : ℝ) : ℝ :=
  momentum L q t * ξ t (q t) - B t (q t)

/-- Off-shell infinitesimal symmetry: independent time, position and velocity. -/
def OffShellSymmetry (L : Lagrangian) (ξ B : ScalarField) : Prop :=
  ∀ t x v, Lq L t x v * ξ t x + Lv L t x v *
    (partialTime ξ t x + partialPosition ξ t x * v) =
    partialTime B t x + partialPosition B t x * v

/-- The total derivative uses the actual derivatives of both coordinate slices.
Joint differentiability at `(t,q t)` is sufficient; no smoothness beyond first order
is required. -/
theorem hasDerivAt_along (F : ScalarField) (q : ℝ → ℝ) (t : ℝ)
    (hF : DifferentiableAt ℝ (fun z : ℝ × ℝ => F z.1 z.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s => F s (q s))
      (partialTime F t (q t) + partialPosition F t (q t) * deriv q t) t := by
  let f : ℝ × ℝ → ℝ := fun z => F z.1 z.2
  let D := fderiv ℝ f (t, q t)
  have hf : HasFDerivAt f D (t, q t) := hF.hasFDerivAt
  have ht : HasDerivAt (fun s => F s (q t)) (D (1, 0)) t := by
    simpa [f, Function.comp_def] using
      hf.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q t)))
  have hx : HasDerivAt (fun x => F t x) (D (0, 1)) (q t) := by
    simpa [f, Function.comp_def] using
      hf.comp_hasDerivAt (q t) ((hasDerivAt_const (q t) t).prodMk (hasDerivAt_id (q t)))
  have hcurve : HasDerivAt (fun s => F s (q s)) (D (1, deriv q t)) t := by
    simpa [f, Function.comp_def] using
      hf.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hq.hasDerivAt)
  have hdecomp : D (1, deriv q t) = D (1, 0) + D (0, 1) * deriv q t := by
    calc
      D (1, deriv q t) = D ((1, 0) + (0, deriv q t)) := by simp
      _ = D (1, 0) + D (0, deriv q t) := map_add D _ _
      _ = D (1, 0) + D (0, 1) * deriv q t := by
        rw [show ((0 : ℝ), deriv q t) = deriv q t • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
        simp [smul_eq_mul, mul_comm]
  rw [hdecomp] at hcurve
  simpa [partialTime, partialPosition, ht.deriv, hx.deriv] using hcurve

/-- The position and velocity slices are jointly differentiable at every point;
thus `Lq` and `Lv` do not use the fallback value of `deriv` at a bad point. -/
def RegularLagrangian (L : Lagrangian) : Prop :=
  ∀ t x v, DifferentiableAt ℝ (fun z : ℝ × ℝ => L t z.1 z.2) (x, v)

/-- Regularity gives a genuine position slice derivative at each triple. -/
theorem regular_position_slice (L : Lagrangian) (hL : RegularLagrangian L)
    (t x v : ℝ) : DifferentiableAt ℝ (fun y => L t y v) x := by
  have hf := (hL t x v).hasFDerivAt
  have h := hf.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  simpa [Function.comp_def] using h.differentiableAt

/-- Regularity gives a genuine velocity slice derivative at each triple. -/
theorem regular_velocity_slice (L : Lagrangian) (hL : RegularLagrangian L)
    (t x v : ℝ) : DifferentiableAt ℝ (L t x) v := by
  have hf := (hL t x v).hasFDerivAt
  have h := hf.comp_hasDerivAt v
    ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  simpa [Function.comp_def] using h.differentiableAt

/-- Euler–Lagrange is supplied as a genuine derivative of momentum. -/
def EulerLagrange (L : Lagrangian) (q : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt (momentum L q) (Lq L t (q t) (velocity q t)) t

/-- The off-shell identity and the independent equation of motion make the
boundary-corrected charge constant to first order along any regular trajectory. -/
theorem charge_hasDerivAt_zero (L : Lagrangian) (q : ℝ → ℝ) (ξ B : ScalarField)
    (hL : RegularLagrangian L)
    (hsym : OffShellSymmetry L ξ B) (hEL : EulerLagrange L q)
    (hq : Differentiable ℝ q)
    (hξ : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => ξ z.1 z.2) (t, q t))
    (hB : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => B z.1 z.2) (t, q t))
    (t : ℝ) : HasDerivAt (charge L q ξ B) 0 t := by
  have hLq := regular_position_slice L hL t (q t) (velocity q t)
  have hLv := regular_velocity_slice L hL t (q t) (velocity q t)
  have hξc := hasDerivAt_along ξ q t (hξ t) (hq t)
  have hBc := hasDerivAt_along B q t (hB t) (hq t)
  have hQ := ((hEL t).mul hξc).sub hBc
  have hs := hsym t (q t) (velocity q t)
  have hv : Lv L t (q t) (velocity q t) = momentum L q t := rfl
  have hzero : Lq L t (q t) (velocity q t) * ξ t (q t) +
      momentum L q t * (partialTime ξ t (q t) +
      partialPosition ξ t (q t) * velocity q t) -
      (partialTime B t (q t) + partialPosition B t (q t) * velocity q t) = 0 := by
    rw [hv] at hs
    linarith
  convert hQ using 1
  · rfl
  · simpa only [velocity, mul_comm] using hzero.symm

/-- The corrected charge has derivative zero at every time. -/
theorem charge_deriv_zero (L : Lagrangian) (q : ℝ → ℝ) (ξ B : ScalarField)
    (hL : RegularLagrangian L)
    (hsym : OffShellSymmetry L ξ B) (hEL : EulerLagrange L q)
    (hq : Differentiable ℝ q)
    (hξ : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => ξ z.1 z.2) (t, q t))
    (hB : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => B z.1 z.2) (t, q t))
    (t : ℝ) : deriv (charge L q ξ B) t = 0 :=
  (charge_hasDerivAt_zero L q ξ B hL hsym hEL hq hξ hB t).deriv

/-- The charge agrees at any two real times, including across zero. -/
theorem charge_const (L : Lagrangian) (q : ℝ → ℝ) (ξ B : ScalarField)
    (hL : RegularLagrangian L)
    (hsym : OffShellSymmetry L ξ B) (hEL : EulerLagrange L q)
    (hq : Differentiable ℝ q)
    (hξ : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => ξ z.1 z.2) (t, q t))
    (hB : ∀ t, DifferentiableAt ℝ (fun z : ℝ × ℝ => B z.1 z.2) (t, q t))
    (s t : ℝ) : charge L q ξ B s = charge L q ξ B t := by
  apply is_const_of_deriv_eq_zero
  · intro u
    exact (charge_hasDerivAt_zero L q ξ B hL hsym hEL hq hξ hB u).differentiableAt
  · exact charge_deriv_zero L q ξ B hL hsym hEL hq hξ hB

/-- A free particle of positive mass. The formulas below actually work for any real mass. -/
def freeL (m : ℝ) : Lagrangian := fun _ _ v => m * v ^ 2 / 2
/-- Spatial translation has no boundary term. -/
def translation : ScalarField := fun _ _ => 1
/-- Vanishing boundary term for translation. -/
def zeroBoundary : ScalarField := fun _ _ => 0
/-- Infinitesimal Galilean boost at fixed time. -/
def boost : ScalarField := fun t _ => t
/-- The genuine boost boundary term, essential for the conserved charge. -/
def boostBoundary (m : ℝ) : ScalarField := fun _ x => m * x

@[simp] theorem freeL_Lq (m t x v : ℝ) : Lq (freeL m) t x v = 0 := by
  simp [Lq, freeL]

@[simp] theorem freeL_Lv (m t x v : ℝ) : Lv (freeL m) t x v = m * v := by
  have h : HasDerivAt (fun w : ℝ => m * w ^ 2 / 2) (m * v) v := by
    simpa [div_eq_mul_inv, Pi.pow_apply, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id v).pow 2).const_mul m).div_const 2
  exact h.deriv

@[simp] theorem translation_time (t x : ℝ) : partialTime translation t x = 0 := by
  simp [partialTime, translation]
@[simp] theorem translation_position (t x : ℝ) : partialPosition translation t x = 0 := by
  change deriv (fun _ : ℝ => (1 : ℝ)) x = 0
  exact deriv_const x 1
@[simp] theorem zeroBoundary_time (t x : ℝ) : partialTime zeroBoundary t x = 0 := by
  simp [partialTime, zeroBoundary]
@[simp] theorem zeroBoundary_position (t x : ℝ) : partialPosition zeroBoundary t x = 0 := by
  change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
  exact deriv_const x 0
@[simp] theorem boost_time (t x : ℝ) : partialTime boost t x = 1 := by
  simp [partialTime, boost]
@[simp] theorem boost_position (t x : ℝ) : partialPosition boost t x = 0 := by
  change deriv (fun _ : ℝ => t) x = 0
  exact deriv_const x t
@[simp] theorem boostBoundary_time (m t x : ℝ) : partialTime (boostBoundary m) t x = 0 := by
  simp [partialTime, boostBoundary]
@[simp] theorem boostBoundary_position (m t x : ℝ) :
    partialPosition (boostBoundary m) t x = m := by
  exact (hasDerivAt_const_mul m).deriv

/-- All three free-particle variables are regular, not just the named trajectory. -/
theorem freeL_regular (m : ℝ) : RegularLagrangian (freeL m) := by
  intro t x v
  change DifferentiableAt ℝ (fun z : ℝ × ℝ => m * z.2 ^ 2 / 2) (x, v)
  fun_prop

/-- Translation satisfies the independent off-shell symmetry identity. -/
theorem freeL_translation_symmetry (m : ℝ) :
    OffShellSymmetry (freeL m) translation zeroBoundary := by
  intro t x v
  simp

/-- Boost is symmetric only after the nonzero boundary derivative is included. -/
theorem freeL_boost_symmetry (m : ℝ) :
    OffShellSymmetry (freeL m) boost (boostBoundary m) := by
  intro t x v
  simp

private theorem translation_regular (q : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => translation z.1 z.2) (t, q t) := by
  simp [translation]
private theorem zeroBoundary_regular (q : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => zeroBoundary z.1 z.2) (t, q t) := by
  simp [zeroBoundary]
private theorem boost_regular (q : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => boost z.1 z.2) (t, q t) := by
  simpa [boost] using (differentiableAt_fst (𝕜 := ℝ) (p := (t, q t)))
private theorem boostBoundary_regular (m : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => boostBoundary m z.1 z.2) (t, q t) := by
  simpa [boostBoundary] using
    ((differentiableAt_snd (𝕜 := ℝ) (p := (t, q t))).const_mul m)

/-- Actual call of the general theorem: momentum is conserved for any regular free path. -/
theorem free_translation_const (m : ℝ) (q : ℝ → ℝ)
    (hEL : EulerLagrange (freeL m) q) (hq : Differentiable ℝ q) (s t : ℝ) :
    m * velocity q s = m * velocity q t := by
  have h := charge_const (freeL m) q translation zeroBoundary
    (freeL_regular m) (freeL_translation_symmetry m) hEL hq
    (translation_regular q) (zeroBoundary_regular q) s t
  simpa [charge, momentum, translation, zeroBoundary] using h

/-- Actual call of the general theorem: the corrected boost charge is conserved. -/
theorem free_boost_const (m : ℝ) (q : ℝ → ℝ)
    (hEL : EulerLagrange (freeL m) q) (hq : Differentiable ℝ q) (s t : ℝ) :
    m * (s * velocity q s - q s) = m * (t * velocity q t - q t) := by
  have h := charge_const (freeL m) q boost (boostBoundary m)
    (freeL_regular m) (freeL_boost_symmetry m) hEL hq
    (boost_regular q) (boostBoundary_regular m q) s t
  dsimp [charge, momentum, boost, boostBoundary] at h
  simp only [freeL_Lv] at h
  nlinarith [h]

/-- One affine representative path with nonzero initial position. -/
def examplePath (t : ℝ) : ℝ := 1 + 2 * t

@[simp] theorem examplePath_velocity (t : ℝ) : velocity examplePath t = 2 := by
  have h : HasDerivAt examplePath 2 t := by
    have hd := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
    convert hd using 1
    · ext s; rfl
    · norm_num
  exact h.deriv

@[simp] theorem examplePath_momentum (t : ℝ) : momentum (freeL 3) examplePath t = 6 := by
  norm_num [momentum]

/-- The example satisfies the independent equation of motion with genuine `p'=0`. -/
theorem examplePath_EL : EulerLagrange (freeL 3) examplePath := by
  intro t
  have hp : momentum (freeL 3) examplePath = fun _ => (6 : ℝ) :=
    funext examplePath_momentum
  rw [hp]
  simpa using (hasDerivAt_const t (6 : ℝ))

theorem examplePath_regular : Differentiable ℝ examplePath := by
  intro t
  have hd := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
  have heq : (fun s : ℝ => (1 : ℝ) + 2 * s) = examplePath := rfl
  rw [← heq]
  exact hd.differentiableAt

/-- The actual derivative of the named momentum is zero. -/
theorem examplePath_momentum_deriv (t : ℝ) :
    deriv (momentum (freeL 3) examplePath) t = 0 := by
  exact (examplePath_EL t).deriv.trans (by simp)

/-- Translation charge is six everywhere, obtained through the general conservation call. -/
theorem example_translation_charge (t : ℝ) :
    charge (freeL 3) examplePath translation zeroBoundary t = 6 := by
  have hc := charge_const (freeL 3) examplePath translation zeroBoundary
    (freeL_regular 3) (freeL_translation_symmetry 3) examplePath_EL examplePath_regular
    (translation_regular examplePath) (zeroBoundary_regular examplePath) t 0
  simpa [charge, translation, zeroBoundary] using hc

/-- Corrected boost charge is minus three everywhere, from the same general theorem. -/
theorem example_boost_charge (t : ℝ) :
    charge (freeL 3) examplePath boost (boostBoundary 3) t = -3 := by
  have hc := charge_const (freeL 3) examplePath boost (boostBoundary 3)
    (freeL_regular 3) (freeL_boost_symmetry 3) examplePath_EL examplePath_regular
    (boost_regular examplePath) (boostBoundary_regular 3 examplePath) t 0
  simpa [charge, boost, boostBoundary, examplePath] using hc

/-- The boost boundary term starts nonzero. -/
theorem example_boundary_nonzero : boostBoundary 3 0 (examplePath 0) = 3 := by
  norm_num [boostBoundary, examplePath]

/-- It also varies along the path: its actual time derivative is six. -/
theorem example_boundary_deriv (t : ℝ) :
    deriv (fun s => boostBoundary 3 s (examplePath s)) t = 6 := by
  have h := hasDerivAt_along (boostBoundary 3) examplePath t
    (boostBoundary_regular 3 examplePath t) (examplePath_regular t)
  have hd := h.deriv
  simp only [boostBoundary_time, boostBoundary_position, zero_add] at hd
  have hv : deriv examplePath t = 2 := examplePath_velocity t
  rw [hv] at hd
  norm_num at hd ⊢
  exact hd

end QFTStrings.ClassicalMechanics.NoetherCharge
