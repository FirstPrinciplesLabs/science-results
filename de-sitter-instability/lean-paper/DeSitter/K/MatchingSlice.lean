import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace DeSitter.MatchingSlice

/-- A bound on every terminal partial dyadic shell of the combined signed charge
gives convergence through all integer cutoffs, with its geometric remainder.
The complete metric target also allows density and pressure to be audited together. -/
theorem cutoff_limit_of_shell_bound {α : Type*} [MetricSpace α] [CompleteSpace α]
    (Q : ℕ → α) {C r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (shell : ∀ j N : ℕ, 2 ^ j ≤ N → N ≤ 2 ^ (j + 1) →
      dist (Q N) (Q (2 ^ (j + 1))) ≤ C * r ^ j) :
    ∃ q, Tendsto Q atTop (𝓝 q) ∧ ∀ j N : ℕ, 2 ^ j ≤ N → N ≤ 2 ^ (j + 1) →
      dist (Q N) q ≤ C * r ^ j / (1 - r) := by
  let D := fun j : ℕ ↦ Q (2 ^ j)
  have step : ∀ j, dist (D j) (D (j + 1)) ≤ C * r ^ j :=
    fun j ↦ shell j _ le_rfl (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
  obtain ⟨q, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr step)
  have bound (j N : ℕ) (lo : 2 ^ j ≤ N) (hi : N ≤ 2 ^ (j + 1)) :
      dist (Q N) q ≤ C * r ^ j / (1 - r) := by
    calc
      dist (Q N) q ≤ dist (Q N) (D (j + 1)) + dist (D (j + 1)) q := dist_triangle _ _ _
      _ ≤ C * r ^ j + C * r ^ (j + 1) / (1 - r) :=
        add_le_add (shell j N lo hi) (dist_le_of_le_geometric_of_tendsto r C hr step hd _)
      _ = _ := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hr)]; ring
  refine ⟨q, ?_, bound⟩
  have log_top : Tendsto (Nat.log 2) atTop atTop := tendsto_atTop.2 fun j ↦
    (eventually_ge_atTop (2 ^ j)).mono fun _ h ↦ Nat.le_log_of_pow_le (by decide) h
  have vanish : Tendsto (fun j : ℕ ↦ C * r ^ j / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).const_mul C).div_const (1 - r)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(vanish.comp log_top).eventually_lt_const hε, eventually_ge_atTop 1] with N hN hpos
  exact lt_of_le_of_lt (bound (Nat.log 2 N) N (Nat.pow_log_le_self _ (Nat.ne_of_gt hpos))
    (Nat.lt_pow_succ_log_self (by decide) N).le) hN

#print axioms cutoff_limit_of_shell_bound

/-- After the switch, E01 integrates to `balance` with the source equal to the
integrated trace. Convergence at the matching slice plus uniform convergence
of this primitive transports the cutoff limit over the entire comparison epoch.
A zero limiting primitive gives a constant charge. -/
theorem transport_matching_charge {T : Type*} (Q primitive : ℕ → T → ℝ)
    (slice : T) (q : ℝ) (drift : T → ℝ)
    (balance : ∀ N t, Q N t = Q N slice + primitive N t)
    (matched : Tendsto (fun N ↦ Q N slice) atTop (𝓝 q))
    (trace_control : TendstoUniformly primitive drift atTop) :
    TendstoUniformly Q (fun t ↦ q + drift t) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have half := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp matched (ε / 2) half,
    Metric.tendstoUniformly_iff.mp trace_control (ε / 2) half] with N hslice htrace
  intro t
  rw [balance N t]
  calc
    dist (q + drift t) (Q N slice + primitive N t)
      ≤ dist q (Q N slice) + dist (drift t) (primitive N t) := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa only [dist_comm] using hslice) (htrace t)
    _ = ε := add_halves _

#print axioms transport_matching_charge

/-- Move the second derivative of the Wick square to an endpoint in the
integrated Ward identity. Here `velocity` denotes its first derivative.
The trace formula and Ward equation at the chosen time are hypotheses. -/
theorem trace_endpoint {charge weight velocity : ℝ → ℝ}
    {t α h m square interaction τ weightDot acceleration : ℝ}
    (ward : HasDerivAt charge (-α * weight t * τ) t)
    (hw : HasDerivAt weight weightDot t)
    (hv : HasDerivAt velocity acceleration t)
    (trace : τ = acceleration / 2 + 3 * h * velocity t / 2 - m ^ 2 * square - interaction) :
    HasDerivAt (fun s ↦ charge s + α / 2 * (weight s * velocity s))
      (α * ((weightDot - 3 * h * weight t) * velocity t / 2
        + weight t * (m ^ 2 * square + interaction))) t := by
  have formula : -α * weight t * τ +
      α / 2 * (weightDot * velocity t + weight t * acceleration) =
      α * ((weightDot - 3 * h * weight t) * velocity t / 2
        + weight t * (m ^ 2 * square + interaction)) := by rw [trace]; ring
  rw [← formula]
  exact HasDerivAt.add ward ((hw.mul hv).const_mul (α / 2))

#print axioms trace_endpoint

end DeSitter.MatchingSlice
