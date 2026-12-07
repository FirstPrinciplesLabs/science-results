import Vendor.Physlib.M1.OrderedEigenvalues
import DeSitter.Merge.DampingChecks

namespace DeSitter.M1
open Filter Module Metric
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def pencil (M C K : E →L[ℝ] E) (s : ℝ) := s^2 • M + s • C + K

variable {M C K : E →L[ℝ] E}
variable (hm : (M : E →ₗ[ℝ] E).IsSymmetric) (hc : (C : E →ₗ[ℝ] E).IsSymmetric)
  (hk : (K : E →ₗ[ℝ] E).IsSymmetric)

include hm hc hk in
theorem pencil_symmetric (s : ℝ) : ((pencil M C K s) : E →ₗ[ℝ] E).IsSymmetric :=
  ((hm.smul (c := s^2) rfl).add (hc.smul (c := s) rfl)).add hk

def ordered (i : Fin (finrank ℝ E)) (s : ℝ) :=
  (pencil_symmetric hm hc hk s).eigenvalues rfl i

private theorem pencil_form (s : ℝ) (v : E) :
    ⟪pencil M C K s v,v⟫_ℝ = s^2*⟪M v,v⟫_ℝ + s*⟪C v,v⟫_ℝ + ⟪K v,v⟫_ℝ := by
  simp [pencil, inner_add_left, real_inner_smul_left]

theorem ordered_continuous (i : Fin (finrank ℝ E)) : Continuous (ordered hm hc hk i) := by
  refine continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hP : Continuous (pencil M C K) := by unfold pencil; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hP.continuousAt (x := a)) ε hε
  refine ⟨δ,hδ,fun {s} hs => ?_⟩
  exact ((pencil_symmetric hm hc hk s).abs_eigenvalue_sub_eigenvalue_le_norm
    (pencil_symmetric hm hc hk a) rfl i).trans_lt (by simpa [dist_eq_norm] using hd hs)

variable (mass : ∀ v : E, v ≠ 0 → 0 < ⟪M v,v⟫_ℝ) (damp : ∀ v : E, 0 ≤ ⟪C v,v⟫_ℝ)

include mass damp in
theorem ordered_strict (i : Fin (finrank ℝ E)) : StrictMonoOn (ordered hm hc hk i) (Set.Ici 0) := by
  intro s hs t _ hst
  obtain ⟨V,dim,lo⟩ := (pencil_symmetric hm hc hk s).exists_submodule_forall_unit_eigenvalue_le_re_inner rfl i
  obtain ⟨v,hv,hu,hi⟩ := (pencil_symmetric hm hc hk t).exists_unit_vector_re_inner_le_eigenvalue rfl i V dim
  apply (lo v hv hu).trans_lt (lt_of_lt_of_le ?_ hi)
  change ⟪pencil M C K s v,v⟫_ℝ < ⟪pencil M C K t v,v⟫_ℝ
  rw [pencil_form,pencil_form]
  have hm' := mass v (by intro he; simp [he] at hu)
  have hst' : 0 < t^2-s^2 := by
    nlinarith [mul_pos (sub_pos.mpr hst) (show 0 < t+s by change 0 ≤ s at hs; linarith)]
  nlinarith [mul_pos hst' hm',mul_nonneg (sub_nonneg.mpr hst.le) (damp v)]

include mass damp in
theorem ordered_eventually_pos (i : Fin (finrank ℝ E)) :
    ∀ᶠ t : ℝ in atTop, 0 < ordered hm hc hk i t := by
  letI := FiniteDimensional.proper_rclike ℝ E
  let b := (pencil_symmetric hm hc hk 0).eigenvectorBasis rfl
  have hne : (sphere (0:E) 1).Nonempty := ⟨b i, by simp [b]⟩
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hne
    (f := fun v => ⟪M v,v⟫_ℝ) (by fun_prop)
  have hm' := mass u (by intro he; simp [he] at hu)
  filter_upwards [eventually_ge_atTop (max 1 ((‖K‖+1)/⟪M u,u⟫_ℝ))] with t ht
  let q := (pencil_symmetric hm hc hk t).eigenvectorBasis rfl i
  have hq : ‖q‖ = 1 := by simp [q]
  have low := hmin (show q ∈ sphere (0:E) 1 by simpa using hq)
  have hk' : |⟪K q,q⟫_ℝ| ≤ ‖K‖ := by
    have h := (norm_inner_le_norm (𝕜 := ℝ) (K q) q).trans (mul_le_mul_of_nonneg_right (K.le_opNorm q) (norm_nonneg _))
    simpa [hq] using h
  have hi := (pencil_symmetric hm hc hk t).apply_eigenvectorBasis rfl i
  have he : ⟪pencil M C K t q,q⟫_ℝ = ordered hm hc hk i t := by
    change ⟪((pencil M C K t : E →L[ℝ] E) : E →ₗ[ℝ] E) q,q⟫_ℝ = _
    rw [show ((pencil M C K t : E →L[ℝ] E) : E →ₗ[ℝ] E) q = _ from hi]
    simp [ordered,real_inner_smul_left,real_inner_self_eq_norm_sq,hq,q]
  rw [← he,pencil_form]
  have ht1 := (le_max_left _ _).trans ht
  have ht2 := (div_le_iff₀ hm').mp ((le_max_right _ _).trans ht)
  change ⟪M u,u⟫_ℝ ≤ ⟪M q,q⟫_ℝ at low
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (damp q),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr low),
    mul_nonneg (show 0 ≤ t^2-t by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht1)]) hm'.le,
    (abs_le.mp hk').1]

include mass damp in
theorem ordered_crossing_count :
    Nat.card {v : Fin (finrank ℝ E) × ℝ // 0 < v.2 ∧ ordered hm hc hk v.1 v.2 = 0} =
      Nat.card {i : Fin (finrank ℝ E) // ordered hm hc hk i 0 < 0} :=
  DeSitter.Merge.positive_crossing_count _ (fun i => (ordered_continuous hm hc hk i).continuousOn)
    (ordered_strict hm hc hk mass damp) fun i =>
      ((eventually_ge_atTop (0:ℝ)).and (ordered_eventually_pos hm hc hk mass damp i)).exists

#print axioms LinearMap.IsSymmetric.eigenvalue_mono
#print axioms LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
#print axioms ordered_continuous
#print axioms ordered_strict
#print axioms ordered_eventually_pos
#print axioms ordered_crossing_count
end
end DeSitter.M1
