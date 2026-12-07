import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open Real Filter Set MeasureTheory
open scoped Topology
namespace DeSitter.M4
noncomputable section

/-- g(λ)/√λ is the low-energy part of the density, extended by zero after
a sufficiently small cutoff. The density asymptotic gives g(0+) = c. -/
def lowLoad (g : ℝ → ℝ) (s : ℝ) := s^2 * ∫ y in Ioi (0:ℝ), g y/sqrt y/(y+s^2)

private theorem scaled_load (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    lowLoad g s /s = ∫ x in Ioi (0:ℝ), (2*g ((s*x)^2))*(1+x^2)⁻¹ := by
  let F := fun y => g y/sqrt y/(y+s^2)
  have sq := integral_comp_rpow_Ioi_of_pos (g := F) (by norm_num : (0:ℝ) < 2)
  norm_num [smul_eq_mul] at sq
  have scale := integral_comp_mul_left_Ioi' (fun x : ℝ => 2*x*F (x^2)) 0 hs
  simp only [mul_zero,smul_eq_mul] at scale
  unfold lowLoad
  change s^2*(∫ y in Ioi (0:ℝ), F y)/s = _
  rw [← sq,← scale]
  rw [show ∀ v : ℝ, s^2*(s*v)/s = s^2*v by intro; field_simp]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp [F]
  rw [sqrt_sq (mul_nonneg hs.le (le_of_lt hx))]
  field_simp [ne_of_gt (show 0 < x from hx),show (s*x)^2+s^2 ≠ 0 by positivity,
    show 1+x^2 ≠ 0 by positivity]
  ring

theorem ohmic_coefficient (g : ℝ → ℝ) {c D : ℝ} (hg : Measurable g)
    (control : ∀ y > 0, |g y| ≤ D) (edge : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s => lowLoad g s/s) (𝓝[>] 0) (𝓝 (π*c)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have pos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have h : Tendsto (fun s : ℝ => ∫ x, (2*g ((s*x)^2))*(1+x^2)⁻¹ ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, (2*c)*(1+x^2)⁻¹ ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => (2*D)*(1+x^2)⁻¹)
    · exact .of_forall fun s => by fun_prop
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [pos] with x hx
      have hpos : 0 < s := hs
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2),
        abs_of_pos (by positivity : 0 < (1+x^2)⁻¹)]
      gcongr
      exact control _ (by positivity)
    · exact integrable_inv_one_add_sq.integrableOn.const_mul _
    · filter_upwards [pos] with x hx
      have t : Tendsto (fun s : ℝ => (s*x)^2) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have h0 := ((continuous_id.mul continuous_const).pow 2 :
              Continuous (fun s : ℝ => (s*x)^2)).continuousAt (x := 0)
          simpa [ContinuousAt,Pi.pow_def,Pi.mul_def,id_def] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sq_pos_of_pos (mul_pos hs hx)
      exact ((edge.comp t).const_mul 2).mul_const _
  simp [μ,integral_const_mul] at h
  rw [show π*c = 2*c*(π/2) by ring]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (scaled_load g hs).symm

/-- A finite remaining measure separated from zero contributes o(s). -/
theorem away_load (ν : Measure ℝ) [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a)
    (support : ∀ᵐ y ∂ν, a ≤ y) :
    Tendsto (fun s : ℝ => ∫ y, s/(y+s^2) ∂ν) (𝓝[>] 0) (𝓝 0) := by
  conv_rhs => rw [← integral_zero ℝ ℝ (μ := ν)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1/a)
  · exact .of_forall fun s => ((measurable_const.div (measurable_id.add measurable_const)) : Measurable (fun y : ℝ => s/(y+s^2))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with s hs hs'
    filter_upwards [support] with y hy
    have hs₀ : 0 < s := hs
    have hy₀ := ha.trans_le hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ s/(y+s^2))]
    exact div_le_div₀ (by norm_num) hs'.le ha (by linarith [sq_nonneg s])
  · exact integrable_const _
  · filter_upwards [support] with y hy
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [Pi.div_def,Function.comp_def,id_def] using (continuousAt_id.div (continuousAt_const.add (continuousAt_id.pow 2))
      (by simpa using (ha.trans_le hy).ne') : ContinuousAt (fun s : ℝ => s/(y+s^2)) 0).tendsto

theorem linear_onset {ι : Type*} {l : Filter ι} (s δ response residual : ι → ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (nonzero : ∀ᶠ i in l, s i ≠ 0)
    (edge : Tendsto (fun i => response i/s i) l (𝓝 (π*c)))
    (higher : Tendsto (fun i => residual i/s i) l (𝓝 0))
    (root : ∀ᶠ i in l, a*δ i = response i+residual i) :
    Tendsto (fun i => s i/δ i) l (𝓝 (a/(π*c))) := by
  have hp : π*c+0 ≠ 0 := by positivity
  have h := tendsto_const_nhds.div (edge.add higher) hp (a := a)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [nonzero,root] with i hn hr
  change a/(response i/s i + residual i/s i) = _
  rw [← add_div,← hr]
  by_cases hd : δ i = 0
  · simp [hd]
  · field_simp

/-- Finite-cutoff statement directly for the supplied spectral density.
Only its one-sided asymptotic is used to pick the low-frequency cutoff. -/
theorem stieltjes_edge {Λ c : ℝ} (hΛ : 0 < Λ) (ρ : ℝ → ℝ) (hm : Measurable ρ)
    (hi : IntegrableOn ρ (Ioc 0 Λ))
    (edge : Tendsto (fun y => sqrt y * ρ y) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s : ℝ => (s^2 * ∫ y in Ioc (0:ℝ) Λ, ρ y/(y+s^2))/s)
      (𝓝[>] 0) (𝓝 (π*c)) := by
  have habs := continuous_abs.continuousAt.tendsto.comp edge
  obtain ⟨b,hb,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (habs.eventually_lt_const (lt_add_one |c|))
  let a := min b Λ
  have ha : 0 < a := lt_min hb hΛ
  have haΛ : a ≤ Λ := min_le_right _ _
  let g := (Ioc 0 a).indicator (fun y => sqrt y*ρ y)
  have hg : Measurable g := (continuous_sqrt.measurable.mul hm).indicator measurableSet_Ioc
  have low := ohmic_coefficient g hg (D := |c|+1) (fun y hy => by
    by_cases h : y ≤ a
    · have hmem : y ∈ Ioc 0 a := ⟨hy,h⟩
      simp only [g,indicator_of_mem hmem]
      exact (hbound ⟨hy,h.trans (min_le_left _ _)⟩).le
    · simp [g, h]; positivity)
    (edge.congr' (by
      filter_upwards [Ioc_mem_nhdsGT ha] with y hy
      simp [g,hy]))
  let μ := volume.restrict (Ioc a Λ)
  have hρ : Integrable ρ μ := hi.mono_set (Ioc_subset_Ioc_left ha.le)
  have tail : Tendsto (fun s : ℝ => ∫ y, s*(ρ y/(y+s^2)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun y => |ρ y|/a)
    · exact .of_forall fun s => (measurable_const.mul (hm.div
        (measurable_id.add measurable_const))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
          nhdsWithin_le_nhds] with s hs h1
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      have hy₀ : 0 < y := ha.trans hy.1
      have hs₀ : 0 < s := hs
      rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hs₀,abs_of_pos (by positivity : 0 < y+s^2)]
      calc
        _ ≤ 1*(|ρ y|/a) := mul_le_mul h1.le (div_le_div_of_nonneg_left (abs_nonneg _) ha
          (by linarith [hy.1,sq_nonneg s])) (by positivity) zero_le_one
        _ = _ := one_mul _
    · exact hρ.abs.div_const _
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      have hy₀ := ha.trans hy.1
      have cont : ContinuousAt (fun s : ℝ => s*(ρ y/(y+s^2))) 0 := by fun_prop (disch := positivity)
      simpa using cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have sum := low.add tail
  rw [add_zero] at sum
  apply sum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : 0 < s := hs
  have int : IntegrableOn (fun y => ρ y/(y+s^2)) (Ioc 0 Λ) := by
    apply (hi.abs.div_const (s^2)).mono' (hm.div (measurable_id.add measurable_const)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    have hy₀ : 0 < y := hy.1
    change |ρ y/(y+s^2)| ≤ _
    rw [abs_div,abs_of_pos (by positivity : 0 < y+s^2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hs₀) (by linarith)
  have low_eq : (∫ y in Ioi (0:ℝ), g y/sqrt y/(y+s^2)) =
      ∫ y in Ioc (0:ℝ) a, ρ y/(y+s^2) := by
    calc
      _ = ∫ y in Ioi (0:ℝ), (Ioc 0 a).indicator (fun y => ρ y/(y+s^2)) y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        have hy₀ : 0 < y := hy
        by_cases h : y ∈ Ioc 0 a
        · simp [g,h,(sqrt_pos.mpr hy₀).ne']
        · simp [g,h]
      _ = _ := by rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1)]
  have union := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
    (int.mono_set (Ioc_subset_Ioc_right haΛ)) (int.mono_set (Ioc_subset_Ioc_left ha.le))
  rw [Ioc_union_Ioc_eq_Ioc ha.le haΛ] at union
  dsimp [lowLoad,μ]
  rw [low_eq,integral_const_mul,union]
  field_simp

/-- For the scalar simple-mode pencil with stiffness −aδ and inertial
term m s², a small negative stiffness produces an actual positive root. -/
theorem scalar_bath_root {Λ c a : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (ha : 0 < a)
    (m : ℝ) (ρ : ℝ → ℝ) (hm : Measurable ρ) (hi : IntegrableOn ρ (Ioc 0 Λ))
    (edge : Tendsto (fun y => sqrt y*ρ y) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ s ∈ Ioc (0:ℝ) ((2*a/(π*c))*δ),
      -a*δ + m*s^2 + s^2*(∫ y in Ioc (0:ℝ) Λ, ρ y/(y+s^2)) = 0 := by
  let μ := volume.restrict (Ioc 0 Λ)
  let F := fun s : ℝ => m*s^2 + ∫ y, ρ y*(s^2/(y+s^2)) ∂μ
  have form (s : ℝ) : F s = m*s^2 + s^2*(∫ y in Ioc (0:ℝ) Λ, ρ y/(y+s^2)) := by
    dsimp [F,μ]
    rw [← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    ring
  have cont : Continuous F := by
    apply Continuous.add (by fun_prop)
    apply continuous_of_dominated (bound := fun y => |ρ y|)
    · intro s; exact (hm.mul (measurable_const.div (measurable_id.add measurable_const))).aestronglyMeasurable
    · intro s
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      have hy₀ : 0 < y := hy.1
      have hk : 0 ≤ s^2/(y+s^2) := by positivity
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
    · exact hi.abs
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      have hy₀ : 0 < y := hy.1
      exact continuous_const.mul ((continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity))
  have slope : Tendsto (fun s => F s/s) (𝓝[>] 0) (𝓝 (π*c)) := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul m
    have hh := h.add (stieltjes_edge hΛ ρ hm hi edge)
    simp only [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [id_eq,form]
    field_simp [ne_of_gt (show 0 < s from hs)]
  let K := 2*a/(π*c)
  have hK : 0 < K := by dsimp [K]; positivity
  have right : Tendsto (fun δ : ℝ => K*δ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero,id_eq] using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul K |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using mul_pos hK hδ
  have hp : 0 < π*c := by positivity
  filter_upwards [self_mem_nhdsWithin,(slope.comp right).eventually_const_lt
    (show π*c/2 < π*c by linarith)] with δ hd hfloor
  have hd₀ : 0 < δ := hd
  have hpos := mul_pos hK hd₀
  change π*c/2 < F (K*δ)/(K*δ) at hfloor
  rw [lt_div_iff₀ hpos] at hfloor
  have hz : F 0 = 0 := by simp [form]
  have heq : π*c/2*(K*δ) = a*δ := by dsimp [K]; field_simp
  obtain ⟨s,hs,hroot⟩ := intermediate_value_Icc hpos.le cont.continuousOn
    (show a*δ ∈ Icc (F 0) (F (K*δ)) from ⟨by rw [hz]; exact (mul_pos ha hd₀).le,by simpa only [heq] using hfloor.le⟩)
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; rw [hz] at hroot; linarith [mul_pos ha hd₀])
  refine ⟨s,⟨hs₀,hs.2⟩,?_⟩
  rw [form] at hroot
  linarith

#print axioms scalar_bath_root
#print axioms stieltjes_edge
#print axioms ohmic_coefficient
#print axioms away_load
#print axioms linear_onset
end
end DeSitter.M4
