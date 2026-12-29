-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace Neck

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! A single convergent majorant controls the expansions at all nearby centers. -/

private theorem changeOrigin_bound (p : FormalMultilinearSeries ℝ E F)
    {δ r : ℝ≥0} (h : (δ : ℝ≥0∞) + r < p.radius) :
    ∃ C : ℝ≥0, ∀ y : E, ‖y‖₊ ≤ δ → ∀ k, ‖p.changeOrigin y k‖₊ * r ^ k ≤ C := by
  let b (k : ℕ) := ∑' s : Σ l : ℕ, {s : Finset (Fin (k + l)) // s.card = l},
    ‖p (k + s.1)‖₊ * δ ^ s.1
  have hb : Summable fun k => b k * r ^ k := by
    simpa only [b, NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ h)).2
  refine ⟨∑' k, b k * r ^ k, fun y hy k => ?_⟩
  have hδ : (δ : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt h
  have hy' := (ENNReal.coe_le_coe.mpr hy).trans_lt hδ
  refine le_trans ?_ (hb.le_tsum' k)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (p.nnNorm_changeOrigin_le k hy').trans ?_
  exact (p.changeOriginSeries_summable_aux₂ hy' k).tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy s.1) (by positivity))
    (p.changeOriginSeries_summable_aux₂ hδ k)

variable {f : E → F}

private def BoundedExpansion (f : E → F) (x : E) (r C : ℝ≥0) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ E F, HasFPowerSeriesOnBall f p x r ∧
    ∀ n, ‖p n‖₊ * r ^ n ≤ C

private theorem BoundedExpansion.shrink {x : E} {r C r' C' : ℝ≥0}
    (h : BoundedExpansion f x r C) (hr' : 0 < r') (hr : r' ≤ r) (hC : C ≤ C') :
    BoundedExpansion f x r' C' := by
  obtain ⟨p, hp, hb⟩ := h
  refine ⟨p, hp.mono (ENNReal.coe_pos.mpr hr') (ENNReal.coe_le_coe.mpr hr), fun n => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr n)
    (by positivity)).trans ((hb n).trans hC)

variable [CompleteSpace F]

private theorem boundedExpansion_compact {s : Set E} (hs : IsCompact s)
    (ha : AnalyticOnNhd ℝ f s) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ C : ℝ≥0, ∀ x ∈ s, BoundedExpansion f x r C := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 0, by simp⟩
  · rintro u v huv ⟨r, hr, C, hv⟩
    exact ⟨r, hr, C, fun x hx => hv x (huv hx)⟩
  · rintro u v ⟨r, hr, C, hu⟩ ⟨t, ht, D, hv⟩
    have hrt := lt_min hr ht
    refine ⟨min r t, hrt, max C D, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hu x hx).shrink hrt (min_le_left _ _) (le_max_left _ _)
    · exact (hv x hx).shrink hrt (min_le_right _ _) (le_max_right _ _)
  · intro x hx
    obtain ⟨p, R, hp⟩ := ha x hx
    obtain ⟨δ, hδ, hδR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    obtain ⟨r, hr, hsum⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hδR
    obtain ⟨C, hC⟩ := changeOrigin_bound p (hsum.trans_le hp.r_le)
    refine ⟨Metric.eball x δ, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds x hδ),
      r, hr, C, fun y hy => ?_⟩
    have hy' : (‖y - x‖₊ : ℝ≥0∞) < δ := by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hy
      exact hy
    have hpy := hp.changeOrigin (hy'.trans hδR)
    rw [add_sub_cancel] at hpy
    refine ⟨_, hpy.mono (ENNReal.coe_pos.mpr hr) ?_, hC _ (ENNReal.coe_le_coe.mp hy'.le)⟩
    apply le_of_lt
    rw [lt_tsub_iff_right, add_comm]
    exact (add_le_add_left hy'.le _).trans_lt hsum

/-! Normalize the derivatives to have coefficients independent of any chosen expansion. -/

private theorem norm_taylor_apply {x : E} {R : ℝ≥0∞} {p : FormalMultilinearSeries ℝ E F}
    (hp : HasFPowerSeriesOnBall f p x R) {n : ℕ} (v : Fin n → E) :
    ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x v‖ ≤ ‖p n‖ * ∏ i, ‖v i‖ := by
  have hpos : (0 : ℝ) < n.factorial := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos,
    hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      refine ((p n).le_opNorm _).trans_eq ?_
      rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {g : K → E}

private def translationSeries (hg : Continuous g) (ha : ∀ t, AnalyticAt ℝ f (g t)) :
    FormalMultilinearSeries ℝ E C(K, F) := fun n =>
  let A : K → E [×n]→L[ℝ] F :=
    fun t => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f (g t)
  have hA : Continuous A := by
    have hd : Continuous (fun t => iteratedFDeriv ℝ n f (g t)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact ((ha t).contDiffAt.continuousAt_iteratedFDeriv le_rfl).comp hg.continuousAt
    exact hd.const_smul (n.factorial : ℝ)⁻¹
  { toFun := fun v => ⟨fun t => A t v, hA.eval_const v⟩
    map_update_add' := by
      intro _ v i x y
      exact ContinuousMap.ext fun t => (A t).map_update_add v i x y
    map_update_smul' := by
      intro _ v i c x
      exact ContinuousMap.ext fun t => (A t).map_update_smul v i c x
    cont := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (hA.comp continuous_snd).eval continuous_fst }

private theorem translationSeries_radius (hg : Continuous g) (ha : ∀ t, AnalyticAt ℝ f (g t))
    {r C : ℝ≥0} (hr : 0 < r) (hb : ∀ t, BoundedExpansion f (g t) r C) :
    (r : ℝ≥0∞) ≤ (translationSeries hg ha).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound_nnreal _ C
  intro n
  rw [← le_div_iff₀ (pow_pos hr n)]
  apply NNReal.coe_le_coe.mp
  apply ContinuousMultilinearMap.opNorm_le_bound (NNReal.coe_nonneg _)
  intro v
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  obtain ⟨p, hp, hp'⟩ := hb t
  have hn := (le_div_iff₀ (pow_pos hr n)).mpr (hp' n)
  exact (norm_taylor_apply hp v).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hn) (by positivity))

/-- Translating a compact family of points through the domain of an analytic function
gives an analytic germ with values in the space of continuous functions. -/
theorem exists_analyticAt_translate (hg : Continuous g) (ha : ∀ t, AnalyticAt ℝ f (g t)) :
    ∃ D : E → C(K, F), AnalyticAt ℝ D 0 ∧
      ∀ᶠ h in 𝓝 (0 : E), ∀ t, D h t = f (g t + h) := by
  have han : AnalyticOnNhd ℝ f (range g) := by
    rintro _ ⟨t, rfl⟩
    exact ha t
  obtain ⟨r, hr, C, hb⟩ := boundedExpansion_compact (isCompact_range hg) han
  have hr' := ENNReal.coe_pos.mpr hr
  let p := translationSeries hg ha
  have hrad : (r : ℝ≥0∞) ≤ p.radius :=
    translationSeries_radius hg ha hr (fun t => hb _ (mem_range_self t))
  refine ⟨p.sum, (p.hasFPowerSeriesOnBall (hr'.trans_le hrad)).analyticAt, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E) hr'] with h hh t
  obtain ⟨q, hq, _⟩ := hb _ (mem_range_self t)
  exact (hasSum_apply (p.hasSum (Metric.eball_subset_eball hrad hh)) t).unique
    (hq.hasSum_iteratedFDeriv hh)

/-- Joint analyticity along a compact slice gives analytic dependence in the sup norm
on a single parameter neighborhood, uniformly for all points of the slice. -/
theorem exists_analyticAt_graph_of_compact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} [CompactSpace s] {d : E → X → F} {z : E}
    (ha : ∀ θ ∈ s, AnalyticAt ℝ (Function.uncurry d) (z, θ)) :
    ∃ D : E → C(s, F), AnalyticAt ℝ D z ∧ ∀ᶠ w in 𝓝 z, ∀ θ, D w θ = d w θ := by
  let g : s → E × X := fun θ => (z, θ)
  have hg : Continuous g := continuous_const.prodMk continuous_subtypeVal
  obtain ⟨D, hD, hval⟩ :=
    exists_analyticAt_translate (f := Function.uncurry d) hg (fun θ => ha θ θ.property)
  let u : E → E × X := fun w => (w - z, 0)
  have hu : AnalyticAt ℝ u z := (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  have hu0 : u z = 0 := by simp [u]
  refine ⟨D ∘ u, hD.comp_of_eq hu hu0, ?_⟩
  have ht : Tendsto u (𝓝 z) (𝓝 0) := hu0 ▸ hu.continuousAt
  filter_upwards [ht.eventually hval] with w hw θ
  simpa [g, u, Function.uncurry] using hw θ

/-- Analytic dependence of the entire angle profile on the two real parameters. -/
theorem exists_analyticAt_graph {d : Param → ℝ → ℝ} {z : Param}
    (ha : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), AnalyticAt ℝ (Function.uncurry d) (z, θ)) :
    ∃ D : Param → C(Icc (0 : ℝ) (2 * Real.pi), ℝ), AnalyticAt ℝ D z ∧
      ∀ᶠ w in 𝓝 z, ∀ θ, D w θ = d w θ :=
  exists_analyticAt_graph_of_compact ha

end Neck
