-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace Neck

variable {gap : ℝ → ℝ} {U Z : Set Param}

/-- Interior propagates across overlapping analytic charts in a connected domain. -/
theorem LocalZero.interior_eq_empty (hz : LocalZero U Z) (hc : IsPreconnected U)
    (hs : Z ⊆ U) (hp : ∃ p ∈ U, p ∉ Z) : interior Z = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨q, hq⟩
  obtain ⟨p, hpU, hpZ⟩ := hp
  have hsub : U ⊆ interior Z := by
    apply hc.subset_of_closure_inter_subset isOpen_interior ⟨q, hs (interior_subset hq), hq⟩
    rintro x ⟨hcl, hx⟩
    obtain ⟨V, hV, hxV, _, f, hf, hZ⟩ := hz x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
    obtain ⟨y, hy, hyZ⟩ := mem_closure_iff.mp hcl _ isOpen_ball (mem_ball_self hr)
    have hzero : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [hV.mem_nhds (hball hy), mem_interior_iff_mem_nhds.mp hyZ] with z hzV hzZ
      exact (hZ z hzV).mp hzZ
    have hident := (hf.mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x r).isPreconnected hy hzero
    exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset (ball_mem_nhds x hr)
      fun z hzB => (hZ z (hball hzB)).mpr (hident hzB)
  exact hpZ (interior_subset (hsub hpU))

/-- Accumulation inside a connected vertical section forces the whole section to vanish. -/
theorem LocalZero.fiber_subset_of_accPt (hz : LocalZero U Z) {m s : ℝ}
    (hc : IsPreconnected (fiber U m)) (hs : s ∈ fiber U m)
    (ha : AccPt s (𝓟 (fiber Z m))) : fiber U m ⊆ fiber Z m := by
  have hlocal : ∀ t ∈ fiber U m, AccPt t (𝓟 (fiber Z m)) → t ∈ interior (fiber Z m) := by
    intro t ht htA
    obtain ⟨V, hV, htV, _, f, hf, hZ⟩ := hz (m, t) ht
    have hN : fiber V m ∈ 𝓝 t :=
      (hV.preimage (continuous_const.prodMk continuous_id)).mem_nhds htV
    have hfreq : ∃ᶠ y in 𝓝[≠] t, f (m, y) = 0 :=
      (accPt_iff_frequently_nhdsNE.mp (htA.nhds_inter hN)).mono fun y hy =>
        (hZ (m, y) hy.1).mp hy.2
    have hzero := (hf (m, t) htV).curry_right.frequently_zero_iff_eventually_zero.mp hfreq
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hN, hzero] with y hyV hy
    exact (hZ (m, y) hyV).mpr hy
  apply Subset.trans _ (interior_subset (s := fiber Z m))
  apply hc.subset_of_closure_inter_subset isOpen_interior ⟨s, hs, hlocal s hs ha⟩
  rintro t ⟨hcl, ht⟩
  rcases clusterPt_principal.mp (mem_closure_iff_clusterPt.mp hcl) with hi | hacc
  · exact hi
  · exact hlocal t ht (hacc.mono (principal_mono.mpr interior_subset))

/-- If whole vertical sections accumulate, horizontal continuation fills a chart rectangle. -/
theorem LocalZero.thinFibers (hz : LocalZero U Z) (hb : Band gap U)
    (hi : interior Z = ∅) : ThinFibers U Z := by
  let E := {m ∈ Ioo (0 : ℝ) 1 | fiber U m ⊆ fiber Z m}
  refine ⟨E, fun _ hm => hm.1, ?_, ?_⟩
  · intro m hm
    obtain ⟨h, hh, _, hU⟩ := hb.2.2.2 m hm
    obtain ⟨s, hs⟩ : (fiber U m).Nonempty := hU.symm ▸ nonempty_Ioo.mpr hh
    obtain ⟨V, hV, hp, hVU, f, hf, hZ⟩ := hz (m, s) hs
    obtain ⟨r, hr, hrect⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp)
    rw [← ball_prod_same] at hrect
    have hno : ¬ AccPt m (𝓟 E) := by
      intro ha
      have hfill : ball m r ×ˢ ball s r ⊆ Z := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hrow : ∀ t ∈ ball m r, (t, y) ∈ V := fun _ ht => hrect ⟨ht, hy⟩
        have hfy : AnalyticOnNhd ℝ (fun t => f (t, y)) (ball m r) :=
          hf.curry_left.mono fun t ht => hrow t ht
        have hfreq : ∃ᶠ t in 𝓝[≠] m, f (t, y) = 0 := by
          apply (accPt_iff_frequently_nhdsNE.mp (ha.nhds_inter (ball_mem_nhds m hr))).mono
          rintro t ⟨ht, _, htE⟩
          exact (hZ (t, y) (hrow t ht)).mp (htE (hVU (hrow t ht)))
        exact (hZ (x, y) (hrow x hx)).mpr
          (hfy.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (convex_ball m r).isPreconnected (mem_ball_self hr) hfreq hx)
      have hmem : (m, s) ∈ interior Z := mem_interior_iff_mem_nhds.mpr <|
        mem_of_superset (prod_mem_nhds (ball_mem_nhds m hr) (ball_mem_nhds s hr)) hfill
      exact Set.notMem_empty _ (hi ▸ hmem)
    rw [accPt_iff_nhds] at hno
    push Not at hno
    obtain ⟨W, hW, hsingle⟩ := hno
    exact ⟨W, hW, (finite_singleton m).subset fun t ht => hsingle t ht⟩
  · intro m hm hmE s hs ha
    obtain ⟨h, _, _, hU⟩ := hb.2.2.2 m hm
    have hc : IsPreconnected (fiber U m) := hU.symm ▸ isPreconnected_Ioo
    exact hmE ⟨hm, hz.fiber_subset_of_accPt hc hs ha⟩

/-- A local zero set is relatively closed in its open domain. -/
theorem LocalZero.measurableSet (hz : LocalZero U Z) (ho : IsOpen U)
    (hs : Z ⊆ U) : MeasurableSet Z := by
  have hopen : IsOpen (U \ Z) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp, hpZ⟩
    obtain ⟨V, hV, hpV, hVU, f, hf, hZ⟩ := hz p hp
    have hne : f p ≠ 0 := mt (hZ p hpV).mpr hpZ
    filter_upwards [hV.mem_nhds hpV, (hf p hpV).continuousAt.eventually_ne hne] with q hq hqne
    exact ⟨hVU hq, mt (hZ q hq).mp hqne⟩
  rw [← Set.sdiff_sdiff_cancel_left hs]
  exact ho.measurableSet.diff hopen.measurableSet

/-- The exceptional parameters and every other zero section are countable. -/
theorem ThinFibers.volume_eq_zero (ht : ThinFibers U Z) (hb : Band gap U)
    (hs : Z ⊆ U) (hm : MeasurableSet Z) : volume Z = 0 := by
  obtain ⟨E, hE, hfin, hthin⟩ := ht
  have hcount : E.Countable := by
    apply IsLindelof.of_coe.countable
    apply discreteTopology_of_noAccPts
    intro m hmE ha
    obtain ⟨V, hV, hVE⟩ := hfin m (hE hmE)
    exact Set.Infinite.of_accPt (ha.nhds_inter hV) hVE
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null hm
  filter_upwards [hcount.ae_notMem volume] with m hmE
  have hsec : (fiber Z m).Countable := by
    apply IsLindelof.of_coe.countable
    apply discreteTopology_of_noAccPts
    intro s hsz
    have hsu : (m, s) ∈ U := hs hsz
    exact hthin m (hb.2.2.1 _ hsu) hmE s hsu
  exact hsec.measure_zero volume

theorem thin_of_localZero (hb : Band gap U) (hs : Z ⊆ U) (hz : LocalZero U Z)
    (hp : ∃ p ∈ U, p ∉ Z) : interior Z = ∅ ∧ volume Z = 0 ∧ ThinFibers U Z := by
  have hi := hz.interior_eq_empty hb.2.1.isPreconnected hs hp
  have ht := hz.thinFibers hb hi
  exact ⟨hi, ht.volume_eq_zero hb hs (hz.measurableSet hb.1 hs), ht⟩

end Neck
