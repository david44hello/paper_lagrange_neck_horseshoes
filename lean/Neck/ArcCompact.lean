-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.LocalBranch

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

variable {X : Type*} [MetricSpace X] {φ : Flow ℝ X} {boundary : ℝ → X}

namespace CollarArc

/-- For a fixed positive threshold, the times at which points have left the
closed subannulus give an open cover. A finite subcover and strict radial
decrease give a common bound for all starting points of the collar. -/
private theorem uniform_shrink (c : Sections.RadialCollar φ boundary)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ p ∈ c.B, c.r (φ t p) < ε := by
  let A := {p ∈ c.B | ε ≤ c.r p}
  have hA : IsCompact A := c.compact ε hε
  let U (s : Ici (0 : ℝ)) := φ s.val ⁻¹' Aᶜ
  have hcover : A ⊆ ⋃ s, U s := by
    intro p hp
    have hin : ∀ᶠ t in atTop, φ t p ∈ c.B :=
      (eventually_ge_atTop 0).mono fun _ ht => c.invariant ht hp.1
    obtain ⟨s, hs, hlt⟩ := ((eventually_ge_atTop 0).and
      ((c.tendsto_zero hin).eventually (gt_mem_nhds hε))).exists
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, fun h => hlt.not_ge h.2⟩
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover U
    (fun s => hA.isClosed.isOpen_compl.preimage (φ.continuous_toFun s.val)) hcover
  have hlate : ∀ᶠ t : ℝ in atTop, ∀ s ∈ F, s.val < t :=
    (eventually_all_finset F).mpr fun s _ => eventually_gt_atTop s.val
  filter_upwards [eventually_gt_atTop 0, hlate] with t ht hlate' p hp
  by_cases ha : ε ≤ c.r p
  · obtain ⟨s, hs, hout⟩ := mem_iUnion₂.mp (hF ⟨hp, ha⟩)
    have hin := c.invariant s.property hp
    have hlt : c.r (φ s.val p) < ε := lt_of_not_ge fun h => hout ⟨hin, h⟩
    have hdec := c.shrink _ hin (t - s.val) (sub_pos.mpr (hlate' s hs))
    rw [← φ.map_add, sub_add_cancel] at hdec
    exact hdec.trans hlt
  exact (c.shrink _ hp t ht).trans (lt_of_not_ge ha)

variable [CompactSpace X] {Q D : Set X} {f : ℝ → X}

/-- Outside a neighborhood of the limiting set, even the closure of the
collar lies in the positive-radius chart. A smaller radial sublevel thus
has compact closure inside that neighborhood. -/
private theorem compact_after_entry (c : Sections.RadialCollar φ boundary)
    (hcl : closure c.B ⊆ c.B ∪ Q) (T : ℝ) {V : Set X} (hV : V ∈ 𝓝ˢ Q) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ V ∧
      ∀ᶠ t in atTop, ∀ x, φ T x ∈ c.B → φ t x ∈ K := by
  have hout : closure c.B \ interior V ⊆ c.B := fun _ hx =>
    (hcl hx.1).resolve_right fun h => hx.2 (subset_interior_iff_mem_nhdsSet.mpr hV h)
  have hk : IsCompact (closure c.B \ interior V) := isClosed_closure.isCompact.diff isOpen_interior
  obtain ⟨b, hb, hmin⟩ := hk.exists_forall_le' (c.cont.mono hout)
    (fun p hp => (c.radial p (hout hp)).1)
  let A := {p ∈ c.B | c.r p ≤ b / 2}
  have hAB : A ⊆ c.B := fun _ hp => hp.1
  refine ⟨closure A, isClosed_closure.isCompact, ?_, ?_⟩
  · intro p hp
    apply interior_subset
    by_contra h
    have hout' : p ∈ closure c.B \ interior V := ⟨closure_mono hAB hp, h⟩
    have hr : c.r p ∈ closure (Iic (b / 2)) :=
      ((c.cont p (hout hout')).mono hAB).mem_closure hp (fun _ hx => hx.2)
    rw [isClosed_Iic.closure_eq] at hr
    exact (half_lt_self hb).not_ge ((hmin p hout').trans hr)
  · obtain ⟨S, hS⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 0).and (uniform_shrink c (half_pos hb)))
    filter_upwards [eventually_ge_atTop (S + T)] with t ht x hx
    obtain ⟨hpos, hrad⟩ := hS (t - T) (le_sub_iff_add_le.mpr ht)
    have hin : φ (t - T) (φ T x) ∈ A := ⟨c.invariant hpos hx, (hrad _ hx).le⟩
    rw [← φ.map_add, sub_add_cancel] at hin
    exact subset_closure hin

/-- The remaining bounded time interval is controlled by continuity of the
flow around the base orbit. Only continuity of the arc at zero is used. -/
private theorem compact_forward (hf : ContinuousAt f 0)
    (c : Sections.RadialCollar φ boundary) (hcl : closure c.B ⊆ c.B ∪ Q)
    {T : ℝ} (he : ∀ᶠ a in 𝓝 0, φ T (f a) ∈ c.B)
    (hd : IsOpen D) (hq : Q ⊆ D) (hs : ∀ t : ℝ, 0 ≤ t → φ t (f 0) ∈ D) :
    ∃ δ > 0, ∃ K : Set X, IsCompact K ∧ K ⊆ D ∧
      (∀ a ∈ Ioo (-δ) δ, ∀ t : ℝ, 0 ≤ t → φ t (f a) ∈ K) ∧
      (∀ V ∈ 𝓝ˢ Q, ∀ᶠ t in atTop, ∀ a ∈ Ioo (-δ) δ, φ t (f a) ∈ V) := by
  obtain ⟨K, hK, hKD, htail⟩ := compact_after_entry c hcl T (hd.mem_nhdsSet.mpr hq)
  obtain ⟨S, hS⟩ := eventually_atTop.mp htail
  have hc : IsCompact ((fun t => φ t (f 0)) '' Icc 0 S) :=
    isCompact_Icc.image (φ.continuous continuous_id continuous_const)
  obtain ⟨U, ho, hu, huD⟩ := hc.exists_isOpen_closure_subset
    (hd.mem_nhdsSet.mpr (image_subset_iff.mpr fun t ht => hs t ht.1))
  have hnear : ∀ᶠ x in 𝓝 (f 0), ∀ t ∈ Icc 0 S, φ t x ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (φ.continuous continuous_snd continuous_fst).continuousAt.eventually
      (ho.mem_nhds (hu (mem_image_of_mem _ ht)))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (he.and (hf.eventually hnear))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsmall
  refine ⟨δ, hδ, K ∪ closure U, hK.union isClosed_closure.isCompact,
    union_subset hKD huD, ?_, ?_⟩
  · intro a ha t ht
    rcases le_total S t with h | h
    · exact Or.inl (hS t h _ (hsmall ha).1)
    · exact Or.inr (subset_closure ((hsmall ha).2 t ⟨ht, h⟩))
  · intro V hV
    obtain ⟨L, _, hLV, hl⟩ := compact_after_entry c hcl T hV
    filter_upwards [hl] with t ht a ha
    exact hLV (ht _ (hsmall ha).1)

end CollarArc

variable [CompactSpace X] {Q D : Set X} {future : Bool} {f : ℝ → X}

/-- Nearby half-orbits stay in a common compact subset of the safe open set
and approach the limiting set uniformly in the arc parameter. -/
theorem CollarArc.compact_tail (h : CollarArc φ Q future f) (hd : IsOpen D) (hq : Q ⊆ D)
    (hs : ∀ t : ℝ, (if future then 0 ≤ t else t ≤ 0) → φ t (f 0) ∈ D) :
    ∃ δ > 0, ∃ K : Set X, IsCompact K ∧ K ⊆ D ∧
      (∀ a ∈ Ioo (-δ) δ, ∀ t : ℝ, (if future then 0 ≤ t else t ≤ 0) → φ t (f a) ∈ K) ∧
      (∀ V ∈ 𝓝ˢ Q, ∀ᶠ t in (if future then atTop else atBot), ∀ a ∈ Ioo (-δ) δ, φ t (f a) ∈ V) := by
  obtain ⟨hf, boundary, c, hcl, T, _, he⟩ := h
  cases future
  · change Sections.RadialCollar φ.reverse boundary at c
    have hs' : ∀ t : ℝ, 0 ≤ t → φ.reverse t (f 0) ∈ D :=
      fun t ht => hs (-t) (neg_nonpos.mpr ht)
    obtain ⟨δ, hδ, K, hK, hKD, hmem, hu⟩ :=
      CollarArc.compact_forward hf c hcl he hd hq hs'
    refine ⟨δ, hδ, K, hK, hKD, ?_, ?_⟩
    · intro a ha t ht
      simpa using hmem a ha (-t) (neg_nonneg.mpr ht)
    · intro V hV
      change ∀ᶠ t in atBot, ∀ a ∈ Ioo (-δ) δ, φ t (f a) ∈ V
      rw [← map_neg_atTop, eventually_map]
      exact hu V hV
  · exact CollarArc.compact_forward hf c hcl he hd hq hs

end Neck
