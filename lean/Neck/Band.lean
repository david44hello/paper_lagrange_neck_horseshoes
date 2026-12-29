-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set
namespace Neck

/-- An open set with the prescribed interval fibers is connected. Project an open
cover to the base, then use the fiber above a point where the projections meet. -/
private theorem band_of_open_fibers {gap : ℝ → ℝ} {U : Set Param}
    (ho : IsOpen U) (hb : ∀ p ∈ U, p.1 ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ m ∈ Ioo (0 : ℝ) 1, ∃ h : ℝ, 0 < h ∧ h ≤ gap m ∧ fiber U m = Ioo 0 h) :
    Band gap U := by
  have hc (m : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1) : IsConnected (fiber U m) := by
    obtain ⟨h, hh, _, he⟩ := hf m hm
    rw [he]
    exact isConnected_Ioo hh
  obtain ⟨m₀, hm₀⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨s₀, hs₀⟩ := (hc m₀ hm₀).nonempty
  refine ⟨ho, ⟨⟨(m₀, s₀), hs₀⟩, ?_⟩, hb, hf⟩
  rintro A B hA hB hcover ⟨a, ha, haA⟩ ⟨b, hbU, hbB⟩
  have hproj : Ioo (0 : ℝ) 1 ⊆ Prod.fst '' (U ∩ A) ∪ Prod.fst '' (U ∩ B) := by
    intro m hm
    obtain ⟨s, hs⟩ := (hc m hm).nonempty
    exact (hcover hs).imp (fun h => ⟨(m, s), ⟨hs, h⟩, rfl⟩)
      (fun h => ⟨(m, s), ⟨hs, h⟩, rfl⟩)
  obtain ⟨m, hm, ⟨⟨x, s⟩, hs, hx⟩, ⟨⟨y, t⟩, ht, hy⟩⟩ :=
    isPreconnected_Ioo _ _ (isOpenMap_fst _ (ho.inter hA)) (isOpenMap_fst _ (ho.inter hB))
      hproj ⟨a.1, hb a ha, a, ⟨ha, haA⟩, rfl⟩ ⟨b.1, hb b hbU, b, ⟨hbU, hbB⟩, rfl⟩
  change x = m at hx
  change y = m at hy
  subst x y
  obtain ⟨z, hz⟩ := (hc m hm).isPreconnected (fiber A m) (fiber B m)
    (hA.preimage (Continuous.prodMk_right m)) (hB.preimage (Continuous.prodMk_right m))
    (fun _ h => hcover h) ⟨s, hs⟩ ⟨t, ht⟩
  exact ⟨(m, z), hz⟩

private theorem isOpen_under_height {h : ℝ → ℝ} (hh : ContinuousOn h (Ioo 0 1)) :
    IsOpen {p : Param | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (h p.1)} := by
  have hc : ContinuousOn (fun p : Param => (p.2, h p.1)) (Prod.fst ⁻¹' Ioo 0 1) :=
    continuous_snd.continuousOn.prodMk (hh.comp continuous_fst.continuousOn fun _ hp => hp)
  have ho : IsOpen {q : Param | 0 < q.1 ∧ q.1 < q.2} :=
    (isOpen_Ioi.preimage continuous_fst).inter isOpen_lt_prod
  exact hc.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst) ho

/-- Distance from the axis to the excluded positive points gives a continuous
radius. Including all heights at least one keeps the excluded set nonempty. -/
private theorem exists_side_radius {G : Set Param}
    (hG : ∀ m ∈ Ioo (0 : ℝ) 1, ∃ δ > 0,
      ∀ m' s : ℝ, |m' - m| < δ → 0 < s → s < δ → (m', s) ∈ G) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ m ∈ Ioo (0 : ℝ) 1, 0 < r m) ∧
      ∀ m s : ℝ, 0 < s → s < r m → (m, s) ∈ G := by
  let B : Set Param := {p | 0 < p.2 ∧ (p ∉ G ∨ 1 ≤ p.2)}
  have hB : B.Nonempty := ⟨(0, 1), zero_lt_one, Or.inr le_rfl⟩
  refine ⟨fun m => Metric.infDist (m, 0) B,
    (Metric.continuous_infDist_pt B).comp (Continuous.prodMk_left 0), ?_, ?_⟩
  · intro m hm
    obtain ⟨δ, hδ, hrect⟩ := hG m hm
    refine lt_of_lt_of_le (lt_min hδ zero_lt_one) ((Metric.le_infDist hB).2 ?_)
    rintro ⟨x, t⟩ ⟨ht, hbad⟩
    rw [dist_comm, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, abs_of_pos ht]
    refine le_of_not_gt fun h => ?_
    obtain ⟨hx, htδ⟩ := max_lt_iff.mp (lt_min_iff.mp h).1
    exact hbad.elim (fun hn => hn (hrect x t hx ht htδ))
      (max_lt_iff.mp (lt_min_iff.mp h).2).2.not_ge
  · intro m s hs hlt
    by_contra hn
    have hle : Metric.infDist (m, 0) B ≤ dist (m, (0 : ℝ)) (m, s) :=
      Metric.infDist_le_dist_of_mem (show (m, s) ∈ B from ⟨hs, Or.inl hn⟩)
    rw [dist_prod_same_left, dist_comm, Real.dist_eq, sub_zero, abs_of_pos hs] at hle
    exact hlt.not_ge hle

/-- Construct nested reflection-invariant bands. The inner band lies in the
given side data. The outer band fills the gap near both ends and agrees with
the inner band everywhere else. -/
theorem exists_symmetric_bands {gap : ℝ → ℝ} {G : Set Param} {μstar : ℝ}
    (hgap : ContinuousOn gap (Ioo 0 1))
    (hpos : ∀ m ∈ Ioo (0 : ℝ) 1, 0 < gap m)
    (hsymm : ∀ m ∈ Ioo (0 : ℝ) 1, gap (1 - m) = gap m)
    (hG : ∀ m ∈ Ioo (0 : ℝ) 1, ∃ δ > 0,
      ∀ m' s : ℝ, |m' - m| < δ → 0 < s → s < δ → (m', s) ∈ G)
    (_hμstar : 0 < μstar) :
    ∃ U Uplus : Set Param, Band gap U ∧ Band gap Uplus ∧ U ⊆ G ∧ U ⊆ Uplus ∧
      (∀ p ∈ Uplus, (1 - p.1, p.2) ∈ Uplus) ∧
      (∀ p ∈ U, (1 - p.1, p.2) ∈ U) ∧
      (∀ m ∈ Ioo (0 : ℝ) 1, m < μstar → ∀ s ∈ Ioo 0 (gap m), (m, s) ∈ Uplus) ∧
      (∀ p ∈ Uplus, p ∈ U ∨ p.1 < μstar ∨ 1 - p.1 < μstar) := by
  obtain ⟨r, hr, hrpos, hrG⟩ := exists_side_radius hG
  let h (m : ℝ) := min (gap m) (min (r m) (r (1 - m)))
  have hc : ContinuousOn h (Ioo 0 1) :=
    hgap.inf (hr.inf (hr.comp (continuous_const.sub continuous_id))).continuousOn
  have hh (m : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1) : 0 < h m :=
    lt_min (hpos m hm) (lt_min (hrpos m hm) (hrpos _ (Ioo.one_sub_mem hm)))
  have hle (m : ℝ) : h m ≤ gap m := min_le_left _ _
  have hrad (m : ℝ) : h m ≤ r m := (min_le_right _ _).trans (min_le_left _ _)
  have href (m : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1) : h (1 - m) = h m := by
    dsimp [h]
    rw [hsymm m hm, sub_sub_cancel, min_comm (r (1 - m))]

  let U : Set Param := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (h p.1)}
  have hU : Band gap U := by
    refine band_of_open_fibers (isOpen_under_height hc) (fun _ hp => hp.1) ?_
    intro m hm
    refine ⟨h m, hh m hm, hle m, ?_⟩
    ext s
    exact ⟨fun hs => hs.2, fun hs => ⟨hm, hs⟩⟩
  have hUref : ∀ p ∈ U, (1 - p.1, p.2) ∈ U := by
    intro p hp
    refine ⟨Ioo.one_sub_mem hp.1, ?_⟩
    change p.2 ∈ Ioo 0 (h (1 - p.1))
    rw [href p.1 hp.1]
    exact hp.2

  let D : Set Param := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (gap p.1)}
  let W : Set Param := {p | p.1 < μstar ∨ 1 - p.1 < μstar}
  let Uplus := U ∪ (D ∩ W)
  have hUD : U ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans_le (hle p.1)⟩
  have hplusD : Uplus ⊆ D := union_subset hUD inter_subset_left
  have hplus : Band gap Uplus := by
    have hW : IsOpen W :=
      (isOpen_lt continuous_fst continuous_const).union
        (isOpen_lt (continuous_const.sub continuous_fst) continuous_const)
    refine band_of_open_fibers (hU.1.union ((isOpen_under_height hgap).inter hW))
      (fun _ hp => (hplusD hp).1) ?_
    intro m hm
    by_cases hw : m < μstar ∨ 1 - m < μstar
    · refine ⟨gap m, hpos m hm, le_rfl, ?_⟩
      ext s
      exact ⟨fun hs => (hplusD hs).2, fun hs => Or.inr ⟨⟨hm, hs⟩, hw⟩⟩
    · refine ⟨h m, hh m hm, hle m, ?_⟩
      ext s
      refine ⟨?_, fun hs => Or.inl ⟨hm, hs⟩⟩
      rintro (hs | ⟨_, hs⟩)
      · exact hs.2
      · exact (hw hs).elim

  refine ⟨U, Uplus, hU, hplus, ?_, subset_union_left, ?_, hUref, ?_, ?_⟩
  · intro p hp
    exact hrG p.1 p.2 hp.2.1 (hp.2.2.trans_le (hrad p.1))
  · rintro p (hp | ⟨⟨hm, hs⟩, hw⟩)
    · exact Or.inl (hUref p hp)
    · refine Or.inr ⟨⟨Ioo.one_sub_mem hm, ?_⟩, ?_⟩
      · change p.2 ∈ Ioo 0 (gap (1 - p.1))
        rw [hsymm p.1 hm]
        exact hs
      · change 1 - p.1 < μstar ∨ 1 - (1 - p.1) < μstar
        rw [sub_sub_cancel]
        exact Or.symm hw
  · exact fun m hm hlt s hs => Or.inr ⟨⟨hm, hs⟩, Or.inl hlt⟩
  · exact fun _ hp => Or.imp_right (fun h => h.2) hp

end Neck
