-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Band
public import Neck.Plane
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

variable {U V Z W : Set Param} {gap : ℝ → ℝ}

/-- Local defining functions multiply under finite unions. -/
theorem LocalZero.union (hz : LocalZero V Z) (hw : LocalZero V W) :
    LocalZero V (Z ∪ W) := by
  intro p hp
  obtain ⟨A, oa, pa, av, f, hf, hzf⟩ := hz p hp
  obtain ⟨B, ob, pb, _, g, hg, hwg⟩ := hw p hp
  refine ⟨A ∩ B, oa.inter ob, ⟨pa,pb⟩, inter_subset_left.trans av, fun x => f x * g x,
    fun x hx => (hf x hx.1).mul (hg x hx.2), ?_⟩
  intro x hx
  rw [mem_union, hzf x hx.1, hwg x hx.2, mul_eq_zero]

theorem LocalZero.restrict (hz : LocalZero V Z) (hopen : IsOpen U) (hsub : U ⊆ V) :
    LocalZero U (U ∩ Z) := by
  intro p hp
  obtain ⟨A, oa, pa, _, f, hf, hzf⟩ := hz p (hsub hp)
  refine ⟨U ∩ A, hopen.inter oa, ⟨hp,pa⟩, inter_subset_left, f, hf.mono inter_subset_right, ?_⟩
  intro x hx
  exact ⟨fun h => (hzf x hx.2).mp h.2, fun h => ⟨hx.1, (hzf x hx.2).mpr h⟩⟩

theorem LocalZero.open_complement (hz : LocalZero U Z) : IsOpen (U \ Z) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨A, oa, pa, au, f, hf, hz'⟩ := hz p hp.1
  have hn : f p ≠ 0 := mt (hz' p pa).mpr hp.2
  filter_upwards [oa.mem_nhds pa, (hf p pa).continuousAt.eventually_ne hn] with x hx hne
  exact ⟨au hx, mt (hz' x hx).mp hne⟩

/-- Restrict only after proving properness on the larger domain. No
comparison of the smaller width with the scale of a seed is needed. -/
theorem exceptional_union (hu : Band gap U) (hv : Band gap V) (huv : U ⊆ V)
    (hz : LocalZero V Z) (hw : LocalZero V W) (hzv : Z ⊆ V) (hwv : W ⊆ V)
    (hp : ∃ p ∈ V, p ∉ Z) (hq : ∃ q ∈ V, q ∉ W) :
    Exceptional U (U ∩ (Z ∪ W)) := by
  have h₁ := (thin_of_localZero hv hzv hz hp).2.1
  have h₂ := (thin_of_localZero hv hwv hw hq).2.1
  have hnull : volume (U ∩ (Z ∪ W)) = 0 :=
    measure_mono_null inter_subset_right (measure_union_null h₁ h₂)
  have hloc := (hz.union hw).restrict hu.1 huv
  have hd : U ⊆ closure (U \ (U ∩ (Z ∪ W))) := by
    intro p hpU
    apply mem_closure_iff.mpr
    intro O hO hpO
    have hpos := (hO.inter hu.1).measure_pos volume ⟨p, hpO, hpU⟩
    by_contra h
    apply hpos.ne'
    apply measure_mono_null _ hnull
    exact fun x hx => by
      by_contra hx'
      exact h ⟨x, hx.1, hx.2, hx'⟩
  have hn : ¬ U ⊆ U ∩ (Z ∪ W) :=
    fun h => (hu.1.measure_pos volume hu.2.1.nonempty).ne' (measure_mono_null h hnull)
  have hi := hloc.interior_eq_empty hu.2.1.isPreconnected inter_subset_left (not_subset.mp hn)
  exact ⟨⟨inter_subset_left, hn⟩, hloc.open_complement, hloc, hd, hnull, hloc.thinFibers hu hi⟩

theorem Band.location (hb : Band gap U) {p : Param} (hp : p ∈ U) :
    p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (gap p.1) := by
  have h := hb.2.2.1 p hp
  obtain ⟨t, _, ht, he⟩ := hb.2.2.2 _ h
  have hs : p.2 ∈ fiber U p.1 := hp
  rw [he] at hs
  exact ⟨h, hs.1, hs.2.trans_le ht⟩

end Neck
