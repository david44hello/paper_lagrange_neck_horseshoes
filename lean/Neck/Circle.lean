-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Test
public import Neck.Interior
public import Neck.LocalBranch
public import Neck.Forms
public import Neck.Projection

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X] {s : Sections X}

variable {W B : Set X}

/-- Specialize the hypotheses of the parameter argument at the center.
In particular the local analytic boxes of the whole-circle argument follow
from the elliptic flow and tail tests used in the parameter argument. -/
theorem CircleData.of_visits [CompactSpace X] {r : Param → Sections X} {p : Param}
    {k : Clocks r} {Y : Param → Bool → Set X} (a : Visits r k Y p)
    (he : Y p false = Y p true)
    (hs : ∃ c : RadialCollar (r p).flow.reverse (r p).depart,
      Disjoint c.B (range (r p).arrive) ∧
      Y p false = {y | ∀ᶠ t in atBot, (r p).flow t y ∈ c.B}) :
    (r p).CircleData (Y p false) := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  exact ⟨hs, he.symm ▸ a.incoming, a.out_inj, a.in_inj, ⟨E, _, _, ⟨b.r⟩⟩, a.fixed⟩

theorem CircleData.out (a : s.CircleData W) : s.LocalBranch s.depart false W := by
  obtain ⟨c, _, hw⟩ := a.outgoing
  exact ⟨c, hw⟩

theorem CircleData.coincide (a : s.CircleData W) : s.Coincide :=
  a.out.saturation_once.1.trans a.incoming.saturation_once.1.symm

/-- The unstable collar contains the entire past of each departing point,
whereas the stable circle misses that collar. Each hit is in the future. -/
theorem CircleData.positive (a : s.CircleData W) {x t : ℝ} (hh : s.Hit x t) : 0 < t := by
  obtain ⟨c, hs, _⟩ := a.outgoing
  have hmem : s.depart x ∈ {z ∈ c.B | c.r z = c.R} := by
    rw [← c.outer]
    exact mem_range_self x
  by_contra! ht
  have hp := c.invariant (neg_nonneg.mpr ht) hmem.1
  exact disjoint_left.mp hs (by simpa using hp) hh

/-- Just one orbit of the common branch that stays in the chamber yields
one confined positive flight. No selection of flight times is assumed. -/
theorem CircleData.one_hit (a : s.CircleData W)
    (hm : ∃ y ∈ W, ∀ t, s.flow t y ∈ B) : ∃ x t, s.ConfinedHit B x t := by
  obtain ⟨y, hy, hc⟩ := hm
  rw [← a.out.saturation_once.1] at hy
  obtain ⟨x, u, rfl⟩ := hy
  obtain ⟨t, ht⟩ := s.hit_of_coincide a.coincide x
  refine ⟨x, t, ht, a.positive ht, fun v _ => ?_⟩
  simpa only [← s.flow.map_add, sub_add_cancel] using hc (v - u)

theorem CircleData.travel (a : s.CircleData W) : s.TravelData := by
  obtain ⟨E,_,_,⟨r⟩⟩ := a.contact
  refine ⟨r.embedding.continuous_iff.mpr r.out_smooth.continuous,
    r.embedding.continuous_iff.mpr r.in_smooth.continuous,
    r.out_per, r.in_per, ?_, a.in_inj, a.incoming.saturation_once.2,
    a.charts.localSection, _, _, _, r.on_lifts a.charts.hitProjections⟩
  intro x y t he
  have hz := a.out.saturation_once.2 he
  rw [hz, s.flow.map_zero_apply] at he
  exact a.out_inj he

end Sections
end Neck
