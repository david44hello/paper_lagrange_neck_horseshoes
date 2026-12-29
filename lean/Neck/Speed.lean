-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Fixed
public import Neck.Rescale

@[expose] public section
noncomputable section
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X] {s : Param → Sections X} {c : Clocks s} {p : Param}

theorem Rate.smoothClock (h : Rate c p) : SmoothClock (c.ham p) (s p).flow := by
  obtain ⟨f, hf, hp, horbit, _⟩ := h
  exact ⟨f, hf, hp, horbit⟩

/-- Restrict the integrated clock to departures. Rescaling the integral to
the unit interval gives joint C¹ regularity even at time zero. -/
theorem Rate.departureClock [CompactSpace X] (h : Rate c p) :
    Nonempty (DepartureClock c p) := by
  obtain ⟨f, hf, hp, horbit, hs⟩ := h
  exact ⟨DepartureClock.ofSpeed (c := c) (p := p) f hf hp horbit
    (DepartureClock.contDiff_elapsed hs)⟩

end Sections
end Neck
