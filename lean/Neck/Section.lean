-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

namespace Sections

variable {X : Type*} [MetricSpace X] (s : Sections X)

def Saturation (c : ℝ → X) : Set X := {p | ∃ x t, s.flow t (c x) = p}

def Coincide : Prop := s.Saturation s.depart = s.Saturation s.arrive

/-- Smooth intrinsic stable sheets have one tangent line on a transverse section. -/
def StableTangent : Prop :=
  ∀ j f g a, s.InTrace j f a → s.InTrace j g a → f a = g a →
    DifferentiableAt ℝ f a → DifferentiableAt ℝ g a → Wedge f g a = 0

def Full : Prop := ∃ T : ℝ → ℝ, Continuous T ∧ ∀ x, s.Hit x (T x)

theorem full_no_crossing (hc : Continuous s.depart) (ht : s.StableTangent)
    (h : s.Full) : ¬ s.Crossing := by
  obtain ⟨T, hT, hhit⟩ := h
  rintro ⟨j, f, g, a, ⟨x, A, hx, hA, he⟩, hg, hfg, hf', hg', htr⟩
  apply htr
  refine ht j f g a ?_ hg hfg hf' hg'
  refine ⟨fun t => s.flow (T (x t)) (s.depart (x t)), fun t => A t - T (x t),
    ?_, hA.sub (hT.continuousAt.comp hx), ?_⟩
  · exact s.flow.cont'.continuousAt.comp
      ((hT.continuousAt.comp hx).prodMk_nhds (hc.continuousAt.comp hx))
  · filter_upwards [he] with t h
    exact ⟨h.1, hhit _, by rw [← s.flow.map_add, sub_add_cancel, h.2]⟩

theorem hit_of_coincide (h : s.Coincide) (x : ℝ) : ∃ t, s.Hit x t := by
  have hx : s.depart x ∈ s.Saturation s.depart := ⟨x, 0, s.flow.map_zero' _⟩
  rw [show s.Saturation s.depart = s.Saturation s.arrive from h] at hx
  obtain ⟨y, u, hu⟩ := hx
  exact ⟨-u, y, by rw [← hu, ← s.flow.map_add, neg_add_cancel, s.flow.map_zero']⟩

theorem closed_hits (hc : Continuous s.depart) (ha : IsClosed (range s.arrive)) :
    IsClosed {q : Param | s.Hit q.1 q.2} :=
  ha.preimage (s.flow.cont'.comp (continuous_snd.prodMk (hc.comp continuous_fst)))

end Sections
end Neck
