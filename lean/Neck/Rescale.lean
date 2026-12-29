-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.PhysicalClock
public import Neck.Collar

@[expose] public section
noncomputable section
namespace Neck

/-- The integrated speed and its inverse convert times in both directions
along each orbit, continuously in time and initial state. -/
theorem clock_pair {X : Type*} [MetricSpace X] [CompactSpace X] {φ ψ : Flow ℝ X}
    (h : SmoothClock φ ψ) :
    ∃ F G : ℝ × X → ℝ, Continuous F ∧ Continuous G ∧
      (∀ t x, ψ (F (t,x)) x = φ t x) ∧ (∀ t x, φ (G (t,x)) x = ψ t x) := by
  obtain ⟨f, hf, hp, horbit⟩ := h
  obtain ⟨τ, hτ, _, hF, hG⟩ := integrated_clock φ hf hp
  have he (x : X) (t : ℝ) : ψ (τ x t) x = φ t x := by rw [hτ, horbit]
  refine ⟨fun p => τ p.2 p.1, fun p => (τ p.2).symm p.1, hF, hG, fun t x => he x t, ?_⟩
  intro t x
  rw [← he, OrderIso.apply_symm_apply]

end Neck
