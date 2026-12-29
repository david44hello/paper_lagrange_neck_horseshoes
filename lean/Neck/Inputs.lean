-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Levels
public import Neck.Atlas
public import Neck.Reduction
public import Neck.PhysicalClock

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

/-- The regularized chamber horseshoe in collision-free phase coordinates.
The original Hamiltonian flow on this compact set is constructed below. -/
def Tube (m E : ℝ) (P chamber : Set Phase) : Prop :=
  ∃ (K : Set Phase) (φ : Flow ℝ K), IsCompact K ∧ K ⊆ chamber ∪ P ∧
    (∀ x ∈ K, Regular m x ∧ H m x = E) ∧ FullShiftRoof φ ∧
    ∃ f : K → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∀ x : K, ∀ t,
      HasDerivAt (fun u => (φ u x).val) (f (φ t x) • field m (φ t x).val) t

theorem Tube.physical_entropy {m E : ℝ} {P chamber : Set Phase} (h : Tube m E P chamber) :
    ∃ (K : Set Phase) (ψ : Flow ℝ K), InChamber m E P chamber K ψ ∧
      0 < Dynamics.coverEntropy (ψ 1) univ := by
  obtain ⟨K, φ, hc, hs, hk, sectionData, f, hf, hp, hv⟩ := h
  obtain ⟨ψ, hin, hclock⟩ := physical_flow hc hs hk f hf hp hv
  let : CompactSpace K := isCompact_iff_compactSpace.mp hin.1
  exact ⟨K, ψ, hin, entropy_of_roof sectionData hclock⟩

end Neck
