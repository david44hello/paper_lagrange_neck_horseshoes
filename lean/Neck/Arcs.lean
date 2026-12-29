-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.ArcClock
public import Neck.ArcCompact
public import Neck.OrbitProjection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace PhysicalChart

variable {X : Type*} [MetricSpace X] [CompactSpace X] {φ : Flow ℝ X} {m E : ℝ}
  {P C : Set Phase} {W : Bool → Set X} {O : Set X} {c : PhysicalChart φ m E P}
  {f : ℝ → X} {y : X} {u : Phase} {future : Bool}

/-- A germ on one sheet gives a physical half-family. Only the central
trajectory needs to avoid collisions in advance. -/
theorem variation (hc : CollarArc φ c.Q future f) (h₀ : f 0 = y)
    (hs : ∀ t : ℝ, φ t y ∈ c.D) (hd : HasDerivAt (c.proj ∘ f) u 0) :
    TailVariation m E P future (c.proj y) u ∧
    Tendsto (fun t => φ t y) (if future then atTop else atBot) (𝓝ˢ c.Q) ∧
    ∃ K : Set X, IsCompact K ∧ K ⊆ c.D ∧
      ∀ t : ℝ, (if future then 0 ≤ t else t ≤ 0) → φ t y ∈ K := by
  subst y
  obtain ⟨δ, hδ, K, hk, hK, horb, hu⟩ :=
    hc.compact_tail c.regular c.safe (fun t _ => hs t)
  obtain ⟨F, hF, hf⟩ := c.half hδ hk hK horb hu
  have hn : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  refine ⟨⟨F, hF 0, ?_, hf⟩, ?_, K, hk, hK, horb 0 hn⟩
  · exact hd.congr_of_eventuallyEq (Eventually.of_forall hF)
  · intro V hV
    exact (hu V hV).mono fun _ ht => ht 0 hn

/-- A regularized transverse orbit in the open collision-free part gives
a complete physical homoclinic orbit there. Two compact half-tubes give
a single compact set on which the central clock can be inverted. -/
theorem TransverseOrbit.physical (h : c.TransverseOrbit W C O) :
    Homoclinic m E P C (c.proj '' O) := by
  obtain ⟨y, ho, f, g, hf, hg, _, hu, hv, u, v, hdu, hdv, hlin⟩ := h.2.2.2
  have hs (t : ℝ) : φ t y ∈ c.D := h.1 (ho ▸ mem_range_self (f := fun r => φ r y) t)
  obtain ⟨hout, hb, A, ha, hA, hmem⟩ := variation hu hf hs hdu
  obtain ⟨hin, ht, B, hb', hB, hmem'⟩ := variation hv hg hs hdv
  have hK (t : ℝ) : φ t y ∈ A ∪ B :=
    (le_total t 0).elim (fun h => Or.inl (hmem t h)) (fun h => Or.inr (hmem' t h))
  exact h.of_times ho (c.full (ha.union hb') (union_subset hA hB) hK)
    hb ht ⟨u, v, hout, hin, hlin⟩

theorem Alternative.chaos (h : c.Alternative W C) : Chaos m E P C :=
  ⟨h.infinite_of_projection (fun _ ho => ho.physical), h.tube.physical_entropy⟩

end PhysicalChart
end Neck
