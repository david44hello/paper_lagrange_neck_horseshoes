-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.LocalBranch
public import Neck.Suspension

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace PhysicalChart

variable {X : Type*} [MetricSpace X] {φ : Flow ℝ X} {m E : ℝ}
  {P C : Set Phase} {W : Bool → Set X} {O : Set X}
  {f : ℝ → X} {y : X} {u : Phase} {future : Bool}

variable {c : PhysicalChart φ m E P}

/-- Restriction of the ordinary phase chart to the swept arcs gives all
the data needed for the suspension and change to physical time. -/
theorem Alternative.tube (h : c.Alternative W C) : Tube m E P C := by
  obtain ⟨b, hD, hC⟩ := h.horseshoe
  exact b.tube (π := c.proj) (v := c.speed) ⟨c.cont.mono hD, c.inj.mono hD, hC,
    fun _ hz => c.level _ (hD hz), c.smooth.continuousOn, fun _ hz => c.pos _ (hD hz),
    fun _ hz => c.equation _ (hD hz)⟩

theorem TransverseOrbit.image_disjoint (h : c.TransverseOrbit W C O) :
    Disjoint (c.proj '' O) P := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hp
  obtain ⟨y, hy, he⟩ := c.neck.ge hp
  exact disjoint_left.mp h.2.1 hx ((c.inj (c.safe hy) (h.1 hx) he) ▸ hy)

/-- The change from regularized to physical coordinates preserves distinct
geometric curves even when their closures contain the same periodic orbit. -/
theorem image_injective (c : PhysicalChart φ m E P) (W : Bool → Set X) (C : Set Phase) :
    InjOn (image c.proj) {O | c.TransverseOrbit W C O} := by
  have mono {A B : Set X} (ha : A ⊆ c.D) (hb : B ⊆ c.D)
      (he : c.proj '' A ⊆ c.proj '' B) : A ⊆ B := by
    intro x hx
    obtain ⟨z, hz, eq⟩ := he (mem_image_of_mem _ hx)
    exact c.inj (hb hz) (ha hx) eq ▸ hz
  intro A hA B hB he
  exact Subset.antisymm (mono hA.1 hB.1 he.le) (mono hB.1 hA.1 he.ge)

theorem approach (c : PhysicalChart φ m E P) :
    Tendsto (fun x => Metric.infDist (c.proj x) P) (𝓝ˢ c.Q) (𝓝 0) := by
  intro U hU
  refine mem_nhdsSet_iff_forall.mpr fun z hz => ?_
  have hp : c.proj z ∈ P := c.neck.le (mem_image_of_mem _ hz)
  have hc := (Metric.continuous_infDist_pt P).continuousAt.comp
    (c.cont.continuousAt (c.regular.mem_nhds (c.safe hz)))
  exact hc (by rw [Function.comp_apply, Metric.infDist_zero_of_mem hp]; exact hU)

/-- Assemble a whole orbit and two local sheet variations after the three
clock changes. The two one-sided variations can have different speeds. -/
theorem TransverseOrbit.of_times (h : c.TransverseOrbit W C O)
    (ho : range (fun t => φ t y) = O)
    (ht : ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ Solution m E (fun t => c.proj (φ (τ t) y)))
    (hb : Tendsto (fun t => φ t y) atBot (𝓝ˢ c.Q))
    (hf : Tendsto (fun t => φ t y) atTop (𝓝ˢ c.Q))
    (hx : ∃ u v, TailVariation m E P false (c.proj y) u ∧ TailVariation m E P true (c.proj y) v ∧
      LinearIndependent ℝ ![field m (c.proj y), u, v]) :
    Homoclinic m E P C (c.proj '' O) := by
  obtain ⟨τ, hτ, sol⟩ := ht
  have hr : range (fun t => c.proj (φ (τ t) y)) = c.proj '' O := by
    rw [← ho, ← range_comp]
    exact τ.surjective.range_comp (c.proj ∘ fun t => φ t y)
  refine ⟨_, sol, hr, h.2.2.1.image_subset, h.image_disjoint, ?_, ?_, ?_⟩
  · exact c.approach.comp (hb.comp τ.tendsto_atBot)
  · exact c.approach.comp (hf.comp τ.tendsto_atTop)
  · rwa [hτ, φ.map_zero_apply]

theorem Alternative.infinite_of_projection (h : c.Alternative W C)
    (hp : ∀ O, c.TransverseOrbit W C O → Homoclinic m E P C (c.proj '' O)) :
    {A | Homoclinic m E P C A}.Infinite := by
  apply (h.multiplicity.image (c.image_injective W C)).mono
  rintro _ ⟨O,ho,rfl⟩
  exact hp O ho

end PhysicalChart
end Neck
