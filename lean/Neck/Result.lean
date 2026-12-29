-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Shrinking
public import Neck.Criterion
public import Neck.Arcs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

variable {X : Type*} [MetricSpace X] {P : Problem} {G : Set Param}
  {W : Side → Param → Bool → Set X}

variable [CompactSpace X]

/-- Theorem 1.1. Apply the local test in two independent families.
The two witnessing points can be distinct. No fixed choice of sections
over the entire parameter range is required. -/
theorem collision_free {N : Param → Set Phase} {C : Param → Side → Set Phase}
    {r : Side → Param → Flow ℝ X}
    (hr : AboveNeck G) (hd : NeckData (model N C) G W r)
    (hdyn : NoncoincidentDynamics (model N C) G W r)
    (hs : Examples (model N C) G) :
    ∃ U Z, Band (fun m => upperLevel m - lowerLevel m) U ∧
      (∀ p ∈ U, NeckLevels p.1 (lowerLevel p.1) (upperLevel p.1) ∧
        (model N C).Geometry p ∧ IsNeck p (N p) ∧
        Chambers p.1 (lowerLevel p.1 + p.2) (N p) (C p .a) (C p .b)) ∧
      Exceptional U Z ∧
      (∀ i, LocalZero U (exceptional U (W i)) ∧ ∃ p ∈ U, p ∉ exceptional U (W i)) ∧
      (∀ p ∈ U, p ∈ Z ↔ ∃ i, W i p false = W i p true) ∧
      ∀ p ∈ U \ Z, ∀ i, W i p false ≠ W i p true ∧
        Chaos p.1 (lowerLevel p.1 + p.2) (N p) (C p i) := by
  let P := model N C
  have hl : ∀ m ∈ Ioo (0:ℝ) 1, NeckLevels m (P.lower m) (P.upper m) :=
    fun _ h => neckLevels_canonical h
  obtain ⟨U,_,hu,_,hg,_,_,hsym,_,_⟩ := exists_symmetric_bands
    (gap_continuous hl) (fun m h => sub_pos.mpr (hl m h).2.1) (gap_reflect hl)
    (G := excessRange G) (energy_near hl hr) (show (0:ℝ) < 1 by norm_num)
  have ha (p) (hp : p ∈ U) : Admissible P p := hu.location hp
  have geo (p) (hp : p ∈ U) := hd.rooms p (hg hp) (ha p hp)
  have charts (i) (p) (hp : p ∈ U) := hd.local_sections p (hg hp) (ha p hp) i
  have physical (i) (p) (hp : p ∈ U) (hne : W i p false ≠ W i p true) :
      Chaos p.1 (P.energy p) (P.neck p) (P.room p i) := by
    obtain ⟨c, _, h⟩ := hdyn p (hg hp) (ha p hp) i
    exact (h hne).chaos
  let Z (i : Side) := exceptional U (W i)
  have sub (i) : Z i ⊆ U := fun _ h => h.1
  have analyt (i) : LocalZero U (Z i) := by
    refine analytic_exception hu.1 (charts i) ?_
    intro p hp hne
    obtain ⟨O,hO⟩ := (physical i p hp hne).1.nonempty
    exact Homoclinic.connection hO
  obtain ⟨m,hsmall,D₀,hD₀,a,hx,hf⟩ := hs
  have hmass : m ∈ Ioo (0:ℝ) 1 := ⟨hsmall.1,hsmall.2.trans (by norm_num)⟩
  obtain ⟨D,hD,hor⟩ := hd.localize.exitCharts hmass hx hD₀ hf hu (fun _ h => hsym _ h) hg
  have orient (d : SunSeed) (hd : d ∈ D) (hp : d.param m ∈ U) : d.Orientation P m := by
    have he : lowerLevel (1-m) < d.energy := sub_pos.mp (ha _ hp).2.1
    have ea : P.energy (d.param m) = d.energy := by
      change lowerLevel m + (d.energy - lowerLevel (1-m)) = d.energy
      rw [lower_reflection hmass]
      simp
    exact (hor d hd hp).orientation (hD.2 d hd) hmass he ea (d.level m)
      (geo _ hp).2.2 (geo _ (hsym _ hp)).2.2
  have seed := SeedInput.of_orientation hsmall hD hu (fun _ h => hsym _ h)
    (fun p hp => (geo p hp).2.2) orient
  have example_at := seed.inside hl hu (fun _ h => hsym _ h)
    (fun p hp => (geo p hp).2.1.isNeck) (fun p hp => (geo p hp).1)
  have proper (i) : ∃ p ∈ U, p ∉ Z i := by
    obtain ⟨p,hp,hc⟩ := example_at i
    exact ⟨p, hp, fun h => (charts i p hp).noncoincidence hc h.2⟩
  have hex := exceptional_union hu hu Subset.rfl (analyt .a) (analyt .b)
    (sub .a) (sub .b) (proper .a) (proper .b)
  refine ⟨U, _, hu, fun p hp => ⟨hl _ (ha p hp).1,(geo p hp).1, (geo p hp).2.1.isNeck, (geo p hp).2.2⟩,
    hex, fun i => ⟨analyt i, proper i⟩, ?_, ?_⟩
  · intro p hp
    constructor
    · rintro ⟨_,h|h⟩
      · exact ⟨.a,h.2⟩
      · exact ⟨.b,h.2⟩
    · rintro ⟨i,h⟩
      cases i with
      | a => exact ⟨hp, Or.inl ⟨hp,h⟩⟩
      | b => exact ⟨hp, Or.inr ⟨hp,h⟩⟩
  intro p hp i
  have hne : W i p false ≠ W i p true := by
    intro he
    apply hp.2
    refine ⟨hp.1, ?_⟩
    cases i with
    | a => exact Or.inl ⟨hp.1, he⟩
    | b => exact Or.inr ⟨hp.1, he⟩
  exact ⟨hne, physical i p hp.1 hne⟩

end Neck
