-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.TimeProjection
public import Neck.Displacement
public import Neck.Speed
public import Neck.Touch

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X] {s : Param → Sections X}
  {p : Param} {V : Set Param} {c : Clocks s} {W : Param → Bool → Set X}

theorem Visits.equal_iff (a : Visits s c W p) : (s p).Coincide ↔ W p false = W p true := by
  unfold Coincide
  rw [a.outgoing.saturation_once.1, a.incoming.saturation_once.1]

theorem Visits.out_cont (a : Visits s c W p) : Continuous (s p).depart := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  exact b.r.embedding.continuous_iff.mpr b.r.out_smooth.continuous

theorem Visits.in_cont (a : Visits s c W p) : Continuous (s p).arrive := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  exact b.r.embedding.continuous_iff.mpr b.r.in_smooth.continuous

variable [CompactSpace X]

theorem Visits.fixed (a : Visits s c W p) : (s p).HitCharts := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  obtain ⟨k⟩ := a.rate.departureClock
  intro x t θ hit
  obtain ⟨d⟩ := a.visits.boxes a.central x θ _ ((k.ham_inv x t).trans hit)
  exact d.hitChart k a.out_cont a.in_cont b.r.in_per a.in_inj a.central (k.apply_inv x t) hit

theorem Visits.travel (a : Visits s c W p) : (s p).TravelData := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  refine ⟨a.out_cont, a.in_cont, b.r.out_per, b.r.in_per, ?_, a.in_inj,
    a.incoming.saturation_once.2, a.fixed.localSection, _, _, _,
    b.r.on_lifts a.fixed.hitProjections⟩
  intro x y t he
  have hz := a.outgoing.saturation_once.2 he
  rw [hz, (s p).flow.map_zero_apply] at he
  exact a.out_inj he

omit [CompactSpace X] in
theorem Visits.localClock (a : Visits s c W p) : (s p).LocalClock := by
  obtain ⟨E,_,_,b,hb⟩ := a.strip
  exact b.localClock hb

omit [CompactSpace X] in
theorem Visits.area (a : Visits s c W p) : (s p).ContactArea := by
  obtain ⟨E,_,_,b,_⟩ := a.strip
  exact b.form.gauge.area a.localClock a.central

/-- A single uniformly positive strip around the reference parameter
allows the selected finite flights to continue. -/
theorem charts_of_visits (hV : V ∈ 𝓝 p) (ha : ∀ q ∈ V, Visits s c W q)
    (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width)
    (he : W p false = W p true) : ∃ k, Charts s V p k := by
  have hp := mem_of_mem_nhds hV
  have h := ha p hp
  have hc := h.equal_iff.mpr he
  obtain ⟨_, T, hT⟩ := h.travel.global_time_of_coincide hc
  choose! F G hF hG hr hh using fun q hq => clock_pair (ha q hq).rate.smoothClock
  let k : Clocks s := ⟨c.ham, F, G⟩
  have hb : ∀ x θ u, k.ham p u ((s p).depart x) = (s p).arrive θ →
      Nonempty (HitCoordinates k p x θ u) := by
    intro x θ u hx
    obtain ⟨b⟩ := h.visits.boxes h.central x θ u hx
    exact ⟨b.coord, b.analytic, b.chart_iff, b.transverse, b.immersion⟩
  have reg := regular_of_full (c := k) hV hw h.travel ⟨T,hT.continuous,hT.hit⟩
    h.central (hF p hp) (hG p hp) (hr p hp) (hh p hp) hb
  exact ⟨k, hp, fun q hq => (ha q hq).out_cont, fun q hq => (ha q hq).travel.depart_periodic,
    fun q hq => (ha q hq).in_per, hF, hG p hp, hr, hh p hp, reg⟩

/-- An alternative to the twist argument. One contact, forced by equal
action, identifies the continued flight locally if the branches coincide.
The identity theorem then gives equality round the whole circle. -/
theorem analytic_flight (hV : V ∈ 𝓝 p) (ha : ∀ q ∈ V, Visits s c W q)
    (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width)
    (he : W p false = W p true) :
    ∃ B : Param → ℝ, AnalyticAt ℝ B p ∧
      ∀ᶠ q in 𝓝 p, (W q false = W q true ↔ B q = 0) ∧
        (Nonempty (Passage (s q)) → (s q).StableTangent → (¬ (s q).Crossing ↔ B q = 0)) := by
  have h := ha p (mem_of_mem_nhds hV)
  obtain ⟨k,hk⟩ := charts_of_visits hV ha hw he
  obtain ⟨d, hd, ht⟩ := exists_transport hk h.travel (h.equal_iff.mpr he) h.fixed.analyticTerminal
  obtain ⟨D, hD, hde⟩ := exists_analyticAt_graph (d := d) (z := p) (fun θ _ => hd θ)
  refine ⟨_, analyticAt_discrepancyB hD, ?_⟩
  filter_upwards [hV, ht, hde] with q hq htr hq'
  obtain ⟨t⟩ := htr
  have a := ha q hq
  refine ⟨a.equal_iff.symm.trans
    (transport_test t a.travel a.localClock a.central a.radial a.area hq'), ?_⟩
  rintro ⟨m⟩ htang
  obtain ⟨b,hb,hn,E,_,_,_,flight,_⟩ := a.area (d q) t
  exact no_crossing_iff_zero m t a.out_cont htang hq' hb hn flight.area_vanishes

/-- The first conclusion does not use any reversible passage formula. -/
theorem coincidence_test (hV : V ∈ 𝓝 p) (ha : ∀ q ∈ V, Visits s c W q)
    (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width)
    (he : W p false = W p true) :
    ∃ B : Param → ℝ, AnalyticAt ℝ B p ∧
      ∀ᶠ q in 𝓝 p, (W q false = W q true ↔ B q = 0) := by
  obtain ⟨B,hB,h⟩ := analytic_flight hV ha hw he
  exact ⟨B,hB,h.mono fun _ hq => hq.1⟩

end Sections
end Neck
