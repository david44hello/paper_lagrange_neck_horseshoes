-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Travel

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- Once there is a continuous global time, a single confined hit suffices. -/
structure InteriorData (s : Sections X) (B : Set X) : Prop extends s.InteriorGeometry B where
  one_hit : ∃ x t, s.ConfinedHit B x t

variable {s : Sections X} {B : Set X}

/-- Disjointness rules out zero time. Any boundary contact would lie strictly
between departure and arrival, allowing small shifts of either sign. -/
theorem InteriorGeometry.confined_of_closure (h : s.InteriorGeometry B) {x t : ℝ}
    (hh : s.Hit x t) (ht : 0 ≤ t)
    (hk : ∀ u ∈ Icc 0 t, s.flow u (s.depart x) ∈ closure B) :
    s.ConfinedHit B x t := by
  have hd : s.depart x ∈ range s.depart := mem_range_self x
  refine ⟨hh, ht.lt_of_ne ?_, ?_⟩
  · rintro rfl
    unfold Hit at hh
    rw [s.flow.map_zero'] at hh
    exact Set.disjoint_left.mp h.disjoint hd hh
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu₀
  · rw [s.flow.map_zero']
    exact h.depart_subset hd
  rcases hu.2.eq_or_lt with rfl | hut
  · exact h.arrive_subset hh
  by_contra hout
  rcases h.boundary _ ⟨hk u hu, hout⟩ with htrap | hcross
  · have hb := (htrap (-u)).2
    rw [← s.flow.map_add, neg_add_cancel, s.flow.map_zero'] at hb
    exact hb (h.depart_subset hd)
  · have hn : Ioo (-u) (t - u) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr hu₀) (sub_pos.mpr hut)
    obtain ⟨v, hv, hvt⟩ := (hcross.and_eventually (eventually_mem_set.mpr hn)).exists
    rw [← s.flow.map_add] at hv
    exact hv (hk (v + u) ⟨by linarith [hvt.1], (lt_sub_iff_add_lt.mp hvt.2).le⟩)

/-- Use the same compact parameter interval for flights of different lengths. -/
theorem flight_time_image {t : ℝ} (ht : 0 ≤ t) :
    (· * t) '' Icc (0 : ℝ) 1 = Icc 0 t := by
  simpa only [zero_mul, one_mul] using image_mul_right_Icc zero_le_one ht

/-- Continuous dependence at each fixed fraction of the flight places
the limiting segment in the closure. Boundary dynamics then put it in B. -/
theorem InteriorGeometry.closed_confined_hits (h : s.InteriorGeometry B) (ht : s.TravelData) :
    IsClosed (Flight.graph (s.ConfinedHit B)) := by
  let f (p : Param) (v : ℝ) := s.flow (v * p.2) (s.depart p.1)
  have he : Flight.graph (s.ConfinedHit B) = Flight.graph s.Hit ∩
      ({p : Param | 0 ≤ p.2} ∩ {p | MapsTo (f p) (Icc 0 1) (closure B)}) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hh, hp, hb⟩
      rw [← flight_time_image hp.le] at hb
      exact ⟨hh, hp.le, fun _ hv => subset_closure (forall_mem_image.mp hb hv)⟩
    · rintro ⟨hh, hp, hk⟩
      apply h.confined_of_closure hh hp
      rw [← flight_time_image hp]
      exact forall_mem_image.mpr hk
  rw [he]
  refine (s.closed_hits ht.depart_cont ht.arrive_closed).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_closure.setOfPred_mapsTo ?_))
  intro v _
  exact s.flow.cont'.comp ((continuous_const.mul continuous_snd).prodMk
    (ht.depart_cont.comp continuous_fst))

/-- Compactness gives a common neighborhood for all fractions of the flight. -/
theorem InteriorGeometry.eventually_confined_iff (h : s.InteriorGeometry B)
    (ht : s.TravelData) {x t : ℝ} (hh : s.ConfinedHit B x t) :
    ∀ᶠ p : Param in 𝓝 (x, t), s.ConfinedHit B p.1 p.2 ↔ s.Hit p.1 p.2 := by
  obtain ⟨_, hp, hb⟩ := hh
  rw [← flight_time_image hp.le] at hb
  have hc : Continuous (fun q : Param × ℝ => s.flow (q.2 * q.1.2) (s.depart q.1.1)) :=
    s.flow.cont'.comp ((continuous_snd.mul continuous_fst.snd).prodMk
      (ht.depart_cont.comp continuous_fst.fst))
  have hn : ∀ᶠ p : Param in 𝓝 (x, t), ∀ v ∈ Icc (0 : ℝ) 1,
      s.flow (v * p.2) (s.depart p.1) ∈ B := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro v hv
    exact (h.isOpen.preimage hc).eventually_mem (forall_mem_image.mp hb hv)
  have hpos : ∀ᶠ p : Param in 𝓝 (x, t), 0 < p.2 :=
    (isOpen_lt continuous_const continuous_snd).eventually_mem hp
  filter_upwards [hn, hpos] with p hseg hpt
  refine ⟨fun hhit => hhit.1, fun hhit => ⟨hhit, hpt, ?_⟩⟩
  rw [← flight_time_image hpt.le]
  exact forall_mem_image.mpr fun _ hv => hseg _ hv

theorem InteriorGeometry.local_section (h : s.InteriorGeometry B) (ht : s.TravelData) :
    Flight.LocalSection (s.ConfinedHit B) := by
  intro x t hh
  obtain ⟨f, F, hf, hF, he⟩ := ht.local_section x t hh.1
  refine ⟨f, F, hf, hF, ?_⟩
  filter_upwards [h.eventually_confined_iff ht hh, he] with p hp hq
  exact hp.trans hq

theorem TravelData.confined_periodic (ht : s.TravelData) (B : Set X) (x t : ℝ) :
    s.ConfinedHit B (x + 2 * π) t ↔ s.ConfinedHit B x t := by
  unfold ConfinedHit
  rw [ht.hit_periodic, ht.depart_periodic]

theorem TravelData.confined_variation_bound (ht : s.TravelData) (B : Set X) :
    ∃ C, Flight.VariationBound (s.ConfinedHit B) C := by
  obtain ⟨C, hv⟩ := ht.variation_bound
  exact ⟨C, fun a b hab hlen T hc hh =>
    hv a b hab hlen T hc (fun x hx => (hh x hx).1)⟩

/-- Continuation for the restricted relation uses no coincidence hypothesis. -/
theorem InteriorGeometry.global_time (h : s.InteriorGeometry B) (ht : s.TravelData)
    (hm : ¬ {x | ∃ t, s.ConfinedHit B x t}.Countable) :
    ∃ C T, Flight.GlobalTime (s.ConfinedHit B) C T := by
  obtain ⟨C, hv⟩ := ht.confined_variation_bound B
  exact ⟨C, Flight.exists_global_time (fun _ _ _ hu hv => ht.hit_unique hu.1 hv.1)
    (ht.confined_periodic B) (h.closed_confined_hits ht) hm (h.local_section ht) hv⟩

/-- On a continuous full graph the angles with a confined flight form a
clopen set. Uniqueness puts the given confined hit on this graph. -/
theorem InteriorData.confined_of_global_time (h : s.InteriorData B) (ht : s.TravelData)
    {C : ℝ} {T : ℝ → ℝ} (hT : Flight.GlobalTime s.Hit C T) :
    ∀ x, s.ConfinedHit B x (T x) := by
  let D := {x | s.ConfinedHit B x (T x)}
  have hc : Continuous (fun x => (x, T x)) := continuous_id.prodMk hT.continuous
  have hcl : IsClosed D := (h.closed_confined_hits ht).preimage hc
  have hop : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hn := hc.continuousAt (x := x) |>.tendsto.eventually (h.eventually_confined_iff ht hx)
    exact hn.mono fun y hy => hy.mpr (hT.hit y)
  obtain ⟨x, t, hh⟩ := h.one_hit
  have he : t = T x := (hT.hit_iff x t).mp hh.1
  subst t
  have hall : D = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨x, hh⟩
  exact fun y => show y ∈ D from hall.symm ▸ mem_univ y

theorem TravelData.compact_flightSegments (ht : s.TravelData) {T : ℝ → ℝ}
    (hc : Continuous T) (hp : ∀ x, 0 ≤ T x) : IsCompact (s.flightSegments T) := by
  let f (p : Param) := s.flow (p.2 * T p.1) (s.depart p.1)
  have hf : Continuous f := s.flow.cont'.comp
    ((continuous_snd.mul (hc.comp continuous_fst)).prodMk (ht.depart_cont.comp continuous_fst))
  have he : s.flightSegments T = f '' (Icc 0 (2 * π) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      rw [← flight_time_image (hp x)] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact ⟨(x, v), ⟨hx, hv⟩, rfl⟩
    · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
      refine ⟨x, hx, v * T x, ?_, rfl⟩
      rw [← flight_time_image (hp x)]
      exact mem_image_of_mem _ hv
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image hf

theorem flightSegments_subset {T : ℝ → ℝ} (hh : ∀ x, s.ConfinedHit B x (T x)) :
    s.flightSegments T ⊆ B := by
  rintro _ ⟨x, _, u, hu, rfl⟩
  exact (hh x).2.2 u hu

/-- The same compact family contains the segments at all lifted angles. -/
theorem TravelData.mem_flightSegments (ht : s.TravelData) {T : ℝ → ℝ}
    (hp : Function.Periodic T (2 * π)) (x : ℝ) {u : ℝ} (hu : u ∈ Icc 0 (T x)) :
    s.flow u (s.depart x) ∈ s.flightSegments T := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos x 0
  rw [zero_add] at hn
  refine ⟨_, Ico_subset_Icc_self hn, u, ?_, ?_⟩
  · rwa [hp.zsmul]
  · rw [ht.depart_periodic.zsmul]

/-- A continuous full time gives coincidence: the degree-one terminal
lift covers the arrival circle, so the two orbit saturations agree. -/
theorem TravelData.coincide_of_full (ht : s.TravelData) (hf : s.Full) : s.Coincide := by
  obtain ⟨T, hc, hh⟩ := hf
  have hp : Function.Periodic T (2 * π) := fun x =>
    ht.hit_unique ((ht.hit_periodic x _).mp (hh _)) (hh x)
  obtain ⟨A, ha, he⟩ := ht.lift_full hc hh
  have hs := surjective_of_degree_one ha (ht.degree_one hc hp ha he)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, t, rfl⟩
    exact ⟨A x, t - T x, by rw [← he, ← s.flow.map_add, sub_add_cancel]⟩
  · rintro _ ⟨y, t, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, t + T x, by rw [s.flow.map_add, he]⟩

/-- Once a confined hit exists at every angle, uniqueness excludes any
additional unrestricted hits, even at negative times. -/
theorem TravelData.unrestricted_global_time (ht : s.TravelData) {C : ℝ} {T : ℝ → ℝ}
    (hT : Flight.GlobalTime (s.ConfinedHit B) C T) : Flight.GlobalTime s.Hit C T := by
  refine ⟨?_, hT.continuous, hT.periodic, hT.variation⟩
  intro x u
  exact ⟨fun hh => ht.hit_unique hh (hT.hit x).1, fun he => ((hT.hit_iff x u).mpr he).1⟩

/-- Uncountably many source angles with a positive confined hit suffice.
Continuation first constructs the confined time. Coincidence follows, and
uniqueness identifies the time in the analytic lift with that same time. -/
theorem confined_travel_analytic (ht : s.TravelData) (hr : s.AnalyticTerminal)
    (h : s.InteriorGeometry B) (hm : ¬ {x | ∃ t, s.ConfinedHit B x t}.Countable) :
    ∃ (C : ℝ) (T : ℝ → ℝ) (A : ℝ ≃o ℝ), Flight.GlobalTime s.Hit C T ∧
      Flight.GlobalTime (s.ConfinedHit B) C T ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * π) = A x + 2 * π) ∧
      (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧ (∀ x, AnalyticAt ℝ A.symm x) ∧
      IsCompact (s.flightSegments T) ∧ s.flightSegments T ⊆ B := by
  obtain ⟨C, T, hB⟩ := h.global_time ht hm
  have hT := ht.unrestricted_global_time hB
  have hc := ht.coincide_of_full ⟨T, hT.continuous, hT.hit⟩
  obtain ⟨_, U, A, hU, he, hd, ha, hp, hi⟩ := travel_analytic ht hc hr
  have heq : U = T := funext fun x => (hT.hit_iff x _).mp (hU.hit x)
  subst U
  exact ⟨C, T, A, hT, hB, he, hd, ha, hp, hi,
    ht.compact_flightSegments hT.continuous (fun x => (hB.hit x).2.1.le),
    flightSegments_subset hB.hit⟩

/-- On coincident branches one positive confined hit suffices for the
whole circle. All intermediate points belong to a compact subset of B. -/
theorem confined_circle (ht : s.TravelData) (hr : s.AnalyticTerminal)
    (hc : s.Coincide) (h : s.InteriorData B) :
    ∃ (T : ℝ → ℝ) (A : ℝ ≃o ℝ), Continuous T ∧ Function.Periodic T (2 * π) ∧
      (∃ M, ∀ x, |T x| ≤ M) ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * π) = A x + 2 * π) ∧
      (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧ (∀ x, AnalyticAt ℝ A.symm x) ∧
      (∀ x, 0 < T x) ∧ (∀ x, ∀ u ∈ Icc 0 (T x), s.flow u (s.depart x) ∈ B) ∧
      IsCompact (s.flightSegments T) ∧ s.flightSegments T ⊆ B := by
  obtain ⟨_, T, A, hT, he, hd, ha, hp, hi⟩ := travel_analytic ht hc hr
  have hB := h.confined_of_global_time ht hT
  exact ⟨T, A, hT.continuous, hT.periodic, hT.bounded, he, hd, ha, hp, hi,
    fun x => (hB x).2.1, fun x => (hB x).2.2,
    ht.compact_flightSegments hT.continuous (fun x => (hB x).2.1.le),
    flightSegments_subset hB⟩

end Sections
end Neck
