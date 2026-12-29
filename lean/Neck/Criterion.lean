-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.PhysicalProjection
public import Neck.ShortTrace
public import Neck.Immersion
public import Neck.Interior

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

variable {X : Type*} [MetricSpace X] {s : Param → Sections X} {p : Param}
  {W : Param → Bool → Set X} {i : Side} {P : Problem} {c : Sections.Clocks s} {V : Set Param}

def RegularAlternative (W : Param → Bool → Set X) (p : Param) : Prop :=
  ∃ s c V, Patch W p s c V ∧ (W p false ≠ W p true → (s p).Crossing)

theorem Patch.levels (h : Patch W p s c V) (q : Param) (hq : q ∈ V) : (s q).InLevels := by
  have a := h.visits q hq
  obtain ⟨_,_,_,b,_⟩ := a.strip
  exact (h.immersion q hq).levels a.in_cont b.r.in_per a.in_inj

variable [CompactSpace X]

theorem Patch.persists (h : Patch W p s c V) (hx : (s p).Crossing) :
    ∀ᶠ q in 𝓝 p, (s q).Crossing := by
  apply (h.returns hx).persists
  filter_upwards [h.domain] with q hq
  have a := h.visits q hq
  exact ⟨a.travel,a.outgoing.saturation_once.2,h.charts q hq⟩

theorem Patch.distinct (h : Patch W p s c V) {q : Param} (hq : q ∈ V)
    (hx : (s q).Crossing) : W q false ≠ W q true := by
  intro he
  have a := h.visits q hq
  obtain ⟨_, T, hT⟩ := a.travel.global_time_of_coincide (a.equal_iff.mpr he)
  have ht := Sections.stableTangent_of_levels (h.levels q hq) a.travel.arrive_once
  exact (s q).full_no_crossing a.out_cont ht ⟨T,hT.continuous,hT.hit⟩ hx

theorem LocalSections.noncoincidence {φ : Flow ℝ X} (h : LocalSections P i W p φ)
    (hx : PhysicalConnection p.1 (P.energy p) (P.neck p) (P.room p i)) :
    W p false ≠ W p true := by
  obtain ⟨_,_,_,a,_,hi⟩ := h
  have hv := a.visits p (mem_of_mem_nhds a.domain)
  exact a.distinct (mem_of_mem_nhds a.domain)
    (hx.project_tails hi hv.travel hv.outgoing.saturation_once.2)

/-- The alternative on the larger domain concerns only regularized
connections, with no constraint on the middle segment. -/
theorem Patch.absence (h : Patch W p s c V) (alt : W p false ≠ W p true → (s p).Crossing) :
    ¬ (s p).Crossing ↔ W p false = W p true := by
  exact ⟨fun hn => by_contra fun he => hn (alt he),
    fun he hx => h.distinct (mem_of_mem_nhds h.domain) hx he⟩

/-- At a parameter without a crossing the alternative is used only at
the reference parameter. An actual passage formula turns the displacement
test into a crossing test throughout a neighborhood. -/
theorem Patch.local_test (h : Patch W p s c V) (h0 : ¬ (s p).Crossing)
    (halt : W p false ≠ W p true → (s p).Crossing)
    (hm : ∀ᶠ q in 𝓝 p, Nonempty (Sections.Passage (s q))) :
    ∃ A : Set Param, IsOpen A ∧ p ∈ A ∧ A ⊆ V ∧
      ∃ B : Param → ℝ, AnalyticOnNhd ℝ B A ∧
        ∀ q ∈ A, (¬ (s q).Crossing ↔ B q = 0) ∧ (W q false = W q true ↔ B q = 0) := by
  obtain ⟨B,hB,hf⟩ := Sections.analytic_flight h.domain h.visits h.radius ((h.absence halt).mp h0)
  obtain ⟨A,hA,ho,hp⟩ := mem_nhds_iff.mp
    (inter_mem h.domain (inter_mem hB.eventually_analyticAt (inter_mem hf hm)))
  refine ⟨A,ho,hp,fun _ hx => (hA hx).1,B,fun _ hx => (hA hx).2.1,?_⟩
  intro q hq
  obtain ⟨hv,_,⟨he,hx⟩,hm'⟩ := hA hq
  have a := h.visits q hv
  exact ⟨hx hm' (Sections.stableTangent_of_levels (h.levels q hv) a.travel.arrive_once), he⟩

theorem regular_exception {U : Set Param} (ho : IsOpen U)
    (hh : ∀ p ∈ U, RegularAlternative W p) :
    LocalZero U (exceptional U W) := by
  intro p hp
  obtain ⟨s,c,V,h,halt⟩ := hh p hp
  have hl : ∃ B : Param → ℝ, AnalyticAt ℝ B p ∧
      ∀ᶠ q in 𝓝 p, (W q false = W q true ↔ B q = 0) := by
    by_cases he : W p false = W p true
    · exact Sections.coincidence_test h.domain h.visits h.radius he
    · refine ⟨fun _ => 1, analyticAt_const, ?_⟩
      filter_upwards [h.domain,h.persists (halt he)] with q hq ht
      simp [h.distinct hq ht]
  obtain ⟨B, hB, he⟩ := hl
  obtain ⟨A,hA,oa,pa⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hp) (inter_mem hB.eventually_analyticAt he))
  refine ⟨A, oa, pa, fun _ hx => (hA hx).1, B, fun _ hx => (hA hx).2.1, ?_⟩
  intro q hq
  exact (and_iff_right (hA hq).1).trans (hA hq).2.2

theorem analytic_exception {U : Set Param} {r : Param → Flow ℝ X} (ho : IsOpen U)
    (hh : ∀ p ∈ U, LocalSections P i W p (r p))
    (halt : ∀ p ∈ U, W p false ≠ W p true →
      PhysicalConnection p.1 (P.energy p) (P.neck p) (P.room p i)) :
    LocalZero U (exceptional U W) := by
  apply regular_exception ho
  intro p hp
  obtain ⟨s,c,V,h,_,hi⟩ := hh p hp
  have hv := h.visits p (mem_of_mem_nhds h.domain)
  exact ⟨s,c,V,h,fun he =>
    (halt p hp he).project_tails hi hv.travel hv.outgoing.saturation_once.2⟩

end Neck
