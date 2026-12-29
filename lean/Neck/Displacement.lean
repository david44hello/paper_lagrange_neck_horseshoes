-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Sheet
public import Neck.Fixed
public import Neck.FlowBox

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

theorem ReturnTest.analyticAt {g : Param × ℝ → ℝ} {p : Param} {θ : ℝ}
    (h : ReturnTest g p θ) : AnalyticAt ℝ g (p,θ) := by
  obtain ⟨r,hr,hu⟩ :=
    Sheet.exists_stable_trace_of_cone h.small h.large h.return_map.analyticAt h.fixes h.diagonal
  obtain ⟨R,hR,hb⟩ := h.reaches
  have hmin := lt_min hr hR
  obtain ⟨δ,hδ,ht⟩ := hu (min r R) ⟨hmin,min_le_left _ _⟩
  obtain ⟨Q,hQ,hx,hc,hsel,hv⟩ := hb (min r R) ⟨hmin,min_le_right _ _⟩ δ hδ
  obtain ⟨u,hg⟩ := ht hQ.analyticAt hx hc hv
  have hl : Tendsto (fun z => (z, u z)) (𝓝 (p,θ)) (𝓝 ((p,θ),g (p,θ))) := by
    have he : u (p,θ) = g (p,θ) := hg.value
    rw [← he]
    exact continuousAt_id.prodMk_nhds hg.analyticAt.continuousAt
  apply hg.analyticAt.congr
  filter_upwards [hl.eventually hsel,hg.along] with z hs hz
  exact (hs hz).symm

namespace Sections
variable {X : Type*} [MetricSpace X] {s : Param → Sections X}
  {c : Clocks s} {p : Param} {x θ v u : ℝ}

def AnnulusCoordinates.center (h : AnnulusCoordinates c p x θ v u)
    (hit : c.ham p u ((s p).depart x) = (s p).chart false (θ,v)) :
    ExtendedCoordinates c p x θ v u := by
  refine ⟨centered h.F h.b h.a, ?_, ?_, h.transverse, h.immersion⟩
  · let y : Param × ℝ × ℝ → HitVars := fun z => h.F (z,h.b (z.1,z.2.1))
    have hb : AnalyticAt ℝ (fun z : Param × ℝ × ℝ => h.b (z.1,z.2.1)) (p,x,u) :=
      h.source_test.analyticAt.comp_of_eq
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
    have hy : AnalyticAt ℝ y (p,x,u) :=
      (Elliptic.analytic_transport h.segment).comp_of_eq (analyticAt_id.prod hb) rfl
    have he : (y (p,x,u)).1 = θ := congrArg Prod.fst (h.chart_iff.self_of_nhds.mp hit)
    have ha : AnalyticAt ℝ (fun z => h.a (z.1,(y z).1)) (p,x,u) :=
      h.target_test.analyticAt.comp_of_eq
        (analyticAt_fst.prod (analyticAt_fst.comp hy)) (Prod.ext rfl he)
    exact (analyticAt_fst.comp hy).prod
      (((analyticAt_fst.comp (analyticAt_snd.comp hy)).sub ha).prod
      (analyticAt_snd.comp (analyticAt_snd.comp hy)))
  · filter_upwards [h.chart_iff] with z hz
    rw [hz]
    simp only [centered, Prod.mk.injEq]
    constructor
    · intro he
      rw [he]
      simp
    · rintro ⟨h₁,h₂,h₃⟩
      exact Prod.ext h₁ (Prod.ext (by rw [← h₁]; exact sub_eq_iff_eq_add.mp h₂) h₃)

theorem CentralVisits.boxes (h : CentralVisits c p)
    (hin : ∀ θ, (s p).chart false (θ, 0) = (s p).arrive θ)
    (x θ u : ℝ) (hit : c.ham p u ((s p).depart x) = (s p).arrive θ) :
    Nonempty (HitCoordinates c p x θ u) := by
  obtain ⟨a⟩ := h x θ u hit
  exact ⟨(a.center (hit.trans (hin θ).symm)).toHitCoordinates⟩

end Sections
end Neck
