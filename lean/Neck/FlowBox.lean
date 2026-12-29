-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Elliptic
public import Neck.AnalyticFlow
public import Neck.Sheet
public import Neck.Uniform

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

namespace Elliptic

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Y} {u : ℝ} {F : ℝ × Y → HitVars}

theorem Segment.analyticAt (h : Segment F b u) : AnalyticAt ℝ F (u,b) := by
  have ht : AnalyticAt ℝ h.trajectory (u,b) :=
    analyticAt_solution_of_isPreconnected (f := ode) isPreconnected_uIcc
      left_mem_uIcc right_mem_uIcc h.start (fun t ht => analyticAt_ode (h.mass t ht))
      h.cont h.solves
  exact (h.coords.comp ht).congr h.evaluated

theorem Transition.analyticAt [CompleteSpace Y] {Q : Y → Param} (h : Transition Q b) :
    AnalyticAt ℝ Q b := by
  obtain ⟨t,R,τ,⟨a⟩,hc,hd,he⟩ := h
  let f (z : Y × ℝ) := (R (z.2,z.1)).2.2
  have hswap : AnalyticAt ℝ (fun z : Y × ℝ => (z.2,z.1)) (b,t) :=
    analyticAt_snd.prod analyticAt_fst
  have hf : AnalyticAt ℝ f (b,t) :=
    analyticAt_snd.comp (analyticAt_snd.comp (a.analyticAt.comp_of_eq hswap rfl))
  have hτ : τ b = t := by
    by_contra hn
    exact (hc.eventually (eventually_ne_nhds (Ne.symm hn))).self_of_nhds rfl
  have hz : f (b,t) = 0 := by
    unfold f
    dsimp only
    rw [← hτ,he.self_of_nhds]
  obtain ⟨g,hg,hg0,_,heq⟩ := hf.exists_analyticAt_eventually_eq_zero_iff hz hd
  have hl : Tendsto (fun y => (y,τ y)) (𝓝 b) (𝓝 (b,t)) := tendsto_id.prodMk_nhds hc
  have hge : g =ᶠ[𝓝 b] τ := by
    filter_upwards [hl.eventually heq,he] with y hy hy'
    exact hy.mp (congrArg (fun v : HitVars => v.2.2) hy')
  have hT := hg.congr hge
  have hR := a.analyticAt.comp_of_eq (hT.prod analyticAt_id) (Prod.ext hτ rfl)
  apply ((analyticAt_fst.comp hR).prod (analyticAt_fst.comp (analyticAt_snd.comp hR))).congr
  filter_upwards [he] with y hy
  simp only [Function.comp_apply, id_eq, hy]

theorem analytic_transport {p : Param} {x r : ℝ} {F : (Param × ℝ × ℝ) × ℝ → HitVars}
    (h : Segment (timeFirst F) ((p,x),r) u) : AnalyticAt ℝ F ((p,x,u),r) := by
  let swap (z : (Param × ℝ × ℝ) × ℝ) := (z.1.2.2, (z.1.1,z.1.2.1),z.2)
  have hs : AnalyticAt ℝ swap ((p,x,u),r) :=
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod
      (((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd)
  exact h.analyticAt.comp_of_eq hs rfl

end Elliptic
end Neck
