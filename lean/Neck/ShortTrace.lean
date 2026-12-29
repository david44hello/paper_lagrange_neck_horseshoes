-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Connections
public import Neck.BoundedVisit

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Neck

variable {Y : Type*} [TopologicalSpace Y]

/-- Pull back the graph equation by a spatial submersion. A preimage
of the vertical unit vector differentiates the height to one. -/
private theorem short_regular_level {S : Param → Param → Prop} {p z : Param}
    {ψ : Param × ℝ → ℝ} {δ : ℝ} {Q : Param × Param → Param}
    (h : Sheet.Domain S p ψ δ) (hQ : AnalyticAt ℝ Q (p, z))
    (hs : Function.Surjective (fderiv ℝ (fun y => Q (p, y)) z)) (hx : |(Q (p, z)).1| < δ) :
    ∃ F : Param × Param → ℝ, AnalyticAt ℝ F (p, z) ∧
      fderiv ℝ (fun y => F (p, y)) z ≠ 0 ∧ ∀ᶠ v in 𝓝 (p, z), S v.1 (Q v) ↔ F v = 0 := by
  have hb : AnalyticAt ℝ (fun v => (v.1, (Q v).1)) (p, z) :=
    analyticAt_fst.prod (analyticAt_fst.comp hQ)
  have hm : (p, (Q (p, z)).1) ∈ ball p δ ×ˢ ball (0 : ℝ) δ :=
    ⟨mem_ball_self ((abs_nonneg _).trans_lt hx),
      by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hx⟩
  have hψ := h.analytic _ hm
  refine ⟨fun v => (Q v).2 - ψ (v.1, (Q v).1),
    (analyticAt_snd.comp hQ).sub (hψ.comp_of_eq hb rfl), ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hs (0, 1)
    have dQ := hQ.curry_right.differentiableAt.hasFDerivAt
    have dψ := hψ.curry_right.differentiableAt.hasFDerivAt
    have d := dQ.snd.sub (dψ.comp z dQ.fst)
    intro hz
    have he := DFunLike.congr_fun (d.fderiv.symm.trans hz) u
    simp [ContinuousLinearMap.comp_apply, hu] at he
  · filter_upwards [hb.continuousAt.eventually
      ((isOpen_ball.prod isOpen_ball).mem_nhds hm)] with v hv
    exact (h.test _ hv.1 _ hv.2 (Q v).2).trans sub_eq_zero.symm

/-- The base visit determines a coordinate on the implicit curve. On each
nearby curve the same time bound holds on a germ around every nearby point. -/
private theorem ShortReturnAt.chart {R : Param → Param → Y → Prop} {time : Y → ℝ}
    {p z : Param} {w : Y} (h : ShortReturnAt R time p z w) (hv : R p z w) :
    ∃ (G : Param → ℝ → Param) (M : ℝ), G p 0 = z ∧
      ContDiffAt ℝ 1 (Function.uncurry G) (p, 0) ∧ TraceCoord (R p) z w (G p) ∧
      ∀ᶠ b in 𝓝 (p, (0 : ℝ)), DifferentiableAt ℝ (G b.1) b.2 ∧
        ∀ᶠ t in 𝓝 b.2, ∃ l : Y, |time l| ≤ M ∧ R b.1 (G b.1 t) l := by
  obtain ⟨T, a, ν, hT, h0, ha, hν, hd, r, hr, htest⟩ := h
  obtain ⟨ψ, _, s, hs, hdom⟩ := Sheet.exists_stable ha hν hT.analyticAt h0 hd
  have he := lt_min hr hs
  obtain ⟨δ, hδ, hsheet, _⟩ := hdom (min r s) ⟨he, min_le_right _ _⟩
  obtain ⟨Q, hQ, hsurj, hx, hvisit, M, hlift⟩ :=
    htest (min r s) ⟨he, min_le_left _ _⟩ δ hδ
  obtain ⟨F, hF, hD, hiff⟩ := short_regular_level hsheet hQ.analyticAt hsurj hx
  have hzero : ∀ᶠ v in 𝓝 (z, w), R p v.1 v.2 → F (p, v.1) = 0 := by
    have hc : ContinuousAt (fun v : Param × Y => (p, v.1)) (z, w) :=
      continuousAt_const.prodMk continuousAt_fst
    filter_upwards [hvisit, hc.eventually hiff] with v h₁ h₂ hR
    exact h₂.mp (h₁ hR)
  have hz := hzero.self_of_nhds hv
  obtain ⟨g, u, hg, dg, hu, du, hcover, harc⟩ := exists_level_chart hF.contDiffAt hD
  refine ⟨Function.curry g, M, hg, dg, ⟨u, hu, du, ?_, ?_⟩, ?_⟩
  · filter_upwards [hzero, (continuousAt_fst (p := (z, w))).eventually hcover] with v h₁ h₂ hR
    exact h₂ ((h₁ hR).trans hz.symm)
  · have ht : ContinuousAt (fun t : ℝ => (p, t)) 0 := by fun_prop
    exact (ht.eventually harc).mono fun _ hb => hb.2
  · have ht : Tendsto (fun b : Param × ℝ => (b.1, g b)) (𝓝 (p, 0)) (𝓝 (p, z)) := by
      rw [← hg]
      exact continuousAt_fst.prodMk dg.continuousAt
    have hbound : ∀ᶠ b in 𝓝 (p, (0 : ℝ)), ∃ l : Y, |time l| ≤ M ∧ R b.1 (g b) l := by
      filter_upwards [harc, ht.eventually hiff, ht.eventually hlift] with b hb hi hl
      exact hl (hi.mpr (hb.1.trans hz))
    filter_upwards [dg.eventually (by simp), hbound.eventually_nhds] with b hd hb
    have ds := (hasFDerivAt_prodMk_right (𝕜 := ℝ) b.1 b.2).differentiableAt
    exact ⟨(hd.differentiableAt one_ne_zero).comp b.2 ds, ds.continuousAt.eventually hb⟩

namespace Sections

variable {X : Type*} [MetricSpace X]

/-- The original lifts identify the tangents at the crossing. Bounded
flight times recover continuous lifts separately on the nearby curves. -/
theorem ShortMeeting.persists {s : Param → Sections X} {p : Param} (h : ShortMeeting s p)
    (ha : ∀ᶠ q in 𝓝 p, (s q).TravelData ∧
      (∀ ⦃x y t : ℝ⦄, (s q).flow t ((s q).depart x) = (s q).depart y → t = 0) ∧
      ∀ j z, |z.2| < (s q).width → ContinuousAt ((s q).chart j) z) :
    ∀ᶠ q in 𝓝 p, (s q).Crossing := by
  obtain ⟨c, ho, hi⟩ := h
  obtain ⟨F, M, eF, dF, hF, bo⟩ := ho.chart c.out_visit.self_of_nhds
  obtain ⟨G, N, eG, dG, hG, bi⟩ := hi.chart c.in_visit.self_of_nhds
  refine crossing_persists_of_traces (j := c.j) dF dG (eF.trans (c.meet.trans eG.symm)) ?_ ?_
  · obtain ⟨u, hu, du, hfu⟩ := hF.reparam c.out_diff c.out_cont c.out_visit
    obtain ⟨v, hv, dv, hgv⟩ := hG.reparam c.in_diff c.in_cont c.in_visit
    have hw := c.transverse
    rw [wedge_reparam bo.self_of_nhds.1 bi.self_of_nhds.1 hu du hfu hv dv hgv] at hw
    exact right_ne_zero_of_mul hw
  · filter_upwards [bo, bi, (continuousAt_fst (p := (p, (0 : ℝ)))).eventually ha] with b hf hg hq
    obtain ⟨ht, once, hc⟩ := hq
    constructor
    · obtain ⟨_, _, hw, _⟩ := hf.2.self_of_nhds
      refine ht.out_of_bounded ((hc c.j _ hw).comp hf.1.continuousAt) ⟨M, ?_⟩ once
      filter_upwards [hf.2] with t h
      obtain ⟨l, hl, hw, he⟩ := h
      exact ⟨hw, l.1, l.2, hl, he⟩
    · obtain ⟨_, _, hw, _⟩ := hg.2.self_of_nhds
      refine ht.in_of_bounded ((hc c.j _ hw).comp hg.1.continuousAt) ⟨N, ?_⟩
      filter_upwards [hg.2] with t h
      obtain ⟨l, hl, hw, ⟨x, hx⟩, he⟩ := h
      exact ⟨hw, x, l.2, hl, by rw [hx]; exact he⟩

end Sections
end Neck
