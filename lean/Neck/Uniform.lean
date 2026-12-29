-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real Metric
abbrev Slice := Param × ℝ
/-- Locally the selected hit is a regular zero of three equations in the three
unknowns (angular offset, transverse displacement and flight time). No global first return is required. -/
def SimpleHit (R : Slice → HitVars → Prop) (x : Slice) (y : HitVars) : Prop :=
  ∃ F : Slice × HitVars → HitVars, AnalyticAt ℝ F (x,y) ∧
    (fderiv ℝ F (x,y) ∘L .inr ℝ Slice HitVars).IsInvertible ∧
    ∀ᶠ w in 𝓝 (x,y), R w.1 w.2 ↔ F w = F (x,y)

theorem SimpleHit.branch {R : Slice → HitVars → Prop} {x : Slice} {y : HitVars}
    (hs : SimpleHit R x y) :
    ∃ g : Slice → HitVars, AnalyticAt ℝ g x ∧ g x = y ∧
      ∀ᶠ z in 𝓝 (x,y), R z.1 z.2 ↔ g z.1 = z.2 := by
  obtain ⟨F, hF, hi, he⟩ := hs
  obtain ⟨g, hg, hgy, _, h⟩ := exists_analyticAt_implicit hF hi
  exact ⟨g, hg, hgy, (he.and h).mono fun _ h' => h'.1.trans h'.2⟩

namespace Gluing

variable {p : Param} {T : ℝ → HitVars} {R : Slice → HitVars → Prop}

/-- One radius separates the chosen solutions from all other visits. -/
theorem uniform_uniqueness (hc : Continuous T) (ht : Function.Periodic T (2 * π))
    (hp : ∀ q, Function.Periodic (fun θ => R (q,θ)) (2 * π))
    (hs : ∀ θ, SimpleHit R (p,θ) (T θ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ θ : ℝ,
      {y | dist y (T θ) < δ ∧ R (q,θ) y}.Subsingleton := by
  let P (u : Param × ℝ) (θ : ℝ) :=
    {y | dist y (T θ) < u.2 ∧ R (u.1,θ) y}.Subsingleton
  have hall : ∀ᶠ u in 𝓝 (p, (0:ℝ)), ∀ θ ∈ Icc 0 (2 * π), P u θ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ _
    obtain ⟨g, _, _, he⟩ := (hs θ).branch
    obtain ⟨U, V, hU, hpU, hV, htV, he'⟩ := mem_nhds_prod_iff'.mp he
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds htV)
    let f : (Param × ℝ) × ℝ → Slice := fun z => (z.1.1, z.2)
    have hf : Continuous f := continuous_fst.fst.prodMk continuous_snd
    have hsmall : Continuous (fun z : (Param × ℝ) × ℝ => z.1.2 + dist (T z.2) (T θ)) :=
      continuous_fst.snd.add ((hc.comp continuous_snd).dist continuous_const)
    have h0 : (0:ℝ) + dist (T θ) (T θ) < r := by simpa
    filter_upwards [hf.continuousAt.eventually (hU.mem_nhds hpU),
      hsmall.continuousAt.eventually (gt_mem_nhds h0)] with z hz hδ
    have hsol (y : HitVars) (hy : dist y (T z.2) < z.1.2 ∧ R (f z) y) : g (f z) = y := by
      have hv : y ∈ V := hball (show dist y (T θ) < r from
        (dist_triangle y (T z.2) (T θ)).trans_lt ((add_lt_add_left hy.1 _).trans hδ))
      exact (he' (a := (f z,y)) ⟨hz,hv⟩).mp hy.2
    exact fun y hy y' hy' => (hsol y hy).symm.trans (hsol y' hy')
  obtain ⟨U, V, hU, hpU, hV, htV, hUV⟩ := mem_nhds_prod_iff'.mp hall
  obtain ⟨δ, hδ, hδV⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (hV.mem_nhds htV))) :
      ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi 0 ∧ δ ∈ V).exists
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hU.mem_nhds hpU] with q hq θ
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hn
  have h := hUV (a := (q,δ)) ⟨hq,hδV⟩ _ (Ico_subset_Icc_self hn)
  dsimp only [P] at h
  rw [ht.zsmul n θ, show R (q,θ + n • (2 * π)) = R (q,θ) from (hp q).zsmul n θ] at h
  exact h

/-- Glue the analytic germs by uniqueness inside a fixed tube. The resulting
branch is periodic and analytic at every point on the reference circle. -/
theorem periodic_solution (hc : Continuous T) (ht : Function.Periodic T (2 * π))
    (hp : ∀ q, Function.Periodic (fun θ => R (q,θ)) (2 * π))
    (hs : ∀ θ, SimpleHit R (p,θ) (T θ)) :
    ∃ g : Slice → HitVars, (∀ q, Function.Periodic (fun θ => g (q,θ)) (2 * π)) ∧
      (∀ θ, g (p,θ) = T θ) ∧ (∀ θ, AnalyticAt ℝ g (p,θ)) ∧
      ∀ᶠ q in 𝓝 p, ∀ θ, R (q,θ) (g (q,θ)) := by
  obtain ⟨δ, hδ, hu⟩ := uniform_uniqueness hc ht hp hs
  let g (x : Slice) := Classical.epsilon fun y => dist y (T x.2) < δ ∧ R x y
  have hg (q) : Function.Periodic (fun θ => g (q,θ)) (2 * π) := by
    intro θ
    dsimp only [g]
    rw [ht θ, show R (q,θ + 2 * π) = R (q,θ) from hp q θ]
  have hl (θ) : g (p,θ) = T θ ∧ AnalyticAt ℝ g (p,θ) ∧
      ∀ᶠ x in 𝓝 (p,θ), R x (g x) := by
    obtain ⟨f, hf, hfθ, he⟩ := (hs θ).branch
    have hfc : Tendsto (fun x => (x, f x)) (𝓝 (p,θ)) (𝓝 ((p,θ), T θ)) :=
      continuousAt_id.prodMk_nhds (hfθ ▸ hf.continuousAt.tendsto)
    have hnear : ∀ᶠ x in 𝓝 (p,θ), dist (f x) (T x.2) < δ := by
      refine (hf.continuousAt.dist (hc.continuousAt.comp continuousAt_snd)).eventually
        (gt_mem_nhds (a := δ) ?_)
      simpa [hfθ, Function.comp_apply] using hδ
    have hhit : ∀ᶠ x in 𝓝 (p,θ), R x (f x) :=
      (hfc.eventually he).mono fun _ h => h.mpr rfl
    have heq : f =ᶠ[𝓝 (p,θ)] g := by
      filter_upwards [continuousAt_fst.tendsto.eventually hu, hnear, hhit] with x hx hn hh
      exact hx x.2 ⟨hn,hh⟩ (Classical.epsilon_spec ⟨f x, hn, hh⟩)
    refine ⟨heq.self_of_nhds.symm.trans hfθ, hf.congr heq, ?_⟩
    filter_upwards [hhit,heq] with x h e
    rwa [← e]
  refine ⟨g, hg, fun θ => (hl θ).1, fun θ => (hl θ).2.1, ?_⟩
  have h : ∀ᶠ q in 𝓝 p, ∀ θ ∈ Icc 0 (2 * π), R (q,θ) (g (q,θ)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => (hl θ).2.2
  filter_upwards [h] with q hq θ
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hn
  have he := hq _ (Ico_subset_Icc_self hn)
  rw [show R (q,θ + n • (2 * π)) = R (q,θ) from (hp q).zsmul n θ,
    show g (q,θ + n • (2 * π)) = g (q,θ) from (hg q).zsmul n θ] at he
  exact he

end Gluing
end Neck
