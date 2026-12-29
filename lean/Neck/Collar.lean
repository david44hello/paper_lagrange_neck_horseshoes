-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Passage
public import Neck.Travel
public import Neck.Degree
public import Neck.Uniform
public import Neck.Graph

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X]

def Hits {s : Param → Sections X} (c : Clocks s) (V : Set Param)
    (x : Slice) (v : HitVars) : Prop :=
  x.1 ∈ V ∧ |v.2.1| < (s x.1).width ∧
    c.ham x.1 v.2.2 ((s x.1).depart (x.2 + v.1)) =
      (s x.1).chart false (x.2, v.2.1)

/-- Local section data before extending the reference flight. Each
regular-zero condition concerns a single hit at the reference parameter. -/
structure Charts (s : Param → Sections X) (V : Set Param) (p : Param)
    (c : Clocks s) : Prop where
  mem : p ∈ V
  depart : ∀ q ∈ V, Continuous (s q).depart
  per : ∀ q ∈ V, Function.Periodic (s q).depart (2 * π)
  per_in : ∀ q ∈ V, ∀ r, Function.Periodic (fun t => (s q).chart false (t,r)) (2 * π)
  reeb_cont : ∀ q ∈ V, Continuous (c.toReeb q)
  ham_cont : Continuous (c.toHam p)
  reeb : ∀ q ∈ V, ∀ t x, (s q).flow (c.toReeb q (t,x)) x = c.ham q t x
  ham : ∀ t x, c.ham p (c.toHam p (t,x)) x = (s p).flow t x
  regular : ∀ x θ u, c.ham p u ((s p).depart x) = (s p).arrive θ →
    SimpleHit (Hits c V) (p,θ) (x - θ, 0, u)

variable {s : Param → Sections X} {V : Set Param} {p : Param} {c : Clocks s}

theorem Charts.periodic (h : Charts s V p c) (q : Param) :
    Function.Periodic (fun θ => Hits c V (q,θ)) (2 * π) := by
  intro θ
  funext v
  by_cases hq : q ∈ V
  · simp only [Hits, add_right_comm θ (2 * π) v.1, h.per q hq _,
      show (s q).chart false (θ + 2 * π, v.2.1) = (s q).chart false (θ,v.2.1)
        from h.per_in q hq _ θ]
  · simp [Hits,hq]

theorem reference_solution (h : Charts s V p c) (ht : (s p).TravelData)
    (hc : (s p).Coincide) (hr : (s p).AnalyticTerminal) :
    ∃ T : ℝ → HitVars, Continuous T ∧ Function.Periodic T (2 * π) ∧
      (∀ θ, 0 < deriv (fun t => t + (T t).1) θ) ∧
      ∀ θ, SimpleHit (Hits c V) (p,θ) (T θ) := by
  obtain ⟨_, B, A, hB, he, hd, ha, hpos, hi⟩ := travel_analytic ht hc hr
  have hshift (θ : ℝ) : A.symm (θ + 2 * π) = A.symm θ + 2 * π := by
    apply A.injective
    rw [hd, A.apply_symm_apply, A.apply_symm_apply]
  let T : ℝ → HitVars := fun θ => (A.symm θ - θ, 0,
    c.toHam p (B (A.symm θ), (s p).depart (A.symm θ)))
  have hA : Continuous A.symm := continuous_iff_continuousAt.mpr fun θ => (hi θ).continuousAt
  refine ⟨T, (hA.sub continuous_id).prodMk (continuous_const.prodMk
    (h.ham_cont.comp ((hB.continuous.comp hA).prodMk (ht.depart_cont.comp hA)))), ?_, ?_, ?_⟩
  · intro θ
    dsimp only [T]
    rw [hshift, hB.periodic _, ht.depart_periodic _, add_sub_add_right_eq_sub]
  · intro θ
    have hf : (fun t => t + (T t).1) = A.symm := by
      funext t
      dsimp [T]
      ring
    rw [hf]
    have hn : deriv A.symm θ ≠ 0 := by
      intro hz
      have hd' := ((ha (A.symm θ)).differentiableAt.hasDerivAt.comp θ
        (hi θ).differentiableAt.hasDerivAt).deriv
      rw [show A ∘ A.symm = id from funext A.apply_symm_apply, deriv_id, hz, mul_zero] at hd'
      exact one_ne_zero hd'
    exact lt_of_le_of_ne A.symm.monotone.deriv_nonneg hn.symm
  · intro θ
    apply h.regular
    rw [h.ham, he, A.apply_symm_apply]

/-- Local analyticity is uniform round one turn, and periodicity handles
the other lifts of the same points. -/
theorem analytic_near_circle {g : Slice → HitVars}
    (hper : ∀ q, Function.Periodic (fun θ => g (q,θ)) (2 * π))
    (hg : ∀ θ, AnalyticAt ℝ g (p,θ)) :
    ∀ᶠ q in 𝓝 p, AnalyticOnNhd ℝ (fun θ => g (q,θ)) univ := by
  have hu : ∀ᶠ q in 𝓝 p, ∀ θ ∈ Icc 0 (2 * π), AnalyticAt ℝ g (q,θ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => (hg θ).eventually_analyticAt
  filter_upwards [hu] with q hq θ _
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hn
  have h : AnalyticAt ℝ (fun t : ℝ => (q, t + n • (2 * π))) θ :=
    analyticAt_const.prod (analyticAt_id.add analyticAt_const)
  apply ((hq _ (Ico_subset_Icc_self hn)).comp_of_eq h rfl).congr
  exact Eventually.of_forall fun t => (hper q).zsmul n t

/-- A single analytic graph over the incoming angle, valid on a common
parameter neighborhood. The times and inverse angles are constructed. -/
theorem exists_transport (h : Charts s V p c) (ht : (s p).TravelData)
    (hc : (s p).Coincide) (hr : (s p).AnalyticTerminal) :
    ∃ d : Param → ℝ → ℝ, (∀ θ, AnalyticAt ℝ (Function.uncurry d) (p,θ)) ∧
      ∀ᶠ q in 𝓝 p, Nonempty ((s q).Transport (d q)) := by
  obtain ⟨T, ht', hT, hd, hs⟩ := reference_solution h ht hc hr
  obtain ⟨g, hg, he, ha, hhit⟩ := Gluing.periodic_solution ht' hT h.periodic hs
  let x (q : Param) (θ : ℝ) := θ + (g (q,θ)).1
  let d (q : Param) (θ : ℝ) := (g (q,θ)).2.1
  have hx : ∀ q θ, x q (θ + 2 * π) = x q θ + 2 * π := by
    intro q θ
    unfold x
    rw [show g (q,θ + 2 * π) = g (q,θ) from hg q θ, add_right_comm]
  have hax : ∀ θ, AnalyticAt ℝ (Function.uncurry x) (p,θ) :=
    fun θ => analyticAt_snd.add (analyticAt_fst.comp (ha θ))
  have hx' : x p = fun θ => θ + (T θ).1 := by funext θ; simp [x,he]
  have hi := stable_angle_inverse hx hax (by rw [hx']; exact hd)
  refine ⟨d, fun θ => analyticAt_fst.comp (analyticAt_snd.comp (ha θ)), ?_⟩
  filter_upwards [analytic_near_circle hg ha, hhit, hi] with q hga hq huv
  have hqV := (hq 0).1
  obtain ⟨u, hu, hur⟩ := huv
  have hgc : Continuous (fun t => g (q,t)) := continuous_iff_continuousAt.mpr
    fun θ => (hga θ (mem_univ _)).continuousAt
  have hxc : Continuous (x q) := continuous_id.add hgc.fst
  refine ⟨⟨x q, fun θ => c.toReeb q ((g (q,θ)).2.2, (s q).depart (x q θ)), hxc,
    (h.reeb_cont q hqV).comp (hgc.snd.snd.prodMk ((h.depart q hqV).comp hxc)),
    u, hu, hur, fun θ _ => analyticAt_fst.comp (analyticAt_snd.comp (hga θ (mem_univ _))), ?_, ?_,
    fun θ => (hq θ).2.1, hx q, ?_, ?_⟩⟩
  · intro θ
    unfold d
    rw [show g (q,θ + 2 * π) = g (q,θ) from hg q θ]
  · intro θ
    rw [h.reeb q hqV]
    exact (hq θ).2.2
  · intro θ
    dsimp only
    rw [hx, h.per q hqV _, show g (q,θ + 2 * π) = g (q,θ) from hg q θ]
  · exact fun θ _ => analyticAt_id.add (analyticAt_fst.comp (hga θ (mem_univ _)))

end Sections
end Neck
