-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Graph
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

/-! # Analytic dependence for an autonomous ODE in a Banach space

Rescale a short solution arc to the unit interval. At duration zero the
integral equation has identity vertical derivative on the space of paths.
Its analytic implicit function describes all nearby solution arcs. We use
the same construction in both directions of time to continue analyticity
along the given trajectory. The finite-time conclusions are
`analyticAt_flow`, `analyticAt_flow_param` and `exists_analyticAt_flowPath`.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Superposition

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def pointwiseCoeff {n : ℕ} (A : E [×n]→L[ℝ] F) :
    C(K, E) [×n]→L[ℝ] C(K, F) where
  toFun v := ⟨fun k => A (fun i => v i k),
    A.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' := by
    intro _ v i x y
    exact ContinuousMap.ext fun k =>
      (A.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ k)).map_update_add v i x y
  map_update_smul' := by
    intro _ v i c x
    exact ContinuousMap.ext fun k =>
      (A.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ k)).map_update_smul v i c x
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact A.cont.comp (continuous_pi fun i =>
      ((continuous_apply i).comp continuous_fst).eval continuous_snd)

private theorem norm_pointwiseCoeff_le {n : ℕ} (A : E [×n]→L[ℝ] F) :
    ‖pointwiseCoeff (K := K) A‖ ≤ ‖A‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  refine (A.le_opNorm (fun i => v i k)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm k)

/-- An analytic germ acts analytically on continuous maps close to a constant
in the uniform norm. This only uses the germ at the constant value. -/
theorem exists_analyticAt_continuousMap (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ D : C(K, E) → C(K, F), AnalyticAt ℝ D (ContinuousMap.const K x) ∧
      ∀ᶠ w in 𝓝 (ContinuousMap.const K x), ∀ k, D w k = f (w k) := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun n => pointwiseCoeff (p n)
  have hr : r ≤ q.radius := hp.r_le.trans
    (FormalMultilinearSeries.radius_le_of_le fun n => norm_pointwiseCoeff_le (p n))
  let c := ContinuousMap.const K x
  have hq := (q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)).analyticAt
  have hs : AnalyticAt ℝ (fun w => w - c) c := analyticAt_id.sub analyticAt_const
  refine ⟨fun w => q.sum (w - c), hq.comp_of_eq hs (sub_self c), ?_⟩
  filter_upwards [Metric.eball_mem_nhds c hp.r_pos] with w hw k
  have h : w - c ∈ Metric.eball 0 r := by
    simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hw
  have hk : (w - c) k ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] at h ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr
      (show ‖(w - c) k‖₊ ≤ ‖w - c‖₊ from (w - c).norm_coe_le_norm k)) h
  have he := (hasSum_apply (q.hasSum (Metric.eball_subset_eball hr h)) k).unique (hp.hasSum hk)
  change q.sum (w - c) k = f (x + (w k - x)) at he
  rwa [add_sub_cancel] at he

end Superposition

open scoped unitInterval

private def extendPath (w : C(I, E)) : ℝ → E := IccExtend zero_le_one w

omit [NormedSpace ℝ E] in
private theorem continuous_extendPath (w : C(I, E)) : Continuous (extendPath w) :=
  w.continuous.Icc_extend'

private def primitivePath (w : C(I, E)) : C(I, E) :=
  ⟨fun r => ∫ u in (0 : ℝ)..r, extendPath w u,
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_extendPath w).intervalIntegrable a b) 0).comp continuous_subtypeVal⟩

/-- The primitive vanishing at zero as a bounded operator on unit paths. -/
private def primitiveL : C(I, E) →L[ℝ] C(I, E) :=
  let L : C(I, E) →ₗ[ℝ] C(I, E) :=
    { toFun := primitivePath
      map_add' := by
        intro v w
        exact ContinuousMap.ext fun r => intervalIntegral.integral_add
          ((continuous_extendPath v).intervalIntegrable 0 r)
          ((continuous_extendPath w).intervalIntegrable 0 r)
      map_smul' := by
        intro a w
        exact ContinuousMap.ext fun _ => intervalIntegral.integral_smul a (extendPath w) }
  L.mkContinuous 1 fun w => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun r => ?_
    change ‖∫ u in (0 : ℝ)..r, extendPath w u‖ ≤ ‖w‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖w‖) (fun _ _ => w.norm_coe_le_norm _)).trans ?_
    rw [sub_zero, abs_of_nonneg r.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) r.property.2

variable [CompleteSpace E] {f : E → E} {x : E}

private theorem analyticPathEquation {D : C(I, E) → C(I, E)}
    (hD : AnalyticAt ℝ D (ContinuousMap.const I x)) :
    ∃ W : ℝ × E → C(I, E), AnalyticAt ℝ W (0, x) ∧ W (0, x) = ContinuousMap.const I x ∧
      ∀ᶠ q : (ℝ × E) × C(I, E) in 𝓝 ((0, x), ContinuousMap.const I x),
        W q.1 = q.2 ↔ q.2 - ContinuousMap.const I q.1.2 = q.1.1 • primitiveL (D q.2) := by
  let c : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ I
  let z : (ℝ × E) × C(I, E) := ((0, x), c x)
  let H (q : (ℝ × E) × C(I, E)) := q.2 - c q.1.2 - q.1.1 • primitiveL (D q.2)
  have ha : AnalyticAt ℝ H z :=
    (analyticAt_snd.sub ((c.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst))).sub
      ((analyticAt_fst.comp analyticAt_fst).smul
        ((primitiveL.analyticAt _).comp (hD.comp_of_eq analyticAt_snd rfl)))
  have hi : (fderiv ℝ H z ∘L .inr ℝ (ℝ × E) C(I, E)).IsInvertible := by
    rw [← fderiv_vertical ha.differentiableAt]
    simp only [H, z, zero_smul, sub_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, ((hasFDerivAt_id _).sub_const (c x)).fderiv.symm⟩
  obtain ⟨W, hW, h0, _, he⟩ := exists_analyticAt_implicit ha hi
  refine ⟨W, hW, h0, ?_⟩
  filter_upwards [he] with q hq
  have hz : H z = 0 := by simp [H, z]
  rw [← hq, hz]
  exact sub_eq_zero

private theorem pathEquation_of_hasDerivAt {t : ℝ} {γ : ℝ → E} {w v : C(I, E)}
    (hw : ∀ u : I, w u = γ u) (hv : ∀ u : I, v u = f (w u))
    (hd : ∀ u ∈ I, HasDerivAt γ (t • f (γ u)) u) :
    w - ContinuousMap.const I (γ 0) = t • primitiveL v := by
  apply ContinuousMap.ext
  intro r
  change w r - γ 0 = t • ∫ u in (0 : ℝ)..r, extendPath v u
  rw [hw, ← intervalIntegral.integral_smul]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := γ) ?_
    (((continuous_extendPath v).const_smul t).intervalIntegrable _ _)
  intro u hu
  rw [uIcc_of_le r.property.1] at hu
  have hu' : u ∈ I := ⟨hu.1, hu.2.trans r.property.2⟩
  rw [extendPath, IccExtend_of_mem _ _ hu', hv, hw]
  exact hd u hu'

/-- One analytic path-valued map captures every sufficiently short solution
near `x`. The duration `t` can have either sign. The bound on the curve
is in the state space, independently of its derivatives. -/
theorem exists_analyticAt_solutionPath (hf : AnalyticAt ℝ f x) :
    ∃ W : ℝ × E → C(I, E), AnalyticAt ℝ W (0, x) ∧ W (0, x) = ContinuousMap.const I x ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (γ : ℝ → E), |t| < ε →
        (∀ u ∈ I, dist (γ u) x < ε) →
        (∀ u ∈ I, HasDerivAt γ (t • f (γ u)) u) →
        ∀ r : I, W (t, γ 0) r = γ r := by
  obtain ⟨D, hD, he⟩ := exists_analyticAt_continuousMap I hf
  obtain ⟨W, hW, h0, hgraph⟩ := analyticPathEquation hD
  have hs := continuous_snd.continuousAt (x := (((0 : ℝ), x), ContinuousMap.const I x))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hgraph.and (hs.tendsto.eventually he))
  refine ⟨W, hW, h0, ε, hε, ?_⟩
  intro t γ ht hγ hd r
  let w : C(I, E) := ⟨fun u => γ u, continuous_iff_continuousAt.mpr fun u =>
    (hd u u.property).continuousAt.comp continuous_subtypeVal.continuousAt⟩
  have hw : dist w (ContinuousMap.const I x) < ε :=
    (ContinuousMap.dist_lt_iff hε).mpr fun u => hγ u u.property
  have hmem : ((t, γ 0), w) ∈ Metric.ball ((0, x), ContinuousMap.const I x) ε :=
    max_lt (max_lt (by simpa only [Real.dist_eq, sub_zero] using ht : dist t 0 < ε)
      (hγ 0 unitInterval.zero_mem)) hw
  obtain ⟨hiff, hv⟩ := hball hmem
  have h : W (t, γ 0) = w :=
    hiff.mpr (pathEquation_of_hasDerivAt (w := w) (fun _ => rfl) hv hd)
  rw [h]
  rfl

/-- A chart for short arcs through one point of a continuous family of
solutions. Start and end times can vary independently in the same open
interval. The chart is analytic in the signed duration and starting state,
even when the family is only known to be continuous at the base point. -/
theorem exists_analyticAt_flowChart {P : Type*} [TopologicalSpace P]
    {φ : ℝ × P → E} {s : ℝ} {p : P}
    (hf : AnalyticAt ℝ f (φ (s, p))) (hc : ContinuousAt φ (s, p))
    (hd : ∀ᶠ z in 𝓝 (s, p), HasDerivAt (fun t => φ (t, z.2)) (f (φ z)) z.1) :
    ∃ (W : ℝ × E → C(I, E)) (U : Set ℝ), IsOpen U ∧ s ∈ U ∧
      ∃ V ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ q ∈ V,
        AnalyticAt ℝ W (b - a, φ (a, q)) ∧
        ∀ r : I, W (b - a, φ (a, q)) r = φ (AffineMap.lineMap a b (r : ℝ), q) := by
  obtain ⟨W, hW, _, ε, hε, hsol⟩ := exists_analyticAt_solutionPath hf
  obtain ⟨η, hη, han⟩ := Metric.mem_nhds_iff.mp hW.eventually_analyticAt
  let ρ := min ε η
  have hρ : 0 < ρ := lt_min hε hη
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp
    (hd.and (hc.tendsto.eventually (Metric.ball_mem_nhds _ hρ)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hT (Metric.ball_mem_nhds s (half_pos hρ)))
  refine ⟨W, Metric.ball s δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, V, hV, ?_⟩
  intro a ha b hb q hq
  have hab : |b - a| < ρ := by
    rw [← Real.dist_eq]
    exact (dist_triangle b s a).trans_lt
      ((add_lt_add (Metric.mem_ball.mp (hsub hb).2)
        (Metric.mem_ball'.mp (hsub ha).2)).trans_eq (add_halves ρ))
  have hφ (t : ℝ) (ht : t ∈ Metric.ball s δ) :
      HasDerivAt (fun u => φ (u, q)) (f (φ (t, q))) t ∧ dist (φ (t, q)) (φ (s, p)) < ρ :=
    hTV (a := (t, q)) ⟨(hsub ht).1, hq⟩
  constructor
  · apply han
    have ht : dist (b - a) 0 < η := by
      rw [Real.dist_eq, sub_zero]
      exact (lt_min_iff.mp hab).2
    exact max_lt ht (lt_min_iff.mp (hφ _ ha).2).2
  · let l : ℝ → ℝ := fun u => AffineMap.lineMap a b u
    have hl (u : ℝ) (hu : u ∈ I) : l u ∈ Metric.ball s δ :=
      (convex_ball s δ).lineMap_mem ha hb hu
    have hdl (u : ℝ) : HasDerivAt (fun v : ℝ => l v) (b - a) u := by
      simpa only [l, AffineMap.lineMap_apply_ring', one_mul] using!
        ((hasDerivAt_id' u).mul_const (b - a)).add_const a
    have he := hsol (b - a) (fun u => φ (l u, q)) (lt_min_iff.mp hab).1
      (fun u hu => (lt_min_iff.mp (hφ _ (hl u hu)).2).1)
      (fun u hu => (hφ _ (hl u hu)).1.scomp u (hdl u))
    simpa only [l, AffineMap.lineMap_apply_zero] using he

section Continuation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {φ : ℝ × P → E} {s t : ℝ} {p : P}

/-- Analyticity in the data at any one time in a small interval yields
joint analyticity at every time in that interval. -/
theorem analyticAt_solution_local (hf : AnalyticAt ℝ f (φ (s, p)))
    (hc : ContinuousAt φ (s, p))
    (hd : ∀ᶠ z in 𝓝 (s, p), HasDerivAt (fun u => φ (u, z.2)) (f (φ z)) z.1) :
    ∃ U ∈ 𝓝 s, ∀ a ∈ U, ∀ b ∈ U,
      AnalyticAt ℝ (fun q => φ (a, q)) p → AnalyticAt ℝ φ (b, p) := by
  obtain ⟨W, U, ho, hs, V, hV, he⟩ := exists_analyticAt_flowChart hf hc hd
  refine ⟨U, ho.mem_nhds hs, ?_⟩
  intro a ha b hb h
  let ev : C(I, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ 1
  have hg : AnalyticAt ℝ (fun z : ℝ × P => (z.1 - a, φ (a, z.2))) (b, p) :=
    (analyticAt_fst.sub analyticAt_const).prod (h.comp_of_eq analyticAt_snd rfl)
  have hW := (he a ha b hb p (mem_of_mem_nhds hV)).1
  refine ((ev.analyticAt _).comp (hW.comp_of_eq hg rfl)).congr ?_
  filter_upwards [prod_mem_nhds (ho.mem_nhds hb) hV] with z hz
  change W (z.1 - a, φ (a, z.2)) 1 = φ z
  simpa using (he a ha z.1 hz.1 z.2 hz.2).2 1

/-- Continue analytic dependence along a preconnected set of times.
Only the values of the field on the central orbit need analytic germs.
No flow law or uniform lifespan is assumed. -/
theorem analyticAt_solution_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S)
    (hs : s ∈ S) (ht : t ∈ S) (hinit : AnalyticAt ℝ (fun q => φ (s, q)) p)
    (hf : ∀ u ∈ S, AnalyticAt ℝ f (φ (u, p)))
    (hc : ∀ u ∈ S, ContinuousAt φ (u, p))
    (hd : ∀ u ∈ S, ∀ᶠ z in 𝓝 (u, p),
      HasDerivAt (fun v => φ (v, z.2)) (f (φ z)) z.1) :
    AnalyticAt ℝ φ (t, p) := by
  let A (a : ℝ) := AnalyticAt ℝ (fun q => φ (a, q)) p
  have slice (a : ℝ) (h : AnalyticAt ℝ φ (a, p)) : A a :=
    h.comp_of_eq (show AnalyticAt ℝ (fun q => (a, q)) p from
      analyticAt_const.prod analyticAt_id) rfl
  have hprop : A s → A t := by
    refine hS.induction₂' (fun a b => A a → A b) ?_
      (fun _ _ _ _ _ _ hab hbc => hbc ∘ hab) hs ht
    intro a ha
    obtain ⟨U, hU, h⟩ := analyticAt_solution_local (hf a ha) (hc a ha) (hd a ha)
    have haU := mem_of_mem_nhds hU
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with b hb
    exact ⟨fun h₁ => slice b (h a haU b hb h₁), fun h₂ => slice a (h b hb a haU h₂)⟩
  obtain ⟨V, hV, h⟩ := analyticAt_solution_local (hf t ht) (hc t ht) (hd t ht)
  exact h t (mem_of_mem_nhds hV) t (mem_of_mem_nhds hV) (hprop hinit)

end Continuation

section Flow

variable {Φ : ℝ → E → E} {t : ℝ} {U : Set E} {D : Set (ℝ × E)}

/-- Joint analyticity at time zero from local solution germs. -/
theorem analyticAt_flow_zero (hf : AnalyticAt ℝ f x)
    (hc : ContinuousAt (Function.uncurry Φ) (0, x))
    (h0 : ∀ᶠ y in 𝓝 x, Φ 0 y = y)
    (hd : ∀ᶠ z in 𝓝 ((0 : ℝ), x),
      HasDerivAt (fun u => Φ u z.2) (f (Φ z.1 z.2)) z.1) :
    AnalyticAt ℝ (Function.uncurry Φ) (0, x) := by
  have ha : AnalyticAt ℝ f (Φ 0 x) := by rwa [h0.self_of_nhds]
  obtain ⟨V, hV, h⟩ := analyticAt_solution_local (φ := Function.uncurry Φ) ha hc hd
  exact h 0 (mem_of_mem_nhds hV) 0 (mem_of_mem_nhds hV)
    (analyticAt_id.congr (EventuallyEq.symm h0))

/-- Joint real analyticity at a finite time of either sign. The solution
only has to be given on an open neighborhood `D` of the time segment at
`x`. The field only needs to be analytic near the image of that segment.
In particular `U` may be an open chart in the state space. -/
theorem analyticAt_flow (hf : AnalyticOnNhd ℝ f U) (hD : IsOpen D)
    (hc : ContinuousOn (Function.uncurry Φ) D)
    (h0 : ∀ y, (0, y) ∈ D → Φ 0 y = y)
    (hd : ∀ z ∈ D, HasDerivAt (fun u => Φ u z.2) (f (Φ z.1 z.2)) z.1)
    (hseg : ∀ s ∈ uIcc 0 t, (s, x) ∈ D)
    (hU : ∀ s ∈ uIcc 0 t, Φ s x ∈ U) :
    AnalyticAt ℝ (Function.uncurry Φ) (t, x) := by
  have hinit : AnalyticAt ℝ (Φ 0) x := by
    apply analyticAt_id.congr
    have hi : ContinuousAt (fun y : E => ((0 : ℝ), y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hi.preimage_mem_nhds (hD.mem_nhds (hseg 0 left_mem_uIcc))] with y hy
    exact (h0 y hy).symm
  refine analyticAt_solution_of_isPreconnected (φ := Function.uncurry Φ)
    isPreconnected_uIcc left_mem_uIcc right_mem_uIcc hinit
    (fun s hs => hf _ (hU s hs))
    (fun s hs => hc.continuousAt (hD.mem_nhds (hseg s hs))) ?_
  intro s hs
  filter_upwards [hD.mem_nhds (hseg s hs)] with z hz
  exact hd z hz

/-- Joint analyticity on an open flow domain containing the intervening
times from zero to each of its points. -/
theorem analyticOnNhd_flow (hf : AnalyticOnNhd ℝ f U) (hD : IsOpen D)
    (hc : ContinuousOn (Function.uncurry Φ) D)
    (h0 : ∀ y, (0, y) ∈ D → Φ 0 y = y)
    (hd : ∀ z ∈ D, HasDerivAt (fun u => Φ u z.2) (f (Φ z.1 z.2)) z.1)
    (hseg : ∀ z ∈ D, ∀ s ∈ uIcc 0 z.1, (s, z.2) ∈ D)
    (hU : MapsTo (Function.uncurry Φ) D U) :
    AnalyticOnNhd ℝ (Function.uncurry Φ) D := by
  intro z hz
  exact analyticAt_flow hf hD hc h0 hd (hseg z hz) (fun s hs => hU (hseg z hz s hs))

/-- The whole finite arc, parametrized on the unit interval, varies
analytically in the final time and initial state for the supremum norm. -/
theorem exists_analyticAt_flowPath (hf : AnalyticOnNhd ℝ f U) (hD : IsOpen D)
    (hc : ContinuousOn (Function.uncurry Φ) D)
    (h0 : ∀ y, (0, y) ∈ D → Φ 0 y = y)
    (hd : ∀ z ∈ D, HasDerivAt (fun u => Φ u z.2) (f (Φ z.1 z.2)) z.1)
    (hseg : ∀ s ∈ uIcc 0 t, (s, x) ∈ D)
    (hU : ∀ s ∈ uIcc 0 t, Φ s x ∈ U) :
    ∃ W : ℝ × E → C(I, E), AnalyticAt ℝ W (t, x) ∧
      ∀ᶠ z in 𝓝 (t, x), ∀ r : I, W z r = Φ (r * z.1) z.2 := by
  refine exists_analyticAt_graph_of_compact
    (d := fun (z : ℝ × E) (r : ℝ) => Φ (r * z.1) z.2) ?_
  intro r hr
  have hrt : r * t ∈ uIcc 0 t := by
    simpa only [AffineMap.lineMap_apply_ring', sub_zero, add_zero] using
      (convex_uIcc (𝕜 := ℝ) 0 t).lineMap_mem left_mem_uIcc right_mem_uIcc hr
  have ha : AnalyticAt ℝ (Function.uncurry Φ) (r * t, x) :=
    analyticAt_flow hf hD hc h0 hd
      (fun s hs => hseg s (uIcc_subset_uIcc_left hrt hs))
      (fun s hs => hU s (uIcc_subset_uIcc_left hrt hs))
  have hg : AnalyticAt ℝ (fun w : (ℝ × E) × ℝ => (w.2 * w.1.1, w.1.2)) ((t, x), r) :=
    (analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)).prod
      (analyticAt_snd.comp analyticAt_fst)
  exact ha.comp_of_eq hg rfl

/-- Joint dependence on time, a frozen Banach space parameter, and the
initial state. The parameter is carried by an extra coordinate with zero
velocity. The field is evaluated at the parameter and current state. -/
theorem analyticAt_flow_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {F : P × E → E} {Ψ : ℝ → P × E → E}
    {V : Set (P × E)} {Ω : Set (ℝ × P × E)} {p : P}
    (hF : AnalyticOnNhd ℝ F V) (hΩ : IsOpen Ω)
    (hc : ContinuousOn (Function.uncurry Ψ) Ω)
    (h0 : ∀ y, (0, y) ∈ Ω → Ψ 0 y = y.2)
    (hd : ∀ z ∈ Ω, HasDerivAt (fun u => Ψ u z.2) (F (z.2.1, Ψ z.1 z.2)) z.1)
    (hseg : ∀ s ∈ uIcc 0 t, (s, p, x) ∈ Ω)
    (hV : ∀ s ∈ uIcc 0 t, (p, Ψ s (p, x)) ∈ V) :
    AnalyticAt ℝ (Function.uncurry Ψ) (t, p, x) := by
  let g : P × E → P × E := fun y => (0, F y)
  let ψ (s : ℝ) (y : P × E) := (y.1, Ψ s y)
  have hg : AnalyticOnNhd ℝ g V := fun y hy => analyticAt_const.prod (hF y hy)
  have hψ : ContinuousOn (Function.uncurry ψ) Ω :=
    (continuous_fst.comp continuous_snd).continuousOn.prodMk hc
  have hψ0 (y : P × E) (hy : (0, y) ∈ Ω) : ψ 0 y = y := Prod.ext rfl (h0 y hy)
  have hψd (z : ℝ × P × E) (hz : z ∈ Ω) :
      HasDerivAt (fun u => ψ u z.2) (g (ψ z.1 z.2)) z.1 :=
    (hasDerivAt_const z.1 z.2.1).prodMk (hd z hz)
  exact analyticAt_snd.comp (analyticAt_flow hg hΩ hψ hψ0 hψd hseg hV)

end Flow

end Neck
