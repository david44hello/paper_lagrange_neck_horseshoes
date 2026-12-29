-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Stable
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Neck

/-! # Local circles in analytic flow boxes

The return to the saddle section sends `((q, θ), v)` to `(x, y)`. The finite
flow is included in this map. A single domain on the saddle section works
for all the annulus charts returning to it. On each transverse chart the
entire orbit test cuts out one analytic branch over `(q, θ)`.
-/

namespace Sheet

namespace Trace

variable {R : Box → Prop} {c : Box} {g : Param × ℝ → ℝ}

/-- On an open product of balls, each fiber contains exactly the indicated
point of the trace. The base ball is a product in parameter and angle. -/
theorem on_ball (h : Trace R c g) :
    ∃ ρ > 0, ∃ η > 0, AnalyticOnNhd ℝ g (ball c.1 ρ) ∧
      MapsTo g (ball c.1 ρ) (ball c.2 η) ∧
      ∀ b ∈ ball c.1 ρ, ∀ v ∈ ball c.2 η, R (b, v) ↔ g b = v := by
  obtain ⟨η, hη, he⟩ := Metric.mem_nhds_iff.mp h.test
  rw [← ball_prod_same] at he
  have ht : Tendsto g (𝓝 c.1) (𝓝 c.2) := h.value ▸ h.analyticAt.continuousAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds c.1 hη)
      (h.analyticAt.eventually_analyticAt.and (ht.eventually (ball_mem_nhds c.2 hη))))
  exact ⟨ρ, hρ, η, hη, fun _ hx => (hb hx).2.1, fun _ hx => (hb hx).2.2,
    fun b hx v hv => he (a := (b, v)) ⟨(hb hx).1, hv⟩⟩

theorem along (h : Trace R c g) : ∀ᶠ b in 𝓝 c.1, R (b, g b) := by
  have ht : Tendsto g (𝓝 c.1) (𝓝 c.2) := h.value ▸ h.analyticAt.continuousAt
  exact ((tendsto_id.prodMk_nhds ht).eventually h.test).mono fun _ he => he.mpr rfl

theorem unique (h : Trace R c g) :
    ∃ η > 0, ∀ᶠ b in 𝓝 c.1, ∃! v, v ∈ ball c.2 η ∧ R (b, v) := by
  obtain ⟨ρ, hρ, η, hη, _, hm, he⟩ := h.on_ball
  refine ⟨η, hη, ?_⟩
  filter_upwards [ball_mem_nhds c.1 hρ] with b hb
  exact ⟨g b, ⟨hm hb, (he b hb _ (hm hb)).mpr rfl⟩, fun v hv => ((he b hb v hv.1).mp hv.2).symm⟩

/-- Even a choice known only to approach the given point and to pass the
orbit test must agree locally with the analytic branch. -/
theorem eventuallyEq (h : Trace R c g) {u : Param × ℝ → ℝ}
    (hu : Tendsto u (𝓝 c.1) (𝓝 c.2)) (hr : ∀ᶠ b in 𝓝 c.1, R (b, u b)) :
    g =ᶠ[𝓝 c.1] u := by
  filter_upwards [hr, (tendsto_id.prodMk_nhds hu).eventually h.test] with b hb he
  exact he.mp hb

/-- Identify a previously selected local circle with the trace, without
supposing any differentiability of that selection. -/
theorem of_tendsto (h : Trace R c g) {u : Param × ℝ → ℝ}
    (hu : Tendsto u (𝓝 c.1) (𝓝 c.2)) (hr : ∀ᶠ b in 𝓝 c.1, R (b, u b)) :
    Trace R c u := by
  have he := h.eventuallyEq hu hr
  refine ⟨h.analyticAt.congr he, he.self_of_nhds.symm.trans h.value, ?_⟩
  filter_upwards [h.test, continuousAt_fst.tendsto.eventually he] with z hz hez
  exact hz.trans (iff_of_eq (congrArg (· = z.2) hez))

/-- Other analytic coordinates, including the phase point or a flight
time in the flow box, depend analytically on parameter and angle. -/
theorem coordinate (h : Trace R c g) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Box → E} (hF : AnalyticAt ℝ F c) :
    AnalyticAt ℝ (fun b => F (b, g b)) c.1 :=
  hF.comp_of_eq (analyticAt_id.prod h.analyticAt) (Prod.ext rfl h.value)

end Trace

/-- The signed vertical displacement of the return point from the graph. -/
def height (ψ : Param × ℝ → ℝ) (Q : Box → Param) (z : Box) : ℝ :=
  (Q z).2 - ψ (z.1.1, (Q z).1)

variable {R : Param → Param → Prop} {p : Param} {ψ : Param × ℝ → ℝ} {δ : ℝ}
  {Q : Box → Param} {c : Box}

/-- Pull the orbit test back along a finite return. Only the center has
to lie over the domain, since the base coordinates vary continuously. -/
theorem Domain.pullback (h : Domain R p ψ δ) (hq : c.1.1 ∈ ball p δ)
    (hQ : AnalyticAt ℝ Q c) (hx : |(Q c).1| < δ) :
    AnalyticAt ℝ (height ψ Q) c ∧
      ∀ᶠ z in 𝓝 c, R z.1.1 (Q z) ↔ height ψ Q z = 0 := by
  have hb : AnalyticAt ℝ (fun z : Box => (z.1.1, (Q z).1)) c :=
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp hQ)
  have hm : (c.1.1, (Q c).1) ∈ ball p δ ×ˢ ball (0 : ℝ) δ :=
    ⟨hq, by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hx⟩
  refine ⟨(analyticAt_snd.comp hQ).sub ((h.analytic _ hm).comp_of_eq hb rfl), ?_⟩
  filter_upwards [hb.continuousAt.eventually
    ((isOpen_ball.prod isOpen_ball).mem_nhds hm)] with z hz
  exact (h.test _ hz.1 _ hz.2 (Q z).2).trans sub_eq_zero.symm

/-- The intrinsic local sheet in an arbitrary transverse annulus chart.
No parametrization of its intersection with the annulus is assumed. -/
theorem Domain.trace (h : Domain R p ψ δ) (hq : c.1.1 ∈ ball p δ)
    (hQ : AnalyticAt ℝ Q c) (hx : |(Q c).1| < δ) (hc : R c.1.1 (Q c))
    (hv : deriv (fun v => height ψ Q (c.1, v)) c.2 ≠ 0) :
    ∃ g, Trace (fun z => R z.1.1 (Q z)) c g := by
  obtain ⟨ha, he⟩ := h.pullback hq hQ hx
  obtain ⟨g, hg, hg0, _, hiff⟩ :=
    ha.exists_analyticAt_eventually_eq_zero_iff (he.self_of_nhds.mp hc) hv
  exact ⟨g, hg, hg0, (he.and hiff).mono fun _ hz => hz.1.trans hz.2⟩

/-- At the reference parameter the strict bound on the first coordinate
already puts the chart center over the domain. -/
theorem Domain.trace_center (h : Domain R p ψ δ) {θ₀ v₀ : ℝ}
    (hQ : AnalyticAt ℝ Q ((p, θ₀), v₀)) (hx : |(Q ((p, θ₀), v₀)).1| < δ)
    (hc : R p (Q ((p, θ₀), v₀)))
    (hv : deriv (fun v => height ψ Q ((p, θ₀), v)) v₀ ≠ 0) :
    ∃ g, Trace (fun z => R z.1.1 (Q z)) ((p, θ₀), v₀) g :=
  h.trace (mem_ball_self ((abs_nonneg _).trans_lt hx)) hQ hx hc hv

/-- The normal component of the returned vertical tangent is its determinant
against the tangent `(1, ∂x ψ)` to the section graph. -/
theorem Domain.deriv_height (h : Domain R p ψ δ) (hq : c.1.1 ∈ ball p δ)
    (hQ : AnalyticAt ℝ Q c) (hx : |(Q c).1| < δ) :
    deriv (fun v => height ψ Q (c.1, v)) c.2 =
      deriv (fun v => (Q (c.1, v)).2) c.2 -
        deriv (fun t => ψ (c.1.1, t)) (Q c).1 * deriv (fun v => (Q (c.1, v)).1) c.2 := by
  have hψ := h.analytic (c.1.1, (Q c).1)
    ⟨hq, by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hx⟩
  have hX := (analyticAt_fst.comp hQ).curry_right.differentiableAt.hasDerivAt
  have hY := (analyticAt_snd.comp hQ).curry_right.differentiableAt.hasDerivAt
  exact (hY.sub (hψ.curry_right.differentiableAt.hasDerivAt.comp c.2 hX)).deriv

/-- A vertical tangent whose returned vertical component dominates its
horizontal component automatically meets the sheet transversely. -/
theorem Domain.transverse_of_cone (h : Domain R p ψ δ) (hq : c.1.1 ∈ ball p δ)
    (hQ : AnalyticAt ℝ Q c) (hx : |(Q c).1| < δ)
    (hv : |deriv (fun v => (Q (c.1, v)).1) c.2| < |deriv (fun v => (Q (c.1, v)).2) c.2|) :
    deriv (fun v => height ψ Q (c.1, v)) c.2 ≠ 0 := by
  rw [h.deriv_height hq hQ hx, sub_ne_zero]
  have hs := h.slope _ hq (Q c).1
    (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hx)
  intro he
  rw [he, abs_mul] at hv
  exact hv.not_ge (mul_le_of_le_one_left (abs_nonneg _) hs.le)

variable {T : Param → Param → Param} {a ν : ℝ}

private theorem slope_eq {b : Param × ℝ} (h : AnalyticAt ℝ ψ b) :
    deriv (fun t => ψ (b.1, t)) b.2 = fderiv ℝ ψ b (0, 1) := by
  rw [← fderiv_apply_one_eq_deriv, fderiv_vertical h.differentiableAt]
  rfl

private theorem small_slope (h : AnalyticAt ℝ ψ (p, 0))
    (ht : HasDerivAt (fun t => ψ (p, t)) 0 0) :
    ∃ d > 0, ∀ q ∈ ball p d, ∀ x ∈ ball (0 : ℝ) d, |deriv (fun t => ψ (q, t)) x| < 1 := by
  have hc : ContinuousAt (fun b => fderiv ℝ ψ b (0, 1)) (p, 0) :=
    h.fderiv.continuousAt.clm_apply continuousAt_const
  have h0 : |fderiv ℝ ψ (p, 0) (0, 1)| < 1 := by
    rw [← slope_eq h, ht.deriv, abs_zero]
    exact zero_lt_one
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_analyticAt.and (hc.abs.eventually (gt_mem_nhds h0)))
  rw [← ball_prod_same] at hb
  refine ⟨d, hd, fun q hq x hx => ?_⟩
  obtain ⟨ha, hs⟩ := hb (a := (q, x)) ⟨hq, hx⟩
  exact (congrArg abs (slope_eq ha)).trans_lt hs

/-- One graph and one upper orbit radius serve all charts. For each
allowed radius, call `Domain.trace_center` with the resulting domain to
solve the closed forward orbit test in any transverse analytic flow box. -/
theorem exists_stable (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ ψ, IsAnalyticStableGraph T p ψ ∧ ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ > 0,
      Domain (fun q z => ∀ n : ℕ, ‖(T q)^[n] z‖ ≤ ε) p ψ δ ∧
      ∀ q ∈ ball p δ, ∀ x ∈ ball (0 : ℝ) δ, ∀ n : ℕ,
        ‖(T q)^[n] (x, ψ (q, x))‖ < ε := by
  obtain ⟨ψ, hψ⟩ := exists_analytic_stableGraph ha hν hT h0 hd
  obtain ⟨d, hd', hs⟩ := small_slope hψ.analyticAt
    (hψ.tangent ha hν hT.curry_right.differentiableAt h0 hd)
  obtain ⟨r, hr, hu⟩ := hψ.on_ball
  refine ⟨ψ, hψ, r, hr, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, han, he⟩ := hu ε hε
  have hl := min_le_left d δ
  have hr' := min_le_right d δ
  refine ⟨min d δ, lt_min hd' hδ, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun b hb => han b ⟨ball_subset_ball hr' hb.1, ball_subset_ball hr' hb.2⟩
  · exact fun q hq x hx => hs q (ball_subset_ball hl hq) x (ball_subset_ball hl hx)
  · exact fun q hq x hx => (he q (ball_subset_ball hr' hq) x (ball_subset_ball hr' hx)).2
  · exact fun q hq x hx => (he q (ball_subset_ball hr' hq) x (ball_subset_ball hr' hx)).1

/-- A chart criterion independent of the unknown stable graph. It suffices
that the returned vertical tangent lie in the open vertical cone. -/
theorem exists_stable_trace_of_cone (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ > 0, ∀ ⦃Q : Box → Param⦄ ⦃θ₀ v₀ : ℝ⦄,
      AnalyticAt ℝ Q ((p, θ₀), v₀) → |(Q ((p, θ₀), v₀)).1| < δ →
      (∀ n : ℕ, ‖(T p)^[n] (Q ((p, θ₀), v₀))‖ ≤ ε) →
      |deriv (fun v => (Q ((p, θ₀), v)).1) v₀| < |deriv (fun v => (Q ((p, θ₀), v)).2) v₀| →
      ∃ g, Trace (fun z => ∀ n : ℕ, ‖(T z.1.1)^[n] (Q z)‖ ≤ ε) ((p, θ₀), v₀) g := by
  obtain ⟨_, _, r, hr, hu⟩ := exists_stable ha hν hT h0 hd
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h, _⟩ := hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro Q θ₀ v₀ hQ hx hc hv
  exact h.trace_center hQ hx hc (h.transverse_of_cone (mem_ball_self hδ) hQ hx hv)

/-! ## The inverse return

Interchange the two section axes so the same graph theorem applies. In
these coordinates the inverse solves `T q w.swap = z.swap` for `w`.
-/

/-- A jointly analytic inverse return in exchanged coordinates. The local
equivalence includes all nearby preimages of a nearby target. -/
theorem exists_inverse (ha : a ≠ 0) (hν : ν ≠ 0)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ S : Param → Param → Param, AnalyticAt ℝ (Function.uncurry S) (p, 0) ∧ S p 0 = 0 ∧
      (∀ z, fderiv ℝ (S p) 0 z = (ν⁻¹ * z.1, a⁻¹ * z.2)) ∧
      ∀ᶠ w : (Param × Param) × Param in 𝓝 ((p, 0), 0),
        T w.1.1 w.2.swap = w.1.2.swap ↔ S w.1.1 w.1.2 = w.2 := by
  let J := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  let F (w : (Param × Param) × Param) := T w.1.1 (J w.2) - J w.1.2
  have hF : AnalyticAt ℝ F ((p, 0), 0) :=
    (hT.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      ((J.analyticAt _).comp analyticAt_snd)) rfl).sub
        ((J.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst))
  have hF0 : F ((p, 0), 0) = 0 := by simp [F, h0]
  let L := fderiv ℝ (T p) 0 ∘L J
  let K := (ν⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL (z : Param) : L z = (a * z.2, ν * z.1) := hd z.swap
  have hK (z : Param) : K z = (ν⁻¹ * z.2, a⁻¹ * z.1) := rfl
  have hkl (z : Param) : K (L z) = z := by rw [hK, hL]; simp [ha, hν]
  have hlk (z : Param) : L (K z) = z := by rw [hL, hK]; simp [ha, hν]
  have hD : HasFDerivAt (fun z => T p (J z)) L 0 := by
    have h : HasFDerivAt (T p) (fderiv ℝ (T p) 0) (J 0) := by
      rw [map_zero]
      exact hT.curry_right.differentiableAt.hasFDerivAt
    exact h.comp _ J.hasFDerivAt
  have hi : (fderiv ℝ F ((p, 0), 0) ∘L .inr ℝ (Param × Param) Param).IsInvertible := by
    rw [← fderiv_vertical hF.differentiableAt]
    change (fderiv ℝ (fun z => T p (J z) - J 0) 0).IsInvertible
    simp only [map_zero, sub_zero, hD.fderiv]
    exact .of_inverse (g := K) (ContinuousLinearMap.ext hlk) (ContinuousLinearMap.ext hkl)
  obtain ⟨g, hg, hg0, hsol, he⟩ := exists_analyticAt_implicit hF hi
  let S (q z : Param) := g (q, z)
  have hS : AnalyticAt ℝ (Function.uncurry S) (p, 0) := hg
  have hS0 : S p 0 = 0 := hg0
  refine ⟨S, hS, hS0, ?_, ?_⟩
  · have hinv : (fun z => T p (J (S p z))) =ᶠ[𝓝 0] J := by
      have ht : Tendsto (fun z : Param => (p, z)) (𝓝 0) (𝓝 (p, 0)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [ht.eventually hsol] with z hz
      exact sub_eq_zero.mp (hz.trans hF0)
    have hD' : HasFDerivAt (fun z => T p (J z)) L (S p 0) := by rwa [hS0]
    have hcomp := hD'.comp 0 hS.curry_right.differentiableAt.hasFDerivAt
    have e := hcomp.unique (J.hasFDerivAt.congr_of_eventuallyEq hinv)
    intro z
    have ez : L (fderiv ℝ (S p) 0 z) = J z := DFunLike.congr_fun e z
    rw [← hkl (fderiv ℝ (S p) 0 z), ez, hK]
    rfl
  · filter_upwards [he] with w hw
    rw [hF0] at hw
    exact sub_eq_zero.symm.trans hw

private theorem norm_swap (z : Param) : ‖z.swap‖ = ‖z‖ :=
  max_comm ‖z.2‖ ‖z.1‖

/-- Local inversion is enough to test all backward orbits, since both
ends of every step must be inside the same closed ball. -/
theorem backward_iff {S : Param → Param → Param} {q : Param} {ε : ℝ}
    (hi : ∀ z w : Param, ‖z‖ ≤ ε → ‖w‖ ≤ ε → (T q w.swap = z.swap ↔ S q z = w))
    (z : Param) :
    Backward T ε q z.swap ↔ ∀ n : ℕ, ‖(S q)^[n] z‖ ≤ ε := by
  constructor
  · rintro ⟨u, hu, hs, hb⟩
    have hbu (n : ℕ) : ‖(u n).swap‖ ≤ ε := (norm_swap _).trans_le (hb n)
    have he (n : ℕ) : (S q)^[n] z = (u n).swap := by
      induction n with
      | zero => rw [hu]; rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        exact (hi _ _ (hbu n) (hbu (n + 1))).mp (hs n)
    intro n
    rw [he]
    exact hbu n
  · intro hb
    refine ⟨fun n => ((S q)^[n] z).swap, rfl, fun n => ?_,
      fun n => (norm_swap _).trans_le (hb n)⟩
    exact (hi _ _ (hb n) (hb (n + 1))).mpr (Function.iterate_succ_apply' _ n _).symm

/-- The second application of the stable theorem, now to the inverse
return. The unstable section graph in the original axes is `x = ψ (q, y)`.
No inverse outside the local section is required. -/
theorem exists_unstable (ha₀ : a ≠ 0) (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ ψ : Param × ℝ → ℝ, AnalyticAt ℝ ψ (p, 0) ∧ ψ (p, 0) = 0 ∧
      HasDerivAt (fun t => ψ (p, t)) 0 0 ∧
      ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ > 0, Domain (fun q z => Backward T ε q z.swap) p ψ δ := by
  obtain ⟨S, hS, hS0, hdS, hi⟩ := exists_inverse ha₀ (abs_pos.mp (zero_lt_one.trans hν)) hT h0 hd
  have hν' : |ν⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hν
  have ha' : 1 < |a⁻¹| := by rw [abs_inv]; exact one_lt_inv_iff₀.mpr ⟨abs_pos.mpr ha₀, ha⟩
  obtain ⟨ψ, hψ, r, hr, hu⟩ := exists_stable hν' ha' hS hS0 hdS
  obtain ⟨d, hd', hb⟩ := nhds_basis_closedBall.mem_iff.mp hi
  rw [← closedBall_prod_same, ← closedBall_prod_same] at hb
  refine ⟨ψ, hψ.analyticAt, hψ.zero, hψ.tangent hν' ha' hS.curry_right.differentiableAt hS0 hdS,
    min r d, lt_min hr hd', fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h, _⟩ := hu ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hle := min_le_left δ d
  have hmem (z : Param) (hz : ‖z‖ ≤ ε) : z ∈ closedBall (0 : Param) d := by
    rw [mem_closedBall, dist_zero_right]
    exact hz.trans (hε.2.trans (min_le_right _ _))
  refine ⟨min δ d, lt_min hδ hd', ?_, ?_, ?_⟩
  · exact fun b hx => h.analytic b ⟨ball_subset_ball hle hx.1, ball_subset_ball hle hx.2⟩
  · exact fun q hq x hx => h.slope q (ball_subset_ball hle hq) x (ball_subset_ball hle hx)
  · intro q hq x hx y
    have hqd : q ∈ closedBall p d := ball_subset_closedBall (ball_subset_ball (min_le_right δ d) hq)
    refine (backward_iff (S := S) ?_ (x, y)).trans
      (h.test q (ball_subset_ball hle hq) x (ball_subset_ball hle hx) y)
    exact fun z w hz hw => hb (a := ((q, z), w)) ⟨⟨hqd, hmem z hz⟩, hmem w hw⟩

/-- The unstable trace in the given annulus, keeping the original order of
the coordinates of `Q`. Here the simple scalar equation is `x - ψ (q, y) = 0`. -/
theorem Domain.trace_backward {ε θ₀ v₀ : ℝ}
    (h : Domain (fun q z => Backward T ε q z.swap) p ψ δ)
    (hQ : AnalyticAt ℝ Q ((p, θ₀), v₀)) (hy : |(Q ((p, θ₀), v₀)).2| < δ)
    (hc : Backward T ε p (Q ((p, θ₀), v₀)))
    (hv : deriv (fun v => (Q ((p, θ₀), v)).1 - ψ (p, (Q ((p, θ₀), v)).2)) v₀ ≠ 0) :
    ∃ g, Trace (fun z => Backward T ε z.1.1 (Q z)) ((p, θ₀), v₀) g :=
  h.trace_center (Q := fun z => (Q z).swap)
    ((analyticAt_snd.comp hQ).prod (analyticAt_fst.comp hQ)) hy hc hv

end Sheet
end Neck
