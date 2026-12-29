-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Travel
public import Neck.Contact
public import Neck.Implicit

@[expose] public section
noncomputable section
open Filter Topology
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- After solving the height equation, the projection to the transverse
section is an immersed analytic curve `(U,V)`. The clock `T` is in Reeb time.
Only points where `V` vanishes give arrivals. -/
structure IsHitProjection (s : Sections X) (x t y : ℝ) (T U V : ℝ → ℝ) : Prop where
  time : ContDiffAt ℝ 1 T x
  angle : AnalyticAt ℝ U x
  radial : AnalyticAt ℝ V x
  regular : deriv U x ≠ 0 ∨ deriv V x ≠ 0
  hit_iff : ∀ᶠ p : Param in 𝓝 (x, t), s.Hit p.1 p.2 ↔ p.2 = T p.1 ∧ V p.1 = 0
  lift : ∀ᶠ p : ℝ × Param in 𝓝 (x, t, y),
    s.flow p.2.1 (s.depart p.1) = s.arrive p.2.2 →
      p.2 = (T p.1, U p.1) ∧ V p.1 = 0

variable {s : Sections X} {x t y : ℝ}

/-- The time change carries the full neighborhood filter to the Reeb
neighborhood. In particular the Hamiltonian chart sees every nearby hit. -/
theorem HitChart.map_nhds (c : s.HitChart x t y) :
    map (fun p : Param => (p.1, c.reeb p)) (𝓝 (x, c.τ)) = 𝓝 (x, t) := by
  have hd := c.time_smooth.hasStrictFDerivAt_fderiv (by simp)
  have hi : (fderiv ℝ c.reeb (x, c.τ) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    rw [← fderiv_vertical hd.hasFDerivAt.differentiableAt]
    have hn := c.time_deriv
    exact ⟨_, ((differentiableAt_of_deriv_ne_zero hn).hasDerivAt.hasFDerivAt_equiv hn).fderiv.symm⟩
  let D := hd.implicitFunctionDataOfProdDomain hi
  have hfun : D.prodFun = fun p => (c.reeb p, p.1) := by
    funext p
    simp [D, ImplicitFunctionData.prodFun_apply]
  have he : map (fun p : Param => (c.reeb p, p.1)) (𝓝 (x, c.τ)) = 𝓝 (c.reeb (x, c.τ), x) := by
    have h := D.hasStrictFDerivAt.map_nhds_eq_of_equiv
    rw [hfun, show D.pt = (x, c.τ) by simp [D]] at h
    exact h
  rw [c.time_eq] at he
  have h := (Homeomorph.prodComm ℝ ℝ).map_nhds_eq (t, x)
  rw [← he, map_map] at h
  exact h

/-- The tangent `(1,g')` to a graph of zero height is nonzero. Its image
under the rank-two differential has zero height component, so the angle
and radial derivatives cannot both vanish. -/
theorem HitChart.regular (c : s.HitChart x t y) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g x) (he : g x = c.τ)
    (hw : ∀ᶠ z in 𝓝 x, c.w (z, g z) = 0) :
    deriv (fun z => c.u (z, g z)) x ≠ 0 ∨ deriv (fun z => c.v (z, g z)) x ≠ 0 := by
  let φ := fun p : Param => (c.u p, c.v p, c.w p)
  have hd : DifferentiableAt ℝ φ (x, g x) := by
    rw [he]
    exact (c.angle.prod (c.radial.prod c.height)).differentiableAt
  have h := hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hg.hasDerivAt)
  have hz : HasDerivAt (fun z => c.w (z, g z)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hw
  have hder : fderiv ℝ φ (x, g x) (1, deriv g x) =
      (deriv (fun z => c.u (z, g z)) x, deriv (fun z => c.v (z, g z)) x, 0) :=
    h.unique (h.differentiableAt.fst.hasDerivAt.prodMk
      (h.differentiableAt.snd.fst.hasDerivAt.prodMk hz))
  by_contra! hzero
  rw [he, hzero.1, hzero.2] at hder
  have hne : ((1, deriv g x) : Param) ≠ 0 := by simp
  exact hne (c.rank (hder.trans (map_zero (fderiv ℝ φ (x, c.τ))).symm))

/-- Solve the height equation in Hamiltonian time and transport the hit
description to Reeb time. This constructs all three projected functions
without requiring a flight on any interval. -/
theorem HitChart.project (c : s.HitChart x t y) (hit : s.flow t (s.depart x) = s.arrive y) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x = c.τ ∧
      (∀ᶠ z in 𝓝 x, c.w (z, g z) = 0) ∧
      s.IsHitProjection x t y (fun z => c.reeb (z, g z))
        (fun z => c.u (z, g z)) (fun z => c.v (z, g z)) := by
  have hh : s.Hit x (c.reeb (x, c.τ)) := by rw [c.time_eq]; exact ⟨y, hit.symm⟩
  have hw := (c.hit_iff.self_of_nhds.mp hh).2
  obtain ⟨g, hg, he, hz, hgraph⟩ :=
    c.height.exists_analyticAt_eventually_eq_zero_iff hw c.transverse
  let G := fun z => (z, g z)
  have hG : AnalyticAt ℝ G x := analyticAt_id.prod hg
  have hGx : G x = (x, c.τ) := Prod.ext rfl he
  have hnear : Tendsto G (𝓝 x) (𝓝 (x, c.τ)) := hGx ▸ hG.continuousAt.tendsto
  have hT : ContDiffAt ℝ 1 (c.reeb ∘ G) x := by
    have hr : ContDiffAt ℝ 1 c.reeb (G x) := hGx.symm ▸ c.time_smooth
    exact hr.comp x hG.contDiffAt
  refine ⟨g, hg, he, hz, ?_⟩
  obtain ⟨W, V, hW, hx, hV, hy, hWV⟩ := mem_nhds_prod_iff'.mp c.lift
  have hf : ∀ᶠ p : Param in 𝓝 (x, t), s.Hit p.1 p.2 →
      p.2 = c.reeb (G p.1) ∧ c.v (G p.1) = 0 ∧
      ∀ a ∈ V, s.flow p.2 (s.depart p.1) = s.arrive a → a = c.u (G p.1) := by
    rw [← c.map_nhds, eventually_map]
    filter_upwards [c.hit_iff, hgraph, hW.mem_nhds hx] with p hp hgp hpW hhit
    obtain ⟨hv, hw⟩ := hp.mp hhit
    have hgp' : G p.1 = p := Prod.ext rfl (hgp.mp hw)
    rw [hgp']
    exact ⟨rfl, hv, fun a ha => hWV (a := (p, a)) ⟨hpW, ha⟩⟩
  refine ⟨hT, c.angle.comp_of_eq hG hGx, c.radial.comp_of_eq hG hGx,
    c.regular hg.differentiableAt he hz, ?_, ?_⟩
  · have hb : ∀ᶠ z in 𝓝 x, c.v (G z) = 0 → s.Hit z (c.reeb (G z)) := by
      filter_upwards [hnear.eventually c.hit_iff, hz] with z hgz hwz hvz
      exact hgz.mpr ⟨hvz, hwz⟩
    filter_upwards [hf, (continuousAt_fst (p := (x, t))).eventually hb] with p hp hb'
    exact ⟨fun h => ⟨(hp h).1, (hp h).2.1⟩, fun ⟨e, h⟩ => by rw [e]; exact hb' h⟩
  · have hp : Tendsto (fun q : ℝ × Param => (q.1, q.2.1)) (𝓝 (x, t, y)) (𝓝 (x, t)) :=
      (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have ha : Tendsto (fun q : ℝ × Param => q.2.2) (𝓝 (x, t, y)) (𝓝 y) :=
      continuous_snd.snd.continuousAt
    filter_upwards [hp.eventually hf, ha.eventually (hV.mem_nhds hy)] with q hq hqV h
    obtain ⟨hTq, hvq, huq⟩ := hq ⟨_, h.symm⟩
    exact ⟨Prod.ext hTq (huq _ hqV h), hvq⟩

theorem HitCharts.project (h : s.HitCharts) (hit : s.flow t (s.depart x) = s.arrive y) :
    ∃ T U V, s.IsHitProjection x t y T U V := by
  obtain ⟨c⟩ := h x t y hit
  obtain ⟨g, _, _, _, hp⟩ := c.project hit
  exact ⟨_, _, _, hp⟩

/-- A scalar analytic obstruction for the continuation of the hit relation. -/
theorem HitCharts.localSection (h : s.HitCharts) : Flight.LocalSection s.Hit := by
  rintro x t ⟨y, he⟩
  obtain ⟨T, U, V, hp⟩ := h.project he.symm
  exact ⟨T, V, (hp.time.eventually (by simp)).mono fun _ a => a.continuousAt,
    hp.radial, hp.hit_iff⟩

/-- Joint projection of Reeb time and lifted angle for the contact identity. -/
theorem HitCharts.hitProjections (h : s.HitCharts) : s.HitProjections := by
  intro x t y hit
  obtain ⟨T, U, V, hp⟩ := h.project hit
  exact ⟨fun z => (T z, U z), hp.time.differentiableAt_one.prodMk hp.angle.differentiableAt,
    hp.lift.mono fun _ he hh => (he hh).1⟩

/-- On a continuous local arc of actual hits the radial component vanishes
as a germ. Thus the angular component itself has nonzero derivative. -/
theorem HitCharts.regular_arc (h : s.HitCharts) {A B : ℝ → ℝ}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x)
    (hit : ∀ᶠ z in 𝓝 x, s.flow (A z) (s.depart z) = s.arrive (B z)) :
    ContDiffAt ℝ 1 A x ∧ AnalyticAt ℝ B x ∧ deriv B x ≠ 0 := by
  obtain ⟨T, U, V, hp⟩ := h.project hit.self_of_nhds
  have ht : Tendsto (fun z => (z, A z, B z)) (𝓝 x) (𝓝 (x, A x, B x)) :=
    (continuousAt_id.prodMk (hA.prodMk hB)).tendsto
  have he : ∀ᶠ z in 𝓝 x, (A z, B z) = (T z, U z) ∧ V z = 0 := by
    filter_upwards [ht.eventually hp.lift, hit] with z hz hhit
    exact hz hhit
  have ha : A =ᶠ[𝓝 x] T := he.mono fun _ hz => congrArg Prod.fst hz.1
  have hb : B =ᶠ[𝓝 x] U := he.mono fun _ hz => congrArg Prod.snd hz.1
  have hv : V =ᶠ[𝓝 x] fun _ => 0 := he.mono fun _ hz => hz.2
  refine ⟨hp.time.congr_of_eventuallyEq ha, hp.angle.congr hb.symm, ?_⟩
  rw [hb.deriv_eq]
  exact hp.regular.resolve_right fun hn => hn (hv.deriv_eq.trans (deriv_const _ _))

/-- A regular analytic extension of the lifted angle through each hit.
If the angle derivative vanishes, the radial derivative is nonzero. Adding
the radial coordinate then preserves the angle at every nearby hit and
gives a nonzero derivative even at an isolated hit. -/
theorem HitCharts.analyticTerminal (h : s.HitCharts) : s.AnalyticTerminal := by
  intro x t y hit
  obtain ⟨T, U, V, hp⟩ := h.project hit
  by_cases hu : deriv U x = 0
  · have hv := hp.regular.resolve_left (not_not.mpr hu)
    refine ⟨U + V, hp.angle.add hp.radial, ?_, ?_⟩
    · rw [deriv_add hp.angle.differentiableAt hp.radial.differentiableAt, hu, zero_add]
      exact hv
    · filter_upwards [hp.lift] with q hq hh
      obtain ⟨he, hz⟩ := hq hh
      rw [Pi.add_apply, hz, add_zero]
      exact congrArg Prod.snd he
  · exact ⟨U, hp.angle, hu, hp.lift.mono fun _ he hh => congrArg Prod.snd (he hh).1⟩

theorem HitCharts.analyticTerminal_of_full (h : s.HitCharts) (_ : s.Full) :
    s.AnalyticTerminal :=
  h.analyticTerminal

end Sections
end Neck
