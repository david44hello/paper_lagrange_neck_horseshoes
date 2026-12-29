-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Contact
public import Neck.Cylinder
public import Neck.Local

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X] {s : Sections X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem OrientedCylinder.integrals {α : E → E →L[ℝ] ℝ} {o f : ℝ → E}
    (c : OrientedCylinder α o f) (ha : Differentiable ℝ α) :
    EqualAngularAction (actionDensity α f) (actionDensity α o) := by
  have h := EqualAngularAction.of_parametrized_cylinder (α := α) c.smooth
    (fun _ _ => ha _) c.seam (fun p hp => (c.characteristic p hp).vanishes)
  rwa [c.outer, c.inner] at h

namespace ReebModel
variable (r : ReebModel s E)

theorem central : (∫ θ in 0..2 * π, actionDensity r.α r.orbit θ) = r.period := by
  have h : actionDensity r.α r.orbit = fun _ => r.period / (2 * π) := by
    ext θ
    simp only [actionDensity, (r.parametrized θ).deriv, map_smul, smul_eq_mul, r.unit, mul_one]
  rw [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_div_cancel₀ _ two_pi_pos.ne']

theorem out_cont : Continuous (actionDensity r.α (r.e ∘ s.depart)) :=
  actionDensity_continuous r.out_smooth (fun _ => r.smooth.continuous.continuousAt)

theorem in_cont : Continuous (actionDensity r.α (r.e ∘ s.arrive)) :=
  actionDensity_continuous r.in_smooth (fun _ => r.smooth.continuous.continuousAt)

theorem on_lifts (h : s.HitProjections) :
    s.ActionLaw r.period (angularPrimitive (actionDensity r.α (r.e ∘ s.depart)))
      (angularPrimitive (actionDensity r.α (r.e ∘ s.arrive))) := by
  refine actionLaw_of_primitives s r.e (R := r.R) r.extension (fun t x => ?_)
    h.regularHits (angularPrimitive_on (r.out_smooth.differentiable one_ne_zero) r.out_cont _)
    (angularPrimitive_on (r.in_smooth.differentiable one_ne_zero) r.in_cont _) r.positive ?_ ?_
  · simpa only [one_smul] using r.invariant t x 1
  · intro x
    rw [angularPrimitive_step r.out_cont (actionDensity_periodic _ (r.out_per.comp r.e)),
      (r.out_cyl.integrals r.smooth).eq, r.central]
  · intro x
    rw [angularPrimitive_step r.in_cont (actionDensity_periodic _ (r.in_per.comp r.e)),
      (r.in_cyl.integrals r.smooth).eq, r.central]

end ReebModel

/-- The hitting time of a transverse annulus has a smooth local
projection. Other visits to the same section are allowed. -/
def LocalClock (s : Sections X) : Prop :=
  ∀ x t θ v, |v| < s.width → s.flow t (s.depart x) = s.chart false (θ,v) →
    ∃ f : ℝ → ℝ, DifferentiableAt ℝ f x ∧
      ∀ᶠ z : Param × Param in 𝓝 ((x,t),(θ,v)),
        s.flow z.1.2 (s.depart z.1.1) = s.chart false z.2 → z.1.2 = f z.1.1

theorem Transport.time_diff {d : ℝ → ℝ} (c : s.Transport d) (h : s.LocalClock) :
    Differentiable ℝ c.time := by
  intro θ
  obtain ⟨f, hf, hl⟩ := h _ _ _ _ (c.in_strip θ) (c.graph θ)
  have hd := (c.analytic θ (mem_univ _)).continuousAt
  have hh := ((c.source_cont.continuousAt.prodMk c.time_cont.continuousAt).prodMk
    (continuousAt_id.prodMk hd)).tendsto.eventually hl
  have he : (f ∘ c.source) =ᶠ[𝓝 θ] c.time := hh.mono fun x hx => (hx (c.graph x)).symm
  exact (hf.comp θ (c.source_analytic θ (mem_univ _)).differentiableAt).congr_of_eventuallyEq he.symm

/-- A radial gauge for the pullback of the contact form on the incoming
annulus. The coefficient of the area form never vanishes in the strip. -/
structure Gauge (r : ReebModel s E) where
  F : Param → ℝ
  A : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  per : ∀ v, Function.Periodic (fun θ => F (θ,v)) (2 * π)
  contF : Continuous F
  contA : Continuous (Function.uncurry A)
  contb : Continuous (Function.uncurry b)
  radial : ∀ θ v, |v| < s.width → HasDerivAt (A θ) (b θ v) v
  nonzero : ∀ θ v, |v| < s.width → b θ v ≠ 0
  gauge : ∀ p : Param, |p.2| < s.width →
    RadialGaugeAt r.α (r.e ∘ s.chart false) A F p

namespace Gauge
variable {r : ReebModel s E} (a : Gauge r) {d : ℝ → ℝ} (c : s.Transport d)

theorem strip {θ v : ℝ} (c : s.Transport d) (hv : v ∈ uIcc 0 (d θ)) : |v| < s.width := by
  have h := abs_lt.mp (c.in_strip θ)
  have hpos := (abs_nonneg _).trans_lt (c.in_strip θ)
  exact abs_lt.mpr ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hpos) h.1) hv.1,
    lt_of_le_of_lt hv.2 (max_lt hpos h.2)⟩

include c in
theorem closes : ClosesOnTurn (fun θ => a.F (θ,d θ)) := by
  have hd : Continuous d :=
    continuous_iff_continuousAt.mpr fun θ => (c.analytic θ (mem_univ _)).continuousAt
  refine ⟨(a.contF.comp (continuous_id.prodMk hd)).continuousOn, ?_⟩
  rw [show d (2 * π) = d 0 by simpa using c.periodic 0]
  simpa using a.per (d 0) 0

/-- Apply the differential and Stokes identities to the actual lifted graph. -/
def flight (h : s.LocalClock) (hi : ∀ θ, s.chart false (θ,0) = s.arrive θ) :
    AnnularFlight E d a.b := by
  have hd : Continuous d :=
    continuous_iff_continuousAt.mpr fun θ => (c.analytic θ (mem_univ _)).continuousAt
  have hf : ContDiff ℝ 1 c.source := contDiff_iff_contDiffAt.mpr
    fun θ => (c.source_analytic θ (mem_univ _)).contDiffAt
  have hzero : |(0:ℝ)| < s.width := by
    rw [abs_zero]
    exact (abs_nonneg _).trans_lt (c.in_strip 0)
  refine {
    α := r.α, R := r.R, Φ := r.Φ, γ := r.e ∘ s.depart ∘ c.source, τ := c.time
    χ := r.e ∘ s.chart false, F := a.F, A := a.A
    source := fun θ _ => (r.out_smooth.differentiable one_ne_zero _).comp θ
      (hf.differentiable one_ne_zero _)
    time := fun θ _ => c.time_diff h θ
    graph := fun θ _ => (c.analytic θ (mem_univ _)).differentiableAt
    flow := ?_, hit := ?_, gauge_graph := fun θ _ => a.gauge _ (c.in_strip θ)
    gauge_zero := fun θ _ => a.gauge _ hzero
    time_closes := ⟨c.time_cont.continuousOn, by simpa using c.time_period 0⟩
    graph_closes := a.closes c
    zero_closes := ⟨(a.contF.comp (continuous_id.prodMk continuous_const)).continuousOn, by
      simpa using a.per 0 0⟩
    cylinders := ?_
    graph_integrable := (a.contA.comp (continuous_id.prodMk hd)).intervalIntegrable _ _
    zero_integrable := (a.contA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    radial := ?_ }
  · intro θ _
    have he := ((r.out_smooth.differentiable one_ne_zero (c.source θ)).hasDerivAt.scomp θ
      (hf.differentiable one_ne_zero θ).hasDerivAt).deriv
    change ReebFlightAt _ _ _ _ _ (deriv ((r.e ∘ s.depart) ∘ c.source) θ)
    rw [he]
    exact r.invariant _ _ _
  · intro θ _
    simp only [Function.comp_apply, r.extension, c.graph]
  · have he := EqualAngularAction.of_common (r.out_cyl.integrals r.smooth)
      (r.in_cyl.integrals r.smooth)
    have hz : (fun θ => (r.e ∘ s.chart false) (θ,0)) = r.e ∘ s.arrive := by
      ext θ; simp [hi]
    rw [hz]
    exact he.comp_left (r.out_smooth.differentiable one_ne_zero) r.out_cont
      (r.out_per.comp r.e) hf (by simpa using c.degree 0)
  · exact ⟨fun θ _ => (a.contA.comp (continuous_const.prodMk continuous_id)).continuousOn,
      fun θ _ v hv => a.radial _ _ (strip c (uIoo_subset_uIcc_self hv)),
      fun θ _ => (a.contb.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _⟩

theorem area (a : Gauge r) (h : s.LocalClock) (hi : ∀ θ, s.chart false (θ,0) = s.arrive θ) :
    s.ContactArea := by
  intro d c
  exact ⟨a.b, a.contb, fun θ _ v hv => a.nonzero θ v (strip c hv),
    E, inferInstance, inferInstance, r.e, a.flight c h hi, r.embedding.injective, rfl, rfl, rfl,
    r.extension⟩

end Gauge
end Sections
end Neck
