-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Travel
public import Neck.Stokes

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck

section Flight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : E → E →L[ℝ] ℝ} {R : E → E} {Φ : ℝ → E → E}
  {γ η : ℝ → E} {Au As : ℝ → ℝ}

theorem ActionPrimitiveOn.continuous_of_univ (h : ActionPrimitiveOn α γ Au univ) :
    Continuous Au :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDeriv x (mem_univ x)).continuousAt

/-- The lifted flight identity with continuous endpoint values. The pullback
of the arrival primitive by the angle lift only needs to be differentiable
in the interior, where the two parametrizations agree as germs. -/
theorem flight_action_lift {a b : ℝ} {T F : ℝ → ℝ}
    (hu : ActionPrimitiveOn α γ Au univ) (hs : ActionPrimitiveOn α η As univ)
    (hab : a ≤ b) (hT : ContinuousOn T (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ T x ∧ DifferentiableAt ℝ F x)
    (hr : ∀ x ∈ Ioo a b, ReebFlightAt α R Φ (T x) (γ x) (deriv γ x))
    (hit : EqOn (η ∘ F) (fun x ↦ Φ (T x) (γ x)) (Ioo a b)) :
    As (F b) - As (F a) = Au b - Au a + (T b - T a) := by
  have hsF : ActionPrimitiveOn α (η ∘ F) (As ∘ F) (Ioo a b) :=
    hs.comp (fun x hx ↦ (hd x hx).2) (fun _ _ ↦ mem_univ _)
  have hc : ContinuousOn (fun x ↦ As (F x) - (Au x + T x)) (Icc a b) :=
    (hs.continuous_of_univ.comp_continuousOn hF).sub (hu.continuous_of_univ.continuousOn.add hT)
  have hz : (∫ _x in a..b, (0 : ℝ)) =
      (As (F b) - (Au b + T b)) - (As (F a) - (Au a + T a)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc ?_ intervalIntegrable_const
    intro x hx
    have ht := (hd x hx).1
    have he := hit.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
    have h := (hsF.hasDeriv x hx).sub ((hu.hasDeriv x (mem_univ x)).add ht.hasDerivAt)
    rw [flight_curve (hu.differentiable x (mem_univ x)) ht (hr x hx) he, sub_self] at h
    exact h
  rw [intervalIntegral.integral_zero, sub_sub_sub_comm, add_sub_add_comm] at hz
  exact sub_eq_zero.mp hz.symm

end Flight

namespace Sections

variable {X : Type*} [MetricSpace X] {s : Sections X} {J : ℝ} {Au As : ℝ → ℝ}

/-- Interior regularity of the time and angle along each continuous arc
of exact hits. No continuation past either endpoint is required. -/
def RegularHits (s : Sections X) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ T F : ℝ → ℝ,
    ContinuousOn T (Icc a b) → ContinuousOn F (Icc a b) →
    (∀ x ∈ Icc a b, s.flow (T x) (s.depart x) = s.arrive (F x)) →
    ∀ x ∈ Ioo a b, DifferentiableAt ℝ T x ∧ DifferentiableAt ℝ F x

/-- A local section projection gives the time and lifted angle of all
nearby exact hits. The graph need only contain the hits, so this condition
does not imply that hits persist at nearby departure angles. -/
def HitProjections (s : Sections X) : Prop :=
  ∀ x t y, s.flow t (s.depart x) = s.arrive y →
    ∃ g : ℝ → Param, DifferentiableAt ℝ g x ∧
      ∀ᶠ p : ℝ × Param in 𝓝 (x, t, y),
        s.flow p.2.1 (s.depart p.1) = s.arrive p.2.2 → p.2 = g p.1

theorem HitProjections.regularHits (hp : s.HitProjections) : s.RegularHits := by
  intro a b _ T F hT hF hit x hx
  obtain ⟨g, hg, hlocal⟩ := hp x (T x) (F x) (hit x (Ioo_subset_Icc_self hx))
  have hi : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have ht : Tendsto (fun z ↦ (z, T z, F z)) (𝓝 x) (𝓝 (x, T x, F x)) :=
    (continuousAt_id.prodMk ((hT.continuousAt hi).prodMk (hF.continuousAt hi))).tendsto
  have he : (fun z ↦ (T z, F z)) =ᶠ[𝓝 x] g := by
    filter_upwards [ht.eventually hlocal, hi] with z hz hzi
    exact hz (hit z hzi)
  have hd := hg.congr_of_eventuallyEq he
  exact ⟨hd.fst, hd.snd⟩

/-- Combine the two cylinder primitives in a chosen ambient space with
the Reeb differential along the departure curve. Only the compatibility
of the ambient map with the flow is used here. -/
theorem actionLaw_of_primitives (s : Sections X) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : X → E)
    {α : E → E →L[ℝ] ℝ} {R : E → E} {Φ : ℝ → E → E}
    (hflow : ∀ t p, Φ t (e p) = e (s.flow t p))
    (hr : ∀ t x, ReebFlightAt α R Φ t (e (s.depart x)) (deriv (e ∘ s.depart) x))
    (hreg : s.RegularHits)
    (hu : ActionPrimitiveOn α (e ∘ s.depart) Au univ)
    (hs : ActionPrimitiveOn α (e ∘ s.arrive) As univ)
    (hJ : 0 < J) (hAu : ∀ x, Au (x + 2 * π) = Au x + J)
    (hAs : ∀ x, As (x + 2 * π) = As x + J) : s.ActionLaw J Au As := by
  refine ⟨hJ, hu.continuous_of_univ, hs.continuous_of_univ, hAu, hAs, ?_⟩
  intro a b hab T F hT hF hit
  refine flight_action_lift hu hs hab hT hF (hreg hab T F hT hF hit)
    (fun x _ ↦ hr (T x) x) ?_
  intro x hx
  exact (congrArg e (hit x (Ioo_subset_Icc_self hx))).symm.trans (hflow _ _).symm

/-- Pointwise Reeb data for embedded circles with a common positive
primitive increment. The metric phase space itself needs no linear structure. -/
structure ReebData (s : Sections X) (J : ℝ) (Au As : ℝ → ℝ) : Prop where
  pos : 0 < J
  unstable_step : ∀ x, Au (x + 2 * π) = Au x + J
  stable_step : ∀ x, As (x + 2 * π) = As x + J
  regular : s.RegularHits
  ambient : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (e : X → E) (α : E → E →L[ℝ] ℝ) (R : E → E) (Φ : ℝ → E → E),
    IsEmbedding e ∧ (∀ t p, Φ t (e p) = e (s.flow t p)) ∧
    (∀ t x, ReebFlightAt α R Φ t (e (s.depart x)) (deriv (e ∘ s.depart) x)) ∧
    ActionPrimitiveOn α (e ∘ s.depart) Au univ ∧
    ActionPrimitiveOn α (e ∘ s.arrive) As univ

theorem ReebData.actionLaw (h : s.ReebData J Au As) : s.ActionLaw J Au As := by
  obtain ⟨E, _, _, e, α, R, Φ, _, hflow, hr, hu, hs⟩ := h.ambient
  exact s.actionLaw_of_primitives e hflow hr h.regular hu hs h.pos h.unstable_step h.stable_step

end Sections
end Neck
