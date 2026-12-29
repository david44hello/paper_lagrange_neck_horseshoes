-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Neck

/-! # Reeb flight and signed area

Work in real normed coordinates. The flow and forms need only have the stated
properties at the points of the flight. In particular, invariance can be
checked on tangent vectors to the source section.
-/

section Flight

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α : E → E →L[ℝ] ℝ} {R : E → E} {Φ : ℝ → E → E}

/-- Split the joint derivative into the fixed-time and time directions. -/
theorem ReebFlightAt.eval {t : ℝ} {x v : E} (h : ReebFlightAt α R Φ t x v) (s : ℝ) :
    α (Φ t x) (fderiv ℝ (Function.uncurry Φ) (t, x) (s, v)) = α x v + s := by
  let D := fderiv ℝ (Function.uncurry Φ) (t, x)
  have hD := h.differentiable.hasFDerivAt
  have ht : D (1, 0) = R (Φ t x) := by
    have htime := hD.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact htime.unique h.velocity
  have hx : D (0, v) = fderiv ℝ (Φ t) x v := by
    have hfix := hD.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    exact (congrArg (fun L : E →L[ℝ] E ↦ L v) hfix.fderiv).symm
  change α (Φ t x) (D (s, v)) = _
  rw [show (s, v) = (0, v) + s • ((1, 0) : ℝ × E) by simp,
    map_add, map_smul, ht, hx, map_add, map_smul, h.invariant, h.normalized, smul_eq_mul, mul_one]

/-- The differential flight identity evaluated on a single tangent vector
of a parametrized section `σ`. -/
theorem flight_identity_apply {σ : X → E} {τ : X → ℝ} {p v : X}
    (hσ : DifferentiableAt ℝ σ p) (hτ : DifferentiableAt ℝ τ p)
    (h : ReebFlightAt α R Φ (τ p) (σ p) (fderiv ℝ σ p v)) :
    α (Φ (τ p) (σ p)) (fderiv ℝ (fun q ↦ Φ (τ q) (σ q)) p v) =
      α (σ p) (fderiv ℝ σ p v) + fderiv ℝ τ p v := by
  have hG := h.differentiable.hasFDerivAt.comp p (hτ.hasFDerivAt.prodMk hσ.hasFDerivAt)
  rw [show fderiv ℝ (fun q ↦ Φ (τ q) (σ q)) p = _ from hG.fderiv]
  exact h.eval _

/-- For `G q = Φ (τ q) (σ q)`, the one-form identity `G*α - σ*α = dτ`. -/
theorem flight_identity {σ : X → E} {τ : X → ℝ} {p : X}
    (hσ : DifferentiableAt ℝ σ p) (hτ : DifferentiableAt ℝ τ p)
    (h : ∀ v, ReebFlightAt α R Φ (τ p) (σ p) (fderiv ℝ σ p v)) :
    (α (Φ (τ p) (σ p))).comp (fderiv ℝ (fun q ↦ Φ (τ q) (σ q)) p) -
      (α (σ p)).comp (fderiv ℝ σ p) = fderiv ℝ τ p := by
  ext v
  change α (Φ (τ p) (σ p)) (fderiv ℝ (fun q ↦ Φ (τ q) (σ q)) p v) -
    α (σ p) (fderiv ℝ σ p v) = _
  rw [flight_identity_apply hσ hτ (h v), add_sub_cancel_left]

/-- The action density of a parametrized curve. -/
def actionDensity (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (t : ℝ) : ℝ :=
  α (γ t) (deriv γ t)

/-- The flight identity along a curve. The target may have its own
parametrization, provided it agrees locally with the flight. -/
theorem flight_curve {γ η : ℝ → E} {τ : ℝ → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hτ : DifferentiableAt ℝ τ t)
    (h : ReebFlightAt α R Φ (τ t) (γ t) (deriv γ t))
    (hit : η =ᶠ[𝓝 t] fun s ↦ Φ (τ s) (γ s)) :
    actionDensity α η t = actionDensity α γ t + deriv τ t := by
  unfold actionDensity
  rw [hit.eq_of_nhds, hit.deriv_eq]
  exact flight_identity_apply (v := 1) hγ hτ h

/-- An action primitive on a lifted arc. It need not be periodic. -/
structure ActionPrimitiveOn (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (U : ℝ → ℝ) (s : Set ℝ) :
    Prop where
  differentiable : ∀ t ∈ s, DifferentiableAt ℝ γ t
  hasDeriv : ∀ t ∈ s, HasDerivAt U (actionDensity α γ t) t

/-- Pull back a primitive by a change of parameter, e.g. the lift of the
terminal angle as a function of the initial angle. -/
theorem ActionPrimitiveOn.comp {γ : ℝ → E} {U f : ℝ → ℝ} {s r : Set ℝ}
    (h : ActionPrimitiveOn α γ U s) (hf : ∀ t ∈ r, DifferentiableAt ℝ f t)
    (hm : MapsTo f r s) : ActionPrimitiveOn α (γ ∘ f) (U ∘ f) r := by
  refine ⟨fun t ht ↦ (h.differentiable _ (hm ht)).comp t (hf t ht), ?_⟩
  intro t ht
  have hd := (h.differentiable _ (hm ht)).hasDerivAt.scomp t (hf t ht).hasDerivAt
  unfold actionDensity
  rw [hd.deriv, Function.comp_apply, map_smul, smul_eq_mul, mul_comm]
  exact (h.hasDeriv _ (hm ht)).comp t (hf t ht).hasDerivAt

variable {γ η : ℝ → E} {τ U V : ℝ → ℝ} {a b : ℝ}

/-- The integrated flight identity on any subarc, in either orientation.
Only the open arc needs the flow hypotheses. No integrability of the
individual derivatives is required when primitives are given. -/
theorem flight_action (hu : ActionPrimitiveOn α γ U (uIcc a b))
    (hv : ActionPrimitiveOn α η V (uIcc a b))
    (hc : ContinuousOn τ (uIcc a b))
    (hτ : ∀ t ∈ uIoo a b, DifferentiableAt ℝ τ t)
    (h : ∀ t ∈ uIoo a b, ReebFlightAt α R Φ (τ t) (γ t) (deriv γ t))
    (hit : EqOn η (fun t ↦ Φ (τ t) (γ t)) (uIoo a b)) :
    τ b - τ a = (V b - V a) - (U b - U a) := by
  have hcont : ContinuousOn (fun t ↦ V t - U t - τ t) (uIcc a b) :=
    ((HasDerivAt.continuousOn hv.hasDeriv).sub (HasDerivAt.continuousOn hu.hasDeriv)).sub hc
  have hz : (∫ _t in a..b, (0 : ℝ)) = (V b - U b - τ b) - (V a - U a - τ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont ?_ intervalIntegrable_const
    intro t ht
    have ht' : t ∈ uIcc a b := uIoo_subset_uIcc_self ht
    have he : η =ᶠ[𝓝 t] fun s ↦ Φ (τ s) (γ s) :=
      hit.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    have hd := ((hv.hasDeriv t ht').sub (hu.hasDeriv t ht')).sub (hτ t ht).hasDerivAt
    rw [flight_curve (hu.differentiable t ht') (hτ t ht) (h t ht) he,
      add_sub_cancel_left, sub_self] at hd
    exact hd.hasDerivWithinAt
  rw [intervalIntegral.integral_zero] at hz
  linarith

/-- Direct line-integral version. The difference of the two densities is
the derivative of the time, so its integrability follows by subtraction. -/
theorem flight_integral (hγ : ∀ t ∈ uIoo a b, DifferentiableAt ℝ γ t)
    (hc : ContinuousOn τ (uIcc a b))
    (hτ : ∀ t ∈ uIoo a b, DifferentiableAt ℝ τ t)
    (h : ∀ t ∈ uIoo a b, ReebFlightAt α R Φ (τ t) (γ t) (deriv γ t))
    (hit : EqOn η (fun t ↦ Φ (τ t) (γ t)) (uIoo a b))
    (hi : IntervalIntegrable (actionDensity α γ) volume a b)
    (hj : IntervalIntegrable (actionDensity α η) volume a b) :
    (∫ t in a..b, actionDensity α η t) - (∫ t in a..b, actionDensity α γ t) =
      τ b - τ a := by
  rw [← intervalIntegral.integral_sub hj hi]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hc ?_ (hj.sub hi)
  intro t ht
  have he : η =ᶠ[𝓝 t] fun s ↦ Φ (τ s) (γ s) :=
    hit.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
  rw [flight_curve (hγ t ht) (hτ t ht) (h t ht) he, add_sub_cancel_left]
  exact (hτ t ht).hasDerivAt.hasDerivWithinAt

end Flight

/-! ## The annulus in radial gauge

In the coordinates `(θ,v)` write the pullback as `A dθ + dF`. The exact
term can be nonzero on both boundary curves. With the orientation
`dv ∧ dθ` the area coefficient is the radial derivative of `A`.
-/

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The decomposition of the pullback of the one-form at one point
of an annular chart. -/
structure RadialGaugeAt (α : E → E →L[ℝ] ℝ) (χ : Param → E)
    (A : ℝ → ℝ → ℝ) (F : Param → ℝ) (p : Param) : Prop where
  chart : DifferentiableAt ℝ χ p
  potential : DifferentiableAt ℝ F p
  pullback : ∀ w : Param, α (χ p) (fderiv ℝ χ p w) =
    A p.1 p.2 * w.1 + fderiv ℝ F p w

variable {α : E → E →L[ℝ] ℝ} {χ : Param → E} {A : ℝ → ℝ → ℝ} {F : Param → ℝ}
  {d : ℝ → ℝ} {θ : ℝ}

/-- Restrict the chart identity to the graph tangent `(1,d' θ)`. -/
theorem RadialGaugeAt.graph (hg : RadialGaugeAt α χ A F (θ, d θ))
    (hd : DifferentiableAt ℝ d θ) :
    HasDerivAt (fun t ↦ F (t, d t))
      (actionDensity α (fun t ↦ χ (t, d t)) θ - A θ (d θ)) θ := by
  have hp := (hasDerivAt_id' θ).prodMk hd.hasDerivAt
  have hχ := hg.chart.hasFDerivAt.comp_hasDerivAt θ hp
  have hF := hg.potential.hasFDerivAt.comp_hasDerivAt θ hp
  have he : deriv (fun t ↦ χ (t, d t)) θ = fderiv ℝ χ (θ, d θ) (1, deriv d θ) := hχ.deriv
  unfold actionDensity
  rw [he, hg.pullback, mul_one, add_sub_cancel_left]
  exact hF

/-- The transition formula in radial gauge. Its time correction is the
flight time minus the potential on the arriving graph. -/
theorem flight_graph {γ : ℝ → E} {R : E → E} {Φ : ℝ → E → E} {τ : ℝ → ℝ}
    (hγ : DifferentiableAt ℝ γ θ) (hτ : DifferentiableAt ℝ τ θ)
    (h : ReebFlightAt α R Φ (τ θ) (γ θ) (deriv γ θ))
    (hit : (fun t ↦ χ (t, d t)) =ᶠ[𝓝 θ] fun t ↦ Φ (τ t) (γ t))
    (hg : RadialGaugeAt α χ A F (θ, d θ)) (hd : DifferentiableAt ℝ d θ) :
    HasDerivAt (fun t ↦ τ t - F (t, d t)) (A θ (d θ) - actionDensity α γ θ) θ := by
  have hdiff := hτ.hasDerivAt.sub (hg.graph hd)
  rw [flight_curve hγ hτ h hit, show deriv τ θ -
    (actionDensity α γ θ + deriv τ θ - A θ (d θ)) = A θ (d θ) - actionDensity α γ θ
      by ring] at hdiff
  exact hdiff

end Gauge

/-- A radial primitive on just the segments swept between the two graphs.
The order of the endpoints is allowed to vary with the angle. -/
structure RadialPrimitive (d : ℝ → ℝ) (b A : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ θ ∈ Ioo 0 (2 * π), ContinuousOn (A θ) (uIcc 0 (d θ))
  hasDeriv : ∀ θ ∈ Ioo 0 (2 * π), ∀ v ∈ uIoo 0 (d θ), HasDerivAt (A θ) (b θ v) v
  integrable : ∀ θ ∈ Ioo 0 (2 * π), IntervalIntegrable (b θ) volume 0 (d θ)

variable {d : ℝ → ℝ} {b A : ℝ → ℝ → ℝ}

/-- Signed area is the difference of the two angular integrals, even
when the graphs cross or coincide on part of the turn. -/
theorem RadialPrimitive.area (hr : RadialPrimitive d b A)
    (hd : IntervalIntegrable (fun θ ↦ A θ (d θ)) volume 0 (2 * π))
    (h₀ : IntervalIntegrable (fun θ ↦ A θ 0) volume 0 (2 * π)) :
    (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) =
      (∫ θ in 0..2 * π, A θ (d θ)) - (∫ θ in 0..2 * π, A θ 0) := by
  rw [← intervalIntegral.integral_sub hd h₀]
  apply intervalIntegral.integral_congr_Ioo_of_le two_pi_pos.le
  intro θ hθ
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (hr.continuous θ hθ)
    (fun v hv ↦ (hr.hasDeriv θ hθ v hv).hasDerivWithinAt) (hr.integrable θ hθ)

/-- Endpoint agreement on one turn is enough for the exact terms. -/
structure ClosesOnTurn (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Icc 0 (2 * π))
  closes : f (2 * π) = f 0

theorem ClosesOnTurn.sub {f g : ℝ → ℝ} (hf : ClosesOnTurn f) (hg : ClosesOnTurn g) :
    ClosesOnTurn (fun θ ↦ f θ - g θ) :=
  ⟨hf.continuous.sub hg.continuous, by rw [hf.closes, hg.closes]⟩

/-- Equal oriented actions for two integrable angular densities. -/
structure EqualAngularAction (u v : ℝ → ℝ) : Prop where
  left : IntervalIntegrable u volume 0 (2 * π)
  right : IntervalIntegrable v volume 0 (2 * π)
  eq : (∫ θ in 0..2 * π, u θ) = ∫ θ in 0..2 * π, v θ

/-- The cylinder Stokes input in the form of a common positive orbit action. -/
theorem EqualAngularAction.of_period {u v : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (hu : (∫ θ in 0..2 * π, u θ) = P) (hv : (∫ θ in 0..2 * π, v θ) = P) :
    EqualAngularAction u v :=
  ⟨intervalIntegral.intervalIntegrable_of_integral_ne_zero (hu.trans_ne hp.ne'),
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (hv.trans_ne hp.ne'),
    hu.trans hv.symm⟩

/-- Two cylinders with the same oriented orbit action at their inner ends. -/
theorem EqualAngularAction.of_common {u v w : ℝ → ℝ} (hu : EqualAngularAction u w)
    (hv : EqualAngularAction v w) : EqualAngularAction u v :=
  ⟨hu.left, hv.left, hu.eq.trans hv.eq.symm⟩

theorem EqualAngularAction.congr {u v f g : ℝ → ℝ} (h : EqualAngularAction u v)
    (hu : EqOn u f (Ioo 0 (2 * π))) (hv : EqOn v g (Ioo 0 (2 * π))) :
    EqualAngularAction f g := by
  rw [← uIoo_of_le two_pi_pos.le] at hu hv
  exact ⟨h.left.congr_uIoo hu, h.right.congr_uIoo hv,
    (intervalIntegral.integral_congr_uIoo hu).symm.trans
      (h.eq.trans (intervalIntegral.integral_congr_uIoo hv))⟩

/-- Stokes on a cylinder cut at angle zero. Write its pulled-back form
as `A dθ + B dr`, with `r = 0` at the orbit and `r = 1` at the local circle.
Closedness is required only in the interior. The two cut edges cancel. -/
theorem EqualAngularAction.of_cylinder {A B : Param → ℝ}
    (ha : ContinuousOn A (Icc (0, 0) (2 * π, 1)))
    (hb : ContinuousOn B (Icc (0, 0) (2 * π, 1)))
    (hda : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, DifferentiableAt ℝ A p)
    (hdb : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, DifferentiableAt ℝ B p)
    (hclosed : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1,
      fderiv ℝ A p (0, 1) = fderiv ℝ B p (1, 0))
    (hcut : ∀ r ∈ Ioo 0 1, B (2 * π, r) = B (0, r)) :
    EqualAngularAction (fun θ ↦ A (θ, 1)) (fun θ ↦ A (θ, 0)) := by
  have hi (r : ℝ) (hr : r ∈ Icc 0 1) :
      IntervalIntegrable (fun θ ↦ A (θ, r)) volume 0 (2 * π) :=
    ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le
      (ha.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hθ ↦ ⟨⟨hθ.1, hr.1⟩, ⟨hθ.2, hr.2⟩⟩))
  refine ⟨hi 1 (right_mem_Icc.mpr zero_le_one), hi 0 (left_mem_Icc.mpr zero_le_one), ?_⟩
  have hz : (fun p ↦ (-fderiv ℝ B p) (1, 0) + fderiv ℝ A p (0, 1))
      =ᵐ[volume.restrict (Icc (0, 0) (2 * π, 1))] fun _ ↦ (0 : ℝ) := by
    rw [← Icc_prod_Icc, Measure.volume_eq_prod,
      ← Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)]
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    change -(fderiv ℝ B p (1, 0)) + fderiv ℝ A p (0, 1) = 0
    rw [hclosed p hp, neg_add_cancel]
  have hs := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p ↦ -B p) A (fun p ↦ -fderiv ℝ B p) (fderiv ℝ A) (0, 0) (2 * π, 1)
    ⟨two_pi_pos.le, zero_le_one⟩ hb.neg ha
    (fun p hp ↦ (hdb p hp).hasFDerivAt.neg) (fun p hp ↦ (hda p hp).hasFDerivAt)
    ((integrable_zero Param ℝ _).congr hz.symm)
  have hseam : (∫ r in (0 : ℝ)..1, -B (2 * π, r)) = ∫ r in (0 : ℝ)..1, -B (0, r) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    exact fun r hr ↦ congrArg Neg.neg (hcut r hr)
  rw [integral_congr_ae hz, integral_zero, hseam, add_sub_cancel_right] at hs
  exact sub_eq_zero.mp hs.symm

/-- Stokes for a parametrized cylinder on which `dα` annihilates the two
tangent directions. For a characteristic cylinder one tangent direction
lies in the kernel of `dα`. Symmetry of the second derivative cancels
the terms from differentiating the tangent vectors. -/
theorem EqualAngularAction.of_parametrized_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → E →L[ℝ] ℝ} {C : Param → E}
    (hc : ∀ p ∈ Icc (0, 0) (2 * π, 1), ContDiffAt ℝ 2 C p)
    (ha : ∀ p ∈ Icc (0, 0) (2 * π, 1), DifferentiableAt ℝ α (C p))
    (hcut : EqOn (fun r ↦ C (2 * π, r)) (fun r ↦ C (0, r)) (Ioo 0 1))
    (hker : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1,
      fderiv ℝ α (C p) (fderiv ℝ C p (0, 1)) (fderiv ℝ C p (1, 0)) =
      fderiv ℝ α (C p) (fderiv ℝ C p (1, 0)) (fderiv ℝ C p (0, 1))) :
    EqualAngularAction (actionDensity α (fun θ ↦ C (θ, 1)))
      (actionDensity α (fun θ ↦ C (θ, 0))) := by
  let w (e p : Param) := α (C p) (fderiv ℝ C p e)
  have hC (p) (hp : p ∈ Icc (0, 0) (2 * π, 1)) :=
    ((hc p hp).differentiableAt (by simp)).hasFDerivAt
  have hw (e : Param) (p) (hp : p ∈ Icc (0, 0) (2 * π, 1)) :
      HasFDerivAt (w e) ((α (C p)).comp ((fderiv ℝ (fderiv ℝ C) p).flip e) +
        ((fderiv ℝ α (C p)).comp (fderiv ℝ C p)).flip (fderiv ℝ C p e)) p := by
    have hd := ((hc p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const e p)
    rw [ContinuousLinearMap.comp_zero, zero_add] at he
    exact ((ha p hp).hasFDerivAt.comp p (hC p hp)).clm_apply he
  have hi : Ioo 0 (2 * π) ×ˢ Ioo 0 1 ⊆ Icc ((0, 0) : Param) (2 * π, 1) := by
    rw [← Icc_prod_Icc]
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have closed (p) (hp : p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1) :
      fderiv ℝ (w (1, 0)) p (0, 1) = fderiv ℝ (w (0, 1)) p (1, 0) := by
    rw [(hw _ p (hi hp)).fderiv, (hw (0, 1) p (hi hp)).fderiv]
    exact congrArg₂ (· + ·)
      (congrArg (α (C p)) ((hc p (hi hp)).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)))
      (hker p hp)
  have seam (r) (hr : r ∈ Ioo 0 1) : w (0, 1) (2 * π, r) = w (0, 1) (0, r) := by
    have dr (θ) (hθ : θ ∈ Icc 0 (2 * π)) :
        deriv (fun s ↦ C (θ, s)) r = fderiv ℝ C (θ, r) (0, 1) := by
      have hd := hC (θ, r) ⟨⟨hθ.1, hr.1.le⟩, ⟨hθ.2, hr.2.le⟩⟩
      exact (hd.comp_hasDerivAt r ((hasDerivAt_const r θ).prodMk (hasDerivAt_id' r))).deriv
    have he := (hcut.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2)).deriv_eq
    rw [dr _ (right_mem_Icc.mpr two_pi_pos.le), dr _ (left_mem_Icc.mpr two_pi_pos.le)] at he
    unfold w
    rw [he, show C (2 * π, r) = C (0, r) from hcut hr]
  have edge (r : ℝ) (hr : r ∈ Icc 0 1) :
      EqOn (fun θ ↦ w (1, 0) (θ, r)) (actionDensity α (fun θ ↦ C (θ, r))) (Ioo 0 (2 * π)) := by
    intro θ hθ
    have hd := hC (θ, r) ⟨⟨hθ.1.le, hr.1⟩, ⟨hθ.2.le, hr.2⟩⟩
    have he := hd.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ r))
    exact congrArg (α (C (θ, r))) he.deriv.symm
  exact (EqualAngularAction.of_cylinder
    (fun p hp ↦ (hw (1, 0) p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hw (0, 1) p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hw _ p (hi hp)).differentiableAt)
    (fun p hp ↦ (hw _ p (hi hp)).differentiableAt) closed seam).congr
      (edge 1 (right_mem_Icc.mpr zero_le_one)) (edge 0 (left_mem_Icc.mpr zero_le_one))

/-- Two densities differing by an exact term have the same action if
the primitive closes. -/
theorem EqualAngularAction.of_exact {u v f : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 (2 * π))
    (hv : IntervalIntegrable v volume 0 (2 * π)) (hf : ClosesOnTurn f)
    (h : ∀ θ ∈ Ioo 0 (2 * π), HasDerivAt f (u θ - v θ) θ) : EqualAngularAction u v := by
  refine ⟨hu, hv, sub_eq_zero.mp ?_⟩
  rw [← intervalIntegral.integral_sub hu hv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le two_pi_pos.le hf.continuous h
      (hu.sub hv), hf.closes, sub_self]

/-- The scalar conclusion when the two actions are already in radial gauge. -/
theorem RadialPrimitive.area_vanishes (hr : RadialPrimitive d b A)
    (he : EqualAngularAction (fun θ ↦ A θ (d θ)) (fun θ ↦ A θ 0)) :
    (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) = 0 := by
  rw [hr.area he.left he.right, he.eq, sub_self]

/-- A flight presented in the lifted arrival angle. The source and the
zero circle carry the two actions supplied by the local cylinders. The
flight equation only specifies points, with no assumption on its pullback.
The gauge is used on the two graphs and its radial primitive between them. -/
structure AnnularFlight (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ → ℝ) (b : ℝ → ℝ → ℝ) where
  α : E → E →L[ℝ] ℝ
  R : E → E
  Φ : ℝ → E → E
  γ : ℝ → E
  τ : ℝ → ℝ
  χ : Param → E
  F : Param → ℝ
  A : ℝ → ℝ → ℝ
  source : ∀ θ ∈ Ioo 0 (2 * π), DifferentiableAt ℝ γ θ
  time : ∀ θ ∈ Ioo 0 (2 * π), DifferentiableAt ℝ τ θ
  graph : ∀ θ ∈ Ioo 0 (2 * π), DifferentiableAt ℝ d θ
  flow : ∀ θ ∈ Ioo 0 (2 * π), ReebFlightAt α R Φ (τ θ) (γ θ) (deriv γ θ)
  hit : EqOn (fun θ ↦ χ (θ, d θ)) (fun θ ↦ Φ (τ θ) (γ θ)) (Ioo 0 (2 * π))
  gauge_graph : ∀ θ ∈ Ioo 0 (2 * π), RadialGaugeAt α χ A F (θ, d θ)
  gauge_zero : ∀ θ ∈ Ioo 0 (2 * π), RadialGaugeAt α χ A F (θ, 0)
  time_closes : ClosesOnTurn τ
  graph_closes : ClosesOnTurn (fun θ ↦ F (θ, d θ))
  zero_closes : ClosesOnTurn (fun θ ↦ F (θ, 0))
  cylinders : EqualAngularAction (actionDensity α γ) (actionDensity α (fun θ ↦ χ (θ, 0)))
  graph_integrable : IntervalIntegrable (fun θ ↦ A θ (d θ)) volume 0 (2 * π)
  zero_integrable : IntervalIntegrable (fun θ ↦ A θ 0) volume 0 (2 * π)
  radial : RadialPrimitive d b A

namespace AnnularFlight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : AnnularFlight E d b)

/-- The graph and zero circle have equal actions in radial gauge. -/
theorem equal_angular_action :
    EqualAngularAction (fun θ ↦ h.A θ (d θ)) (fun θ ↦ h.A θ 0) := by
  have hg := EqualAngularAction.of_exact h.graph_integrable h.cylinders.left
    (h.time_closes.sub h.graph_closes) fun θ hθ ↦
      flight_graph (h.source θ hθ) (h.time θ hθ) (h.flow θ hθ)
        (h.hit.eventuallyEq_of_mem (Ioo_mem_nhds hθ.1 hθ.2)) (h.gauge_graph θ hθ) (h.graph θ hθ)
  have hz := EqualAngularAction.of_exact h.cylinders.right h.zero_integrable h.zero_closes
    fun θ hθ ↦ (h.gauge_zero θ hθ).graph (d := fun _ ↦ 0)
      (hasDerivAt_const θ (0 : ℝ)).differentiableAt
  exact ⟨hg.left, hz.right, hg.eq.trans (h.cylinders.eq.trans hz.eq)⟩

include h in
/-- The signed area identity for a flight in an arbitrary normed ambient space. -/
theorem area_vanishes : (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) = 0 :=
  h.radial.area_vanishes h.equal_angular_action

end AnnularFlight

/-- Forget the choice of ambient coordinates, retaining the discrepancy
and signed density used in the scalar test. -/
def EqualActionData (d : ℝ → ℝ) (b : ℝ → ℝ → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E), Nonempty (AnnularFlight E d b)

theorem AnnularFlight.equal_action_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : AnnularFlight E d b) : EqualActionData d b :=
  ⟨E, inferInstance, inferInstance, ⟨h⟩⟩

/-- The signed double integral of the area density between the graphs vanishes. -/
theorem area_vanishes (he : EqualActionData d b) :
    (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) = 0 := by
  obtain ⟨E, _, _, ⟨h⟩⟩ := he
  exact h.area_vanishes

end Neck
