-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Stokes

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Neck

/-! # Local cylinders and lifted action primitives

In the coordinates `(θ,r)`, the orbit is at `r = 0` and the local circle
at `r = 1`. Both curves are oriented by increasing angle.
-/

section Primitive

variable {f : ℝ → ℝ}

/-- The lifted primitive with value zero at angle zero. -/
def angularPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ θ in 0..x, f θ

theorem angularPrimitive_hasDerivAt (hc : Continuous f) (x : ℝ) :
    HasDerivAt (angularPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem angularPrimitive_continuous (hc : Continuous f) : Continuous (angularPrimitive f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (angularPrimitive_hasDerivAt hc x).continuousAt

theorem angularPrimitive_step (hc : Continuous f) (hp : Function.Periodic f (2 * π)) (x : ℝ) :
    angularPrimitive f (x + 2 * π) = angularPrimitive f x + ∫ θ in 0..2 * π, f θ := by
  simpa only [angularPrimitive, zero_add] using
    hp.intervalIntegral_add_eq_add 0 x (fun a b ↦ hc.intervalIntegrable a b)

/-- One turn adds the oriented action, for every starting angle on the lift. -/
theorem primitive_of_periodic (hc : Continuous f) (hp : Function.Periodic f (2 * π)) :
    ∃ U : ℝ → ℝ, Continuous U ∧ (∀ x, HasDerivAt U (f x) x) ∧
      ∀ x, U (x + 2 * π) = U x + ∫ θ in 0..2 * π, f θ :=
  ⟨angularPrimitive f, angularPrimitive_continuous hc, angularPrimitive_hasDerivAt hc,
    angularPrimitive_step hc hp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : E → E →L[ℝ] ℝ} {γ : ℝ → E} {U F : ℝ → ℝ} {J : ℝ}

theorem actionDensity_periodic (α : E → E →L[ℝ] ℝ) (hp : Function.Periodic γ (2 * π)) :
    Function.Periodic (actionDensity α γ) (2 * π) := by
  intro x
  unfold actionDensity
  rw [hp x, ← deriv_comp_add_const, hp.funext]

theorem actionDensity_continuous (hγ : ContDiff ℝ 1 γ) (hα : ∀ x, ContinuousAt α (γ x)) :
    Continuous (actionDensity α γ) := by
  have h : Continuous (α ∘ γ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hα x).comp hγ.continuous.continuousAt
  exact h.clm_apply hγ.continuous_deriv_one

theorem angularPrimitive_on (hγ : Differentiable ℝ γ) (hc : Continuous (actionDensity α γ))
    (s : Set ℝ) : ActionPrimitiveOn α γ (angularPrimitive (actionDensity α γ)) s :=
  ⟨fun x _ ↦ hγ x, fun x _ ↦ angularPrimitive_hasDerivAt hc x⟩

/-- A reparametrization of a full turn may start at any lifted angle.
The endpoint relation suffices, even for a nonmonotone change of parameter. -/
theorem ActionPrimitiveOn.integral_comp_of_degree_one (hu : ActionPrimitiveOn α γ U univ)
    (hstep : ∀ x, U (x + 2 * π) = U x + J)
    (hF : ∀ x ∈ Icc 0 (2 * π), DifferentiableAt ℝ F x)
    (hdeg : F (2 * π) = F 0 + 2 * π)
    (hi : IntervalIntegrable (actionDensity α (γ ∘ F)) volume 0 (2 * π)) :
    (∫ θ in 0..2 * π, actionDensity α (γ ∘ F) θ) = J := by
  have hv := hu.comp hF (mapsTo_univ _ _)
  have hd : ∀ x ∈ uIcc 0 (2 * π),
      HasDerivAt (U ∘ F) (actionDensity α (γ ∘ F) x) x := by
    rw [uIcc_of_le two_pi_pos.le]
    exact hv.hasDeriv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, Function.comp_apply,
    Function.comp_apply, hdeg, hstep, add_sub_cancel_left]

/-- Transport equal actions to a degree-one lift of the source angle. -/
theorem EqualAngularAction.comp_left (h : EqualAngularAction (actionDensity α γ) f)
    (hγ : Differentiable ℝ γ) (hc : Continuous (actionDensity α γ))
    (hp : Function.Periodic γ (2 * π)) (hF : ContDiff ℝ 1 F)
    (hdeg : F (2 * π) = F 0 + 2 * π) :
    EqualAngularAction (actionDensity α (γ ∘ F)) f := by
  have hd := hF.differentiable one_ne_zero
  have he : actionDensity α (γ ∘ F) =
      fun x ↦ deriv F x * actionDensity α γ (F x) := by
    funext x
    unfold actionDensity
    rw [((hγ (F x)).hasDerivAt.scomp x (hd x).hasDerivAt).deriv, Function.comp_apply,
      map_smul, smul_eq_mul]
  have hi : IntervalIntegrable (actionDensity α (γ ∘ F)) volume 0 (2 * π) := by
    rw [he]
    exact (hF.continuous_deriv_one.mul (hc.comp hF.continuous)).intervalIntegrable _ _
  exact ⟨hi, h.right, ((angularPrimitive_on hγ hc univ).integral_comp_of_degree_one
    (angularPrimitive_step hc (actionDensity_periodic α hp)) (fun x _ ↦ hd x) hdeg hi).trans h.eq⟩

end Primitive

/-! ## The closed form on the cut cylinder -/

/-- A closed pullback `A dθ + B dr` with matching radial coefficients at the cut.
The outer and inner angular densities are prescribed on one turn. -/
def Cylinder (f g : ℝ → ℝ) : Prop :=
  ∃ A B : Param → ℝ,
    ContinuousOn A (Icc (0, 0) (2 * π, 1)) ∧
    ContinuousOn B (Icc (0, 0) (2 * π, 1)) ∧
    (∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, DifferentiableAt ℝ A p) ∧
    (∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, DifferentiableAt ℝ B p) ∧
    (∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, fderiv ℝ A p (0, 1) = fderiv ℝ B p (1, 0)) ∧
    (∀ r ∈ Ioo 0 1, B (2 * π, r) = B (0, r)) ∧
    EqOn (fun θ ↦ A (θ, 1)) f (Ioo 0 (2 * π)) ∧
    EqOn (fun θ ↦ A (θ, 0)) g (Ioo 0 (2 * π))

variable {f g w : ℝ → ℝ}

theorem Cylinder.equal (h : Cylinder f g) : EqualAngularAction f g := by
  obtain ⟨A, B, ha, hb, hda, hdb, hclosed, hcut, hf, hg⟩ := h
  exact (EqualAngularAction.of_cylinder ha hb hda hdb hclosed hcut).congr hf hg

/-- The two local sections have equal action when their cylinders start
on the same oriented orbit. -/
theorem Cylinder.equal_of_common (hu : Cylinder f w) (hs : Cylinder g w) :
    EqualAngularAction f g :=
  EqualAngularAction.of_common hu.equal hs.equal

/-- A positively oriented orbit gives a positive common increment.
The cylinder already supplies integrability. -/
theorem Cylinder.orbit_pos (h : Cylinder f w) (hpos : ∀ θ ∈ Ioo 0 (2 * π), 0 < w θ) :
    0 < ∫ θ in 0..2 * π, w θ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on h.equal.right hpos two_pi_pos

/-- The primitive on the local circle gains the orbit action on each turn. -/
theorem Cylinder.step (h : Cylinder f w) (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (x : ℝ) : angularPrimitive f (x + 2 * π) =
      angularPrimitive f x + ∫ θ in 0..2 * π, w θ := by
  rw [angularPrimitive_step hc hp, h.equal.eq]

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : E → E →L[ℝ] ℝ} {γ : ℝ → E} {F : ℝ → ℝ}

/-- On either local circle, the same primitive works on all lifted subarcs.
Its increment is expressed using just the orbit density. -/
theorem Cylinder.action_primitive (h : Cylinder (actionDensity α γ) w)
    (hγ : Differentiable ℝ γ) (hc : Continuous (actionDensity α γ))
    (hp : Function.Periodic γ (2 * π)) :
    ∃ U : ℝ → ℝ, Continuous U ∧ (∀ x, U (x + 2 * π) = U x + ∫ θ in 0..2 * π, w θ) ∧
      ∀ s, ActionPrimitiveOn α γ U s :=
  ⟨_, angularPrimitive_continuous hc, h.step hc (actionDensity_periodic α hp),
    angularPrimitive_on hγ hc⟩

/-- Compare the source written in a degree-one angle with the other local
circle in its original angle. No assumption on the sign of the derivative
of the angle change is needed. -/
theorem Cylinder.equal_comp_of_common (hu : Cylinder (actionDensity α γ) w) (hs : Cylinder g w)
    (hγ : Differentiable ℝ γ) (hc : Continuous (actionDensity α γ))
    (hp : Function.Periodic γ (2 * π)) (hF : ContDiff ℝ 1 F)
    (hdeg : ∀ x, F (x + 2 * π) = F x + 2 * π) :
    EqualAngularAction (actionDensity α (γ ∘ F)) g :=
  (hu.equal_of_common hs).comp_left hγ hc hp hF (by simpa only [zero_add] using hdeg 0)

end Circles

/-! ## Pullback from a characteristic surface -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : E → E →L[ℝ] ℝ} {χ : Param → E} {p : Param}

/-- Evaluate the pulled-back one-form on a constant parameter vector. -/
def cylinderCoeff (α : E → E →L[ℝ] ℝ) (χ : Param → E) (v p : Param) : ℝ :=
  α (χ p) (fderiv ℝ χ p v)

/-- The normalization of a tangent Reeb vector ensures it is nonzero.
The kernel condition is needed only against chart tangents. -/
theorem CharacteristicAt.of_reeb {R : E} (hn : α (χ p) R = 1)
    (ht : R ∈ range (fderiv ℝ χ p))
    (hk : ∀ v : Param, fderiv ℝ α (χ p) R (fderiv ℝ χ p v) =
      fderiv ℝ α (χ p) (fderiv ℝ χ p v) R) : CharacteristicAt α χ p := by
  obtain ⟨u, rfl⟩ := ht
  refine ⟨u, ?_, hk⟩
  intro he
  rw [he, map_zero] at hn
  exact zero_ne_one hn

/-- On a two-dimensional domain one nonzero kernel direction forces
the entire alternating form to vanish. -/
theorem CharacteristicAt.vanishes (h : CharacteristicAt α χ p) :
    fderiv ℝ α (χ p) (fderiv ℝ χ p (0, 1)) (fderiv ℝ χ p (1, 0)) =
    fderiv ℝ α (χ p) (fderiv ℝ χ p (1, 0)) (fderiv ℝ χ p (0, 1)) := by
  obtain ⟨⟨a, b⟩, hn, hk⟩ := h
  have hab : ((a, b) : Param) = a • ((1, 0) : Param) + b • ((0, 1) : Param) := by
    ext <;> simp
  simp only [hab, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hk
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha ↦ hn (by rw [ha, hb]; exact map_zero (fderiv ℝ χ p))
    exact (mul_left_cancel₀ ha (add_right_cancel (hk (0, 1)))).symm
  · exact mul_left_cancel₀ hb (add_left_cancel (hk (1, 0)))

theorem cylinderCoeff_differentiableAt (hχ : ContDiffAt ℝ 2 χ p)
    (hα : DifferentiableAt ℝ α (χ p)) (v : Param) :
    DifferentiableAt ℝ (cylinderCoeff α χ v) p := by
  have hd := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  exact (hα.comp p (hχ.differentiableAt (by norm_num))).clm_apply
    (hd.clm_apply (differentiableAt_const v))

/-- The two terms come from varying the chart tangent and the base point. -/
theorem cylinderCoeff_fderiv (hχ : ContDiffAt ℝ 2 χ p)
    (hα : DifferentiableAt ℝ α (χ p)) (v u : Param) :
    fderiv ℝ (cylinderCoeff α χ v) p u =
      α (χ p) (fderiv ℝ (fderiv ℝ χ) p u v) +
      fderiv ℝ α (χ p) (fderiv ℝ χ p u) (fderiv ℝ χ p v) := by
  have hc := hχ.differentiableAt (by norm_num)
  have hd := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change fderiv ℝ (fun q ↦ (α ∘ χ) q (fderiv ℝ χ q v)) p u = _
  rw [fderiv_clm_apply (hα.comp p hc) (hd.clm_apply (differentiableAt_const v)),
    fderiv_comp p hα hc, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- Mixed derivatives of the chart cancel, leaving only `dα` on its tangents. -/
theorem CharacteristicAt.closed (h : CharacteristicAt α χ p) (hχ : ContDiffAt ℝ 2 χ p)
    (hα : DifferentiableAt ℝ α (χ p)) :
    fderiv ℝ (cylinderCoeff α χ (1, 0)) p (0, 1) =
    fderiv ℝ (cylinderCoeff α χ (0, 1)) p (1, 0) := by
  rw [cylinderCoeff_fderiv hχ hα, cylinderCoeff_fderiv hχ hα,
    hχ.isSymmSndFDerivAt (by simp) (0, 1) (1, 0), h.vanishes]

/-- Matching chart values on the cut give matching radial derivatives,
including at the two endpoints by one-sided uniqueness. -/
theorem cylinderCoeff_cut (α : E → E →L[ℝ] ℝ)
    (hcut : ∀ r ∈ Icc 0 1, χ (2 * π, r) = χ (0, r)) {r : ℝ} (hr : r ∈ Icc 0 1)
    (h₁ : DifferentiableAt ℝ χ (2 * π, r)) (h₀ : DifferentiableAt ℝ χ (0, r)) :
    cylinderCoeff α χ (0, 1) (2 * π, r) = cylinderCoeff α χ (0, 1) (0, r) := by
  have hd (θ : ℝ) (h : DifferentiableAt ℝ χ (θ, r)) :
      HasDerivWithinAt (fun s ↦ χ (θ, s)) (fderiv ℝ χ (θ, r) (0, 1)) (Icc 0 1) r :=
    (h.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r θ).prodMk (hasDerivAt_id' r))).hasDerivWithinAt
  have he := (uniqueDiffOn_Icc_zero_one r hr).eq_deriv _ (hd _ h₁)
    ((hd _ h₀).congr_of_mem hcut hr)
  unfold cylinderCoeff
  rw [he, hcut r hr]

/-- On a slice of constant radius the angular coefficient is the action density. -/
theorem cylinderCoeff_angular (α : E → E →L[ℝ] ℝ) {θ r : ℝ}
    (hχ : DifferentiableAt ℝ χ (θ, r)) :
    cylinderCoeff α χ (1, 0) (θ, r) = actionDensity α (fun t ↦ χ (t, r)) θ := by
  have hd : HasDerivAt (fun t ↦ χ (t, r)) (fderiv ℝ χ (θ, r) (1, 0)) θ :=
    hχ.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ r))
  unfold cylinderCoeff actionDensity
  rw [hd.deriv]

/-- The local cylinder of a characteristic sheet. Only the chart values
need to match at the cut. Tangency is used in the interior alone. -/
theorem Cylinder.of_characteristic
    (hχ : ∀ p ∈ Icc (0, 0) (2 * π, 1), ContDiffAt ℝ 2 χ p)
    (hα : ∀ p ∈ Icc (0, 0) (2 * π, 1), DifferentiableAt ℝ α (χ p))
    (htan : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, CharacteristicAt α χ p)
    (hcut : ∀ r ∈ Icc 0 1, χ (2 * π, r) = χ (0, r)) :
    Cylinder (actionDensity α (fun θ ↦ χ (θ, 1))) (actionDensity α (fun θ ↦ χ (θ, 0))) := by
  have hd (v : Param) (p) (hp : p ∈ Icc (0, 0) (2 * π, 1)) :=
    cylinderCoeff_differentiableAt (hχ p hp) (hα p hp) v
  have hc (v : Param) : ContinuousOn (cylinderCoeff α χ v) (Icc (0, 0) (2 * π, 1)) :=
    fun p hp ↦ (hd v p hp).continuousAt.continuousWithinAt
  have hsub : Ioo 0 (2 * π) ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc (0, 0) (2 * π, 1) :=
    fun _ hp ↦ ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩
  have hdiff (p) (hp : p ∈ Icc (0, 0) (2 * π, 1)) :=
    (hχ p hp).differentiableAt (by norm_num)
  refine ⟨_, _, hc (1, 0), hc (0, 1), fun p hp ↦ hd _ p (hsub hp),
    fun p hp ↦ hd _ p (hsub hp),
    fun p hp ↦ (htan p hp).closed (hχ p (hsub hp)) (hα p (hsub hp)), ?_, ?_, ?_⟩
  · intro r hr'
    have hr := Ioo_subset_Icc_self hr'
    exact cylinderCoeff_cut α hcut hr
      (hdiff _ ⟨⟨two_pi_pos.le, hr.1⟩, ⟨le_rfl, hr.2⟩⟩)
      (hdiff _ ⟨⟨le_rfl, hr.1⟩, ⟨two_pi_pos.le, hr.2⟩⟩)
  · intro θ hθ
    exact cylinderCoeff_angular α (hdiff _ ⟨⟨hθ.1.le, zero_le_one⟩, ⟨hθ.2.le, le_rfl⟩⟩)
  · intro θ hθ
    exact cylinderCoeff_angular α (hdiff _ ⟨⟨hθ.1.le, le_rfl⟩, ⟨hθ.2.le, zero_le_one⟩⟩)

end Chart

end Neck
