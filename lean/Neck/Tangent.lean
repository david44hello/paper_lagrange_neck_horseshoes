-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Section
public import Neck.Persistence
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-! Local charts for individual visits to an annulus. The lifted variables
include the time of the visit. Only points near that lift have to lie on
the same branch, even if other branches accumulate in the annulus. -/

private theorem exists_complementary_coord {D : Param →L[ℝ] ℝ} (hD : D ≠ 0) :
    ∃ U : Param →L[ℝ] ℝ, (D.prod U).IsInvertible := by
  suffices ∃ U : Param →L[ℝ] ℝ, ∀ x, D x = 0 → U x = 0 → x = 0 by
    obtain ⟨U, hU⟩ := this
    have hk : (D.prod U).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      exact hU x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    exact ⟨U, ContinuousLinearEquiv.ofBijective (D.prod U) hk
      (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk), rfl⟩
  have expand (x : Param) : D x = x.1 * D (1, 0) + x.2 * D (0, 1) := by
    calc
      D x = D (x.1 • ((1, 0) : Param) + x.2 • ((0, 1) : Param)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  by_cases h : D (1, 0) = 0
  · have h' : D (0, 1) ≠ 0 := by
      intro he
      apply hD
      apply ContinuousLinearMap.ext
      intro x
      simp [expand x, h, he]
    refine ⟨.fst ℝ ℝ ℝ, fun x hx hx₁ => ?_⟩
    change x.1 = 0 at hx₁
    rw [expand, h, mul_zero, zero_add] at hx
    exact Prod.ext hx₁ ((mul_eq_zero.mp hx).resolve_right h')
  · refine ⟨.snd ℝ ℝ ℝ, fun x hx hx₂ => ?_⟩
    change x.2 = 0 at hx₂
    rw [expand, hx₂, zero_mul, add_zero] at hx
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_right h) hx₂

/-- A spatially regular level has a joint C¹ parametrization. At the base
parameter its coordinate recovers every nearby point of the level. -/
theorem exists_level_chart {F : Param × Param → ℝ} {p z : Param}
    (hF : ContDiffAt ℝ 1 F (p, z))
    (hD : fderiv ℝ (fun x => F (p, x)) z ≠ 0) :
    ∃ (G : Param × ℝ → Param) (u : Param → ℝ),
      G (p, 0) = z ∧ ContDiffAt ℝ 1 G (p, 0) ∧ u z = 0 ∧ DifferentiableAt ℝ u z ∧
      (∀ᶠ x in 𝓝 z, F (p, x) = F (p, z) → G (p, u x) = x) ∧
      ∀ᶠ b in 𝓝 (p, (0 : ℝ)), F (b.1, G b) = F (p, z) ∧ u (G b) = b.2 := by
  obtain ⟨U, hU⟩ := exists_complementary_coord hD
  -- Prescribe the level and one free coordinate, centered at the visit.
  let H : (Param × ℝ) × Param → Param := fun v => (F (v.1.1, v.2), U v.2 - v.1.2)
  have hH : ContDiffAt ℝ 1 H ((p, 0), z) :=
    (hF.fun_comp ((p, 0), z) (f := fun v => (v.1.1, v.2)) (by fun_prop)).prodMk
      (by fun_prop)
  have hi : (fderiv ℝ H ((p, 0), z) ∘L .inr ℝ (Param × ℝ) Param).IsInvertible := by
    have hd : DifferentiableAt ℝ (fun x => F (p, x)) z :=
      (hF.differentiableAt one_ne_zero).comp z (hasFDerivAt_prodMk_right p z).differentiableAt
    have hs : HasFDerivAt (fun x => H ((p, 0), x))
        ((fderiv ℝ (fun x => F (p, x)) z).prod U) z := by
      simpa only [H, sub_zero] using hd.hasFDerivAt.prodMk U.hasFDerivAt
    rw [← fderiv_vertical (hH.differentiableAt one_ne_zero), hs.fderiv]
    exact hU
  let u := fun x => U x - U z
  have hu : u z = 0 := sub_self _
  have du : DifferentiableAt ℝ u z := U.differentiableAt.sub_const _
  refine ⟨hH.implicitFunction one_ne_zero hi, u, hH.implicitFunction_apply_self one_ne_zero hi,
    hH.contDiffAt_implicitFunction one_ne_zero hi, hu, du, ?_, ?_⟩
  · have ht : Tendsto (fun x => ((p, u x), x)) (𝓝 z) (𝓝 ((p, 0), z)) := by
      rw [← hu]
      exact ((continuousAt_const.prodMk du.continuousAt).prodMk continuousAt_id).tendsto
    filter_upwards [ht.eventually (hH.eventually_apply_eq_iff_implicitFunction one_ne_zero hi)]
      with x hx he
    exact hx.mp (Prod.ext he (by simp [H, u]))
  · filter_upwards [hH.eventually_apply_implicitFunction one_ne_zero hi] with b hb
    refine ⟨congrArg Prod.fst hb, ?_⟩
    have h := congrArg Prod.snd hb
    simp only [H, sub_zero] at h
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

variable {Y : Type*} [TopologicalSpace Y]

/-- A coordinate on one sheet at a fixed parameter. The inverse identity
is local in both the annulus point and the lift. -/
def TraceCoord (A : Param → Y → Prop) (z : Param) (w : Y) (g : ℝ → Param) : Prop :=
  ∃ u : Param → ℝ, u z = 0 ∧ DifferentiableAt ℝ u z ∧
    (∀ᶠ v in 𝓝 (z, w), A v.1 v.2 → g (u v.1) = v.1) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), u (g t) = t

variable {R : Param → Param → Y → Prop} {p z : Param} {w : Y} {G : Param → ℝ → Param}

private theorem exists_coord_of_level {A : Param → Y → Prop} {F : Param × Param → ℝ}
    (hv : A z w) (hF : ContDiffAt ℝ 1 F (p, z))
    (hD : fderiv ℝ (fun x => F (p, x)) z ≠ 0)
    (hzero : ∀ᶠ v in 𝓝 (z, w), A v.1 v.2 → F (p, v.1) = 0) :
    ∃ g : Param × ℝ → Param, g (p, 0) = z ∧ ContDiffAt ℝ 1 g (p, 0) ∧
      TraceCoord A z w (fun t => g (p, t)) ∧ ∀ᶠ b in 𝓝 (p, (0 : ℝ)), F (b.1, g b) = 0 := by
  have hz := hzero.self_of_nhds hv
  obtain ⟨g, u, hg, hg', hu, hu', hcover, harc⟩ := exists_level_chart hF hD
  refine ⟨g, hg, hg', ⟨u, hu, hu', ?_, ?_⟩, harc.mono fun _ hb => hb.1.trans hz⟩
  · filter_upwards [hzero, (continuousAt_fst (p := (z, w))).eventually hcover] with v h₁ h₂ hr
    exact h₂ ((h₁ hr).trans hz.symm)
  · have ht : ContinuousAt (fun t : ℝ => (p, t)) 0 := by fun_prop
    exact (ht.eventually harc).mono fun _ hb => hb.2

/-- The incidence relation along a germ with a continuous choice of lift. -/
def LiftedTrace (A : Param → Y → Prop) (f : ℝ → Param) (a : ℝ) : Prop :=
  ∃ l : ℝ → Y, ContinuousAt l a ∧ ∀ᶠ t in 𝓝 a, A (f t) (l t)

/-- Differentiability of the trace in the annulus suffices for a
differentiable change of parameter. The lift need only be continuous. -/
theorem TraceCoord.reparam {A : Param → Y → Prop} {f g : ℝ → Param} {a : ℝ} {l : ℝ → Y}
    (h : TraceCoord A (f a) (l a) g) (hf : DifferentiableAt ℝ f a)
    (hl : ContinuousAt l a) (hr : ∀ᶠ t in 𝓝 a, A (f t) (l t)) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ DifferentiableAt ℝ u a ∧ f =ᶠ[𝓝 a] g ∘ u := by
  obtain ⟨u, hu, du, hcover, _⟩ := h
  refine ⟨u ∘ f, hu, du.comp a hf, ?_⟩
  filter_upwards [(hf.continuousAt.prodMk hl).eventually hcover, hr] with t ht ht'
  exact (ht ht').symm

namespace Sections

/-- The two speeds multiply the wedge. Neither speed has to be nonzero. -/
theorem wedge_reparam {f g F G : ℝ → Param} {a b : ℝ} {u v : ℝ → ℝ}
    (hF : DifferentiableAt ℝ F b) (hG : DifferentiableAt ℝ G b)
    (hu : u a = b) (du : DifferentiableAt ℝ u a) (hf : f =ᶠ[𝓝 a] F ∘ u)
    (hv : v a = b) (dv : DifferentiableAt ℝ v a) (hg : g =ᶠ[𝓝 a] G ∘ v) :
    Wedge f g a = deriv u a * deriv v a * Wedge F G b := by
  have coord {c C : ℝ → Param} {r : ℝ → ℝ} (hr : r a = b)
      (dr : DifferentiableAt ℝ r a) (hc : c =ᶠ[𝓝 a] C ∘ r)
      (π : Param → ℝ) (hd : DifferentiableAt ℝ (fun t => π (C t)) b) :
      deriv (fun t => π (c t)) a = deriv (fun t => π (C t)) b * deriv r a :=
    ((hd.hasDerivAt.comp_of_eq a dr.hasDerivAt hr.symm).congr_of_eventuallyEq
      (hc.fun_comp π)).deriv
  rw [Wedge, Wedge, coord hu du hf Prod.fst hF.fst, coord hu du hf Prod.snd hF.snd,
    coord hv dv hg Prod.fst hG.fst, coord hv dv hg Prod.snd hG.snd]
  ring

variable {X : Type*} [MetricSpace X]

theorem outTrace_iff_liftedTrace {s : Sections X} {j : Bool} {f : ℝ → Param} {a : ℝ} :
    s.OutTrace j f a ↔ LiftedTrace (s.OutVisit j) f a := by
  constructor
  · rintro ⟨x, T, hx, hT, h⟩
    exact ⟨fun t => (x t, T t), hx.prodMk hT, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨fun t => (l t).1, fun t => (l t).2, hl.fst, hl.snd, h⟩

theorem inTrace_iff_liftedTrace {s : Sections X} {j : Bool} {f : ℝ → Param} {a : ℝ} :
    s.InTrace j f a ↔ LiftedTrace (s.InVisit j) f a := by
  constructor
  · rintro ⟨y, T, hy, hT, h⟩
    exact ⟨fun t => (y t, T t), hy.prodMk hT, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨fun t => (l t).1, fun t => (l t).2, hl.fst, hl.snd, h⟩

/-- The no-return condition on the arrival circle identifies both entries
of the stable lift. No choice of a real angle on that circle is needed. -/
theorem InVisit.unique {s : Sections X} {j : Bool} {z : Param} {v w : X × ℝ}
    (h : s.InVisit j z v) (h' : s.InVisit j z w)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.arrive x) = s.arrive y → t = 0) : v = w := by
  have he : s.flow (v.2 - w.2) v.1 = w.1 := by
    rw [sub_eq_neg_add, s.flow.map_add, ← h.2.2, h'.2.2, ← s.flow.map_add,
      neg_add_cancel, s.flow.map_zero']
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨y, hy⟩ := h'.2.1
  have ht : v.2 - w.2 = 0 := once (x := x) (y := y) (by rwa [hx, hy])
  rw [ht, s.flow.map_zero'] at he
  exact Prod.ext he (sub_eq_zero.mp ht)

/-- The same intrinsic chart accommodates the two incoming germs, even
when their common image point has no neighborhood excluding other visits. -/
theorem stableTangent_of_coords {s : Sections X}
    (hi : ∀ j z w, s.InVisit j z w →
      ∃ g, DifferentiableAt ℝ g 0 ∧ TraceCoord (s.InVisit j) z w g)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.arrive x) = s.arrive y → t = 0) :
    s.StableTangent := by
  intro j f g a hf hg he df dg
  obtain ⟨l, hl, hf⟩ := inTrace_iff_liftedTrace.mp hf
  obtain ⟨k, hk, hg⟩ := inTrace_iff_liftedTrace.mp hg
  have hw : l a = k a := hf.self_of_nhds.unique (he.symm ▸ hg.self_of_nhds) once
  obtain ⟨G, dG, hG⟩ := hi j _ _ hf.self_of_nhds
  have hG' : TraceCoord (s.InVisit j) (g a) (k a) G := by rwa [← he, ← hw]
  obtain ⟨u, hu, du, hfu⟩ := hG.reparam df hl hf
  obtain ⟨v, hv, dv, hgv⟩ := hG'.reparam dg hk hg
  rw [wedge_reparam dG dG hu du hfu hv dv hgv]
  simp [Wedge, mul_comm]

/-- At a fixed section it suffices that each lifted visit is locally
contained in a regular level. No continuation or converse is required. -/
def InLevels (s : Sections X) : Prop :=
  ∀ j z w, s.InVisit j z w → ∃ F : Param → ℝ,
    ContDiffAt ℝ 1 F z ∧ fderiv ℝ F z ≠ 0 ∧
    ∀ᶠ v in 𝓝 (z, w), s.InVisit j v.1 v.2 → F v.1 = 0

theorem stableTangent_of_levels {s : Sections X} (hi : s.InLevels)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.arrive x) = s.arrive y → t = 0) :
    s.StableTangent := by
  refine stableTangent_of_coords ?_ once
  intro j z w hv
  obtain ⟨F, hF, hD, hzero⟩ := hi j z w hv
  have hd : ContDiffAt ℝ 1 (F ∘ Prod.snd) ((0 : Param), z) :=
    hF.comp (0, z) contDiffAt_snd
  obtain ⟨g, _, hg, hc, _⟩ := exists_coord_of_level hv hd hD hzero
  exact ⟨fun t => g (0, t), (hg.differentiableAt one_ne_zero).comp 0
    (hasFDerivAt_prodMk_right (0 : Param) (0 : ℝ)).differentiableAt, hc⟩

variable {s : Param → Sections X}

end Sections
end Neck
