-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Section

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

namespace RadialCollar

variable {φ : Flow ℝ X} {boundary : ℝ → X} (c : RadialCollar φ boundary)

private theorem backward_mem {p : X} {t : ℝ} (ht : t ≤ 0) (h : φ t p ∈ c.B) :
    φ t p ∈ {q ∈ c.B | c.r p ≤ c.r q} := by
  refine ⟨h, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [φ.map_zero']
  have hr := c.shrink _ h (-t) (neg_pos.mpr ht)
  rw [← φ.map_add, neg_add_cancel, φ.map_zero'] at hr
  exact hr.le

/-- A trapped backward orbit would have compact closure in the subannulus
above its initial radius. A backward step at a maximum of the radius on
that closure would strictly increase the maximum. -/
private theorem escape {p : X} (hp : p ∈ c.B) : ∃ t ≤ 0, φ t p ∉ c.B := by
  by_contra! hall
  let A := (fun t => φ t p) '' Iic 0
  have hk := c.compact (c.r p) (c.radial p hp).1
  have hsub : closure A ⊆ {q ∈ c.B | c.r p ≤ c.r q} := by
    apply closure_minimal _ hk.isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact c.backward_mem ht (hall t ht)
  have hB : closure A ⊆ c.B := fun _ h => (hsub h).1
  have hne : (closure A).Nonempty := ⟨p, subset_closure ⟨0, le_rfl, φ.map_zero' p⟩⟩
  obtain ⟨q, hq, hmax⟩ := (hk.of_isClosed_subset isClosed_closure hsub).exists_isMaxOn
    hne (c.cont.mono hB)
  have hstep : MapsTo (φ (-1)) A A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-1 + t, add_nonpos (by norm_num) ht, φ.map_add _ _ _⟩
  have hq' := hstep.closure (φ.continuous_toFun _) hq
  have hlt := c.shrink _ (hB hq') 1 one_pos
  rw [← φ.map_add, add_neg_cancel, φ.map_zero'] at hlt
  exact hlt.not_ge (hmax hq')

/-- Every point of the half-cylinder comes from the outer circle in finite
time. At the first time in the closed subannulus, local continuation would
give an earlier visit unless the point were on the outer level. -/
theorem cross {p : X} (hp : p ∈ c.B) : ∃ t ≤ 0, φ t p ∈ range boundary := by
  let T := (fun t => φ t p) ⁻¹' {q ∈ c.B | c.r p ≤ c.r q}
  have hclosed : IsClosed T := (c.compact _ (c.radial p hp).1).isClosed.preimage
    (φ.continuous continuous_id continuous_const)
  have hzero : 0 ∈ T := by
    change φ 0 p ∈ {q ∈ c.B | c.r p ≤ c.r q}
    rw [φ.map_zero']
    exact ⟨hp, le_rfl⟩
  have hbound : BddBelow T := by
    obtain ⟨a, _, ha⟩ := c.escape hp
    refine ⟨a, fun t ht => le_of_not_gt fun h => ha ?_⟩
    have hin := c.invariant (sub_nonneg.mpr h.le) ht.1
    rwa [← φ.map_add, sub_add_cancel] at hin
  obtain ⟨ht, hmin⟩ := hclosed.isLeast_csInf ⟨0, hzero⟩ hbound
  have hle := hmin hzero
  refine ⟨sInf T, hle, ?_⟩
  rw [c.outer]
  refine ⟨ht.1, (c.radial _ ht.1).2.eq_or_lt.resolve_right fun hlt => ?_⟩
  have hloc : ∀ᶠ u in 𝓝[<] (0 : ℝ), φ u (φ (sInf T) p) ∈ c.B :=
    (c.local_flow _ ht.1 hlt).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hneg⟩ := (hloc.and self_mem_nhdsWithin).exists
  rw [← φ.map_add] at hu
  have hearlier : u + sInf T < sInf T := add_lt_of_neg_left _ hneg
  exact hearlier.not_ge (hmin (c.backward_mem (hearlier.le.trans hle) hu))

/-- In the chosen direction the radial coordinate of every such tail tends
to zero. If it stayed bounded away from zero, a minimum on the closure of
the tail would contradict strict decrease. -/
theorem tendsto_zero {p : X} (hp : ∀ᶠ t in atTop, φ t p ∈ c.B) :
    Tendsto (fun t => c.r (φ t p)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => hp.mono fun t ht => hb.trans (c.radial _ ht).1, ?_⟩
  intro b hb
  obtain ⟨a, ha⟩ := eventually_atTop.1 hp
  suffices h : ∃ t ≥ a, c.r (φ t p) < b by
    obtain ⟨t, ht, hlt⟩ := h
    filter_upwards [eventually_gt_atTop t] with u hu
    have hdec := c.shrink _ (ha t ht) (u - t) (sub_pos.mpr hu)
    rw [← φ.map_add, sub_add_cancel] at hdec
    exact hdec.trans hlt
  by_contra! h
  let A := (fun t => φ t p) '' Ici a
  have hk := c.compact b hb
  have hsub : closure A ⊆ {q ∈ c.B | b ≤ c.r q} := by
    apply closure_minimal _ hk.isClosed
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ha t ht, h t ht⟩
  have hB : closure A ⊆ c.B := fun _ hq => (hsub hq).1
  have hne : (closure A).Nonempty := ⟨φ a p, subset_closure ⟨a, le_rfl, rfl⟩⟩
  obtain ⟨q, hq, hmin⟩ := (hk.of_isClosed_subset isClosed_closure hsub).exists_isMinOn
    hne (c.cont.mono hB)
  have hstep : MapsTo (φ 1) A A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 + t, le_add_of_nonneg_of_le zero_le_one ht, φ.map_add _ _ _⟩
  exact (c.shrink _ (hB hq) 1 one_pos).not_ge (hmin (hstep.closure (φ.continuous_toFun _) hq))

private theorem on_outer (x : ℝ) : boundary x ∈ c.B ∧ c.r (boundary x) = c.R := by
  have h : boundary x ∈ range boundary := mem_range_self x
  rwa [c.outer] at h

private theorem tail_iff (p : X) :
    (∀ᶠ t in atTop, φ t p ∈ c.B) ↔ ∃ x t, φ t (boundary x) = p := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists
    obtain ⟨u, _, x, hx⟩ := c.cross ht
    rw [← φ.map_add] at hx
    exact ⟨x, -(u + t), by rw [hx, ← φ.map_add, neg_add_cancel, φ.map_zero']⟩
  · rintro ⟨x, t, rfl⟩
    filter_upwards [eventually_ge_atTop (-t)] with u hu
    rw [← φ.map_add]
    exact c.invariant (neg_le_iff_add_nonneg.mp hu) (c.on_outer x).1

include c in
/-- No nonzero time carries a point of the outer level to that level. -/
theorem once : ∀ ⦃x y t : ℝ⦄, φ t (boundary x) = boundary y → t = 0 := by
  have never {x y t : ℝ} (ht : 0 < t) (he : φ t (boundary x) = boundary y) : False := by
    have h := c.shrink _ (c.on_outer x).1 t ht
    rw [he, (c.on_outer y).2, (c.on_outer x).2] at h
    exact lt_irrefl _ h
  intro x y t he
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact (never (x := y) (y := x) (neg_pos.mpr ht)
      (by rw [← he, ← φ.map_add, neg_add_cancel, φ.map_zero'])).elim
  · exact ht
  · exact (never ht he).elim

end RadialCollar

/-- In either time direction the designated circle generates the entire
external branch, and two visits to this circle must have the same time. -/
theorem LocalBranch.saturation_once {s : Sections X} {boundary : ℝ → X} {future : Bool}
    {W : Set X} (h : s.LocalBranch boundary future W) :
    s.Saturation boundary = W ∧
      ∀ ⦃x y t : ℝ⦄, s.flow t (boundary x) = boundary y → t = 0 := by
  obtain ⟨c, rfl⟩ := h
  cases future
  · change RadialCollar s.flow.reverse boundary at c
    constructor
    · ext p
      change (∃ x t, s.flow t (boundary x) = p) ↔ ∀ᶠ t in atBot, s.flow t p ∈ c.B
      rw [← map_neg_atTop, eventually_map]
      refine Iff.trans ?_ (c.tail_iff p).symm
      constructor
      · rintro ⟨x, t, ht⟩
        exact ⟨x, -t, by simpa using ht⟩
      · rintro ⟨x, t, ht⟩
        exact ⟨x, -t, ht⟩
    · intro x y t he
      exact neg_eq_zero.mp (c.once (x := x) (y := y) (t := -t) (by simpa using he))
  · exact ⟨Set.ext fun p => (c.tail_iff p).symm, c.once⟩

end Sections
end Neck
