-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Section

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-! Interchanging the primaries acts by central reflection on phase space. -/

theorem radius_reflect (c : ℝ) (q : ℝ × ℝ) : radius c (-q) = radius (-c) q := by
  simp only [radius, Prod.fst_neg, Prod.snd_neg, neg_sq]
  rw [show -q.1 - c = -(q.1 - -c) by ring, neg_sq]

theorem Regular_reflect (m : ℝ) (x : Phase) : Regular (1 - m) (-x) ↔ Regular m x := by
  simp only [Regular, Prod.fst_neg, radius_reflect, neg_neg, sub_sub_cancel, and_comm]

theorem H_reflect (m : ℝ) (x : Phase) : H (1 - m) (-x) = H m x := by
  simp only [H, Prod.fst_neg, Prod.snd_neg, radius_reflect, neg_neg, sub_sub_cancel,
    neg_sq, neg_mul_neg]
  exact sub_right_comm _ _ _

theorem field_reflect (m : ℝ) (x : Phase) : field (1 - m) (-x) = -field m x := by
  ext <;> simp only [field, Prod.fst_neg, Prod.snd_neg, radius_reflect, neg_neg,
    sub_sub_cancel] <;> ring

theorem Critical.reflect {m E : ℝ} (h : Critical m E) : Critical (1 - m) E := by
  obtain ⟨x, hr, hf, he⟩ := h
  exact ⟨-x, (Regular_reflect m x).2 hr, by rw [field_reflect, hf, neg_zero],
    (H_reflect m x).trans he⟩

theorem Critical_reflect (m E : ℝ) : Critical (1 - m) E ↔ Critical m E := by
  exact ⟨fun h => by simpa only [sub_sub_cancel] using h.reflect, Critical.reflect⟩

theorem NeckLevels.reflect {m E₁ E₂ : ℝ} (h : NeckLevels m E₁ E₂) :
    NeckLevels (1 - m) E₁ E₂ := by
  obtain ⟨⟨x, hr, hf, hy, hx, he⟩, hlt, hc, hmin⟩ := h
  refine ⟨⟨-x, (Regular_reflect m x).2 hr, by rw [field_reflect, hf, neg_zero],
    ?_, ?_, (H_reflect m x).trans he⟩, hlt, hc.reflect,
    fun e hcrit => hmin e ((Critical_reflect m e).1 hcrit)⟩
  · simp only [Prod.fst_neg, Prod.snd_neg, hy, neg_zero]
  · rw [Prod.fst_neg, Prod.fst_neg, sub_sub_cancel]
    exact ⟨neg_lt_neg hx.2, neg_lt.mp hx.1⟩

/-- The horizontal force at rest on the open segment between the primaries. -/
def innerCollinearForce (m x : ℝ) : ℝ :=
  x - (1 - m) / (x + m)^2 + m / (1 - m - x)^2

theorem strictMonoOn_innerCollinearForce {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (innerCollinearForce m) (Ioo (-m) (1 - m)) := by
  intro x hx y hy hxy
  have ha : 0 < x + m := by linarith only [hx.1]
  have hb : 0 < 1 - m - y := sub_pos.mpr hy.2
  have hleft : (1 - m) / (y + m)^2 ≤ (1 - m) / (x + m)^2 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hm.2.le) (pow_pos ha 2)
      (pow_le_pow_left₀ ha.le (add_le_add hxy.le le_rfl) 2)
  have hright : m / (1 - m - x)^2 ≤ m / (1 - m - y)^2 :=
    div_le_div_of_nonneg_left hm.1.le (pow_pos hb 2)
      (pow_le_pow_left₀ hb.le (sub_le_sub le_rfl hxy.le) 2)
  unfold innerCollinearForce
  linarith only [hxy, hleft, hright]

private theorem inner_equilibrium {m : ℝ} {z : Phase}
    (hf : field m z = 0) (hy : z.1.2 = 0) (hx : z.1.1 ∈ Ioo (-m) (1 - m)) :
    z = ((z.1.1, 0), (0, z.1.1)) ∧ innerCollinearForce m z.1.1 = 0 := by
  rcases z with ⟨⟨x, y⟩, p, q⟩
  change y = 0 at hy
  subst y
  change x ∈ Ioo (-m) (1 - m) at hx
  simp only [field, Prod.mk_eq_zero, add_zero] at hf
  obtain ⟨⟨rfl, hq⟩, he, _⟩ := hf
  have hqx : q = x := sub_eq_zero.mp hq
  subst q
  refine ⟨rfl, ?_⟩
  have ha : 0 < x + m := by linarith only [hx.1]
  have hb : 0 < 1 - m - x := sub_pos.mpr hx.2
  have cancel (a r : ℝ) (hr : 0 < r) : a / r^3 * r = a / r^2 := by
    rw [pow_succ, ← div_div, div_mul_cancel₀ _ hr.ne']
  simp only [radius, sub_neg_eq_add, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_pos ha, abs_of_neg (sub_neg.mpr hx.2), neg_sub] at he
  rw [← neg_sub (1 - m) x, mul_neg, sub_neg_eq_add, cancel _ _ ha, cancel _ _ hb] at he
  exact he

/-- A collinear equilibrium between the primaries is unique in phase space. -/
theorem inner_equilibrium_unique {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {x y : Phase}
    (hfx : field m x = 0) (hx₀ : x.1.2 = 0) (hx : x.1.1 ∈ Ioo (-m) (1 - m))
    (hfy : field m y = 0) (hy₀ : y.1.2 = 0) (hy : y.1.1 ∈ Ioo (-m) (1 - m)) :
    x = y := by
  obtain ⟨hex, hzx⟩ := inner_equilibrium hfx hx₀ hx
  obtain ⟨hey, hzy⟩ := inner_equilibrium hfy hy₀ hy
  have he := (strictMonoOn_innerCollinearForce hm).injOn hx hy (hzx.trans hzy.symm)
  exact hex.trans (by rw [he]; exact hey.symm)

/-- The inner equilibrium fixes the lower level. The upper level is then
the least critical value strictly above it. -/
theorem NeckLevels.unique {m E₁ E₂ F₁ F₂ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (h : NeckLevels m E₁ E₂) (h' : NeckLevels m F₁ F₂) : E₁ = F₁ ∧ E₂ = F₂ := by
  obtain ⟨⟨x, _, hfx, hx₀, hx, he⟩, hlt, hc, hmin⟩ := h
  obtain ⟨⟨y, _, hfy, hy₀, hy, he'⟩, hlt', hc', hmin'⟩ := h'
  have hxy := inner_equilibrium_unique hm hfx hx₀ hx hfy hy₀ hy
  have h₁ : E₁ = F₁ := he.symm.trans ((congrArg (H m) hxy).trans he')
  exact ⟨h₁, le_antisymm (hmin _ hc' (h₁.trans_lt hlt')) (hmin' _ hc (h₁.symm.trans_lt hlt))⟩

theorem gap_reflect {P : Problem}
    (h : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    ∀ m ∈ Ioo (0 : ℝ) 1, P.gap (1 - m) = P.gap m := by
  intro m hm
  have hm' := Ioo.one_sub_mem hm
  obtain ⟨hl, hu⟩ := NeckLevels.unique hm' (h _ hm') (h m hm).reflect
  rw [Problem.gap, Problem.gap, hl, hu]

namespace Sections

variable {X : Type*} [MetricSpace X]

/-- The two annuli use compatible lifted coordinates on the source strip.
Only the forward map is needed to carry a crossing to the target. -/
def Conjugacy (s t : Sections X) : Prop :=
  ∃ Φ : X → X, Continuous Φ ∧
    (∀ u p, Φ (s.flow u p) = t.flow u (Φ p)) ∧
    (∀ x, Φ (s.depart x) = t.depart x) ∧
    (∀ x, Φ (s.arrive x) = t.arrive x) ∧
    s.width ≤ t.width ∧
    ∀ j (p : Param), |p.2| < s.width → Φ (s.chart j p) = t.chart j p

theorem Conjugacy.outTrace {s t : Sections X} (h : s.Conjugacy t) {j : Bool}
    {f : ℝ → Param} {a : ℝ} (ho : s.OutTrace j f a) : t.OutTrace j f a := by
  obtain ⟨Φ, _, hflow, hd, _, hw, hchart⟩ := h
  obtain ⟨x, T, hx, hT, he⟩ := ho
  refine ⟨x, T, hx, hT, ?_⟩
  filter_upwards [he] with u hu
  exact ⟨hu.1.trans_le hw, by rw [← hchart j _ hu.1, hu.2, hflow, hd]⟩

theorem Conjugacy.inTrace {s t : Sections X} (h : s.Conjugacy t) {j : Bool}
    {f : ℝ → Param} {a : ℝ} (hi : s.InTrace j f a) : t.InTrace j f a := by
  obtain ⟨Φ, hΦ, hflow, _, ha, hw, hchart⟩ := h
  obtain ⟨y, T, hy, hT, he⟩ := hi
  refine ⟨fun u => Φ (y u), T, hΦ.continuousAt.comp hy, hT, ?_⟩
  filter_upwards [he] with u hu
  refine ⟨hu.1.trans_le hw, ?_, by rw [← hchart j _ hu.1, hu.2.2, hflow]⟩
  obtain ⟨x, hx⟩ := hu.2.1
  exact ⟨x, (ha x).symm.trans (congrArg Φ hx)⟩

/-- Keeping both coordinate curves preserves their derivatives and wedge. -/
theorem Conjugacy.crossing {s t : Sections X} (h : s.Conjugacy t) (hc : s.Crossing) :
    t.Crossing := by
  obtain ⟨j, f, g, a, ho, hi, he, hf, hg, hw⟩ := hc
  exact ⟨j, f, g, a, h.outTrace ho, h.inTrace hi, he, hf, hg, hw⟩

end Sections
end Neck
