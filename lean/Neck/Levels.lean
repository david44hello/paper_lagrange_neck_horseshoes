-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Mirror
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-! The critical levels of the rotating Hamiltonian. Measure distance `r` from
the right primary, in direction `s = -1` for the inner point and `s = 1` for
the right outer point. Reflection gives the remaining collinear point. -/

namespace Collinear

variable {s m r : ℝ}

private theorem left_pos (hs : s = -1 ∨ s = 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < 1 + s * r := by
  rcases hs with rfl | rfl <;> linarith only [hr.1, hr.2]

/-- Clearing the denominators gives a continuous function through both
endpoints, with opposite signs at zero and one in either direction. -/
private theorem exists_root (hs : s = -1 ∨ s = 1) (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, force s m r = 0 := by
  let f (t : ℝ) := (t + s * (1 - m)) * (1 + s * t)^2 * t^2 -
    s * (1 - m) * t^2 - m * (1 + s * t)^2
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using hm.1
  have h₁ : 0 < f 1 := by
    unfold f
    rcases hs with rfl | rfl <;> linarith only [hm.2]
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (f 0) (f 1) from ⟨h₀, h₁⟩)
  have ha := left_pos hs ht
  refine ⟨t, ht, ?_⟩
  have he : force s m t * ((1 + s * t)^2 * t^2) = f t := by
    unfold force f
    rw [sub_mul, sub_mul, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),
      mul_comm ((1 + s * t)^2) (t^2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht.1.ne')]
  exact (mul_eq_zero.mp (he.trans h)).resolve_right
    (mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ ht.1.ne'))

private theorem force_deriv_pos (hm : m ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (ha : 0 < 1 + s * r) : 0 < deriv (force s m) r := by
  have h := ((hasDerivAt_id' r).add_const (s * (1 - m)) |>.sub
    ((hasDerivAt_const r (s * (1 - m))).fun_div
      ((((hasDerivAt_id' r).const_mul s).const_add 1).fun_pow 2)
      (pow_ne_zero 2 ha.ne'))).sub
    ((hasDerivAt_const r m).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne'))
  have hd : deriv (force s m) r =
      1 + 2 * s^2 * (1 - m) / (1 + s * r)^3 + 2 * m / r^3 := by
    refine h.deriv.trans ?_
    norm_num
    field_simp
    ring
  rw [hd]
  have hm₀ := hm.1
  have hm₁ := sub_pos.mpr hm.2
  positivity

private theorem force_strictMonoOn (hm : m ∈ Ioo (0 : ℝ) 1)
    {D : Set ℝ} (hc : Convex ℝ D) (hp : ∀ t ∈ D, 0 < t ∧ 0 < 1 + s * t) :
    StrictMonoOn (force s m) D := by
  have hd (t : ℝ) (ht : t ∈ D) := force_deriv_pos hm (hp t ht).1 (hp t ht).2
  exact strictMonoOn_of_deriv_pos hc
    (fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht).ne').continuousAt.continuousWithinAt)
    (fun t ht => hd t (interior_subset ht))

theorem distance_spec (hs : s = -1 ∨ s = 1) (hm : m ∈ Ioo (0 : ℝ) 1) :
    distance s m ∈ Ioo (0 : ℝ) 1 ∧ force s m (distance s m) = 0 := by
  have h := exists_root hs hm
  rw [distance, dite_eq_left h]
  exact h.choose_spec

/-- Strict monotonicity identifies each local implicit branch with the
chosen root throughout a neighborhood of the base mass. -/
theorem analyticOnNhd_distance (hs : s = -1 ∨ s = 1) :
    AnalyticOnNhd ℝ (distance s) (Ioo 0 1) := by
  intro m hm
  obtain ⟨hr, hz⟩ := distance_spec hs hm
  have ha := left_pos hs hr
  have hf : AnalyticAt ℝ (fun p : Param => force s p.1 p.2) (m, distance s m) := by
    have hx : AnalyticAt ℝ (fun p : Param => p.1) (m, distance s m) := analyticAt_fst
    have hy : AnalyticAt ℝ (fun p : Param => p.2) (m, distance s m) := analyticAt_snd
    have hu : AnalyticAt ℝ (fun p : Param => s * (1 - p.1)) (m, distance s m) :=
      analyticAt_const.mul (analyticAt_const.sub hx)
    exact ((hy.add hu).sub (hu.div ((analyticAt_const.add (analyticAt_const.mul hy)).pow 2)
      (pow_ne_zero 2 ha.ne'))).sub (hx.div (hy.pow 2) (pow_ne_zero 2 hr.1.ne'))
  obtain ⟨g, hg, he, hzero, _⟩ := hf.exists_analyticAt_eventually_eq_zero_iff hz
    (force_deriv_pos hm hr.1 ha).ne'
  have hgmem : ∀ᶠ t in 𝓝 m, g t ∈ Ioo (0 : ℝ) 1 :=
    hg.continuousAt.eventually (isOpen_Ioo.eventually_mem (he.symm ▸ hr))
  apply hg.congr
  filter_upwards [isOpen_Ioo.eventually_mem hm, hgmem, hzero] with t ht hgt hzt
  have hmono := force_strictMonoOn (s := s) ht (convex_Ioo (0 : ℝ) 1)
    (fun _ hu => ⟨hu.1, left_pos hs hu⟩)
  exact hmono.injOn hgt (distance_spec hs ht).1 (hzt.trans (distance_spec hs ht).2.symm)

private theorem axis_spec (hs : s = -1 ∨ s = 1) (hr : 0 < r) (ha : 0 < 1 + s * r)
    (m : ℝ) :
    Regular m (axis (1 - m + s * r)) ∧
    field m (axis (1 - m + s * r)) = ((0, 0), (s * force s m r, 0)) ∧
    H m (axis (1 - m + s * r)) = potential s m r := by
  have h₁ : radius (-m) (1 - m + s * r, 0) = 1 + s * r := by
    simp only [radius, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [show 1 - m + s * r - -m = 1 + s * r by ring, abs_of_pos ha]
  have h₂ : radius (1 - m) (1 - m + s * r, 0) = r := by
    simp only [radius, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      add_sub_cancel_left, abs_mul, abs_of_pos hr]
    rcases hs with rfl | rfl <;> simp
  simp only [Regular, H, field, axis, h₁, h₂, add_zero, sub_self, mul_zero, neg_zero,
    Prod.mk.injEq, true_and, and_true, ha, hr]
  constructor
  · rw [show 1 - m + s * r + m = 1 + s * r by ring, add_sub_cancel_left]
    have cancel (b t : ℝ) (ht : 0 < t) : b / t^3 * t = b / t^2 := by
      rw [pow_succ, ← div_div, div_mul_cancel₀ _ ht.ne']
    rw [cancel _ _ ha, mul_left_comm (m / r^3) s r, cancel _ _ hr]
    unfold force
    rcases hs with rfl | rfl <;> ring
  · unfold potential
    ring

theorem point_spec (hs : s = -1 ∨ s = 1) (hm : m ∈ Ioo (0 : ℝ) 1) :
    Regular m (point s m) ∧ field m (point s m) = 0 ∧ H m (point s m) = level s m := by
  obtain ⟨hr, hz⟩ := distance_spec hs hm
  obtain ⟨hreg, hf, hE⟩ := axis_spec hs hr.1 (left_pos hs hr) m
  rw [hz, mul_zero] at hf
  exact ⟨hreg, hf, hE⟩

theorem critical_level (hs : s = -1 ∨ s = 1) (hm : m ∈ Ioo (0 : ℝ) 1) :
    Critical m (level s m) := ⟨point s m, point_spec hs hm⟩

theorem analyticOnNhd_point (hs : s = -1 ∨ s = 1) :
    AnalyticOnNhd ℝ (point s) (Ioo 0 1) := by
  intro m hm
  have hx : AnalyticAt ℝ (fun t => 1 - t + s * distance s t) m :=
    (analyticAt_const.sub analyticAt_id).add (analyticAt_const.mul (analyticOnNhd_distance hs m hm))
  exact (hx.prod analyticAt_const).prod (analyticAt_const.prod hx)

theorem analyticOnNhd_level (hs : s = -1 ∨ s = 1) :
    AnalyticOnNhd ℝ (level s) (Ioo 0 1) := by
  intro m hm
  have hr := (distance_spec hs hm).1
  have hd := analyticOnNhd_distance hs m hm
  have hu : AnalyticAt ℝ (fun t => s * distance s t) m := analyticAt_const.mul hd
  have hv : AnalyticAt ℝ (fun t : ℝ => 1 - t) m := analyticAt_const.sub analyticAt_id
  exact ((((hv.add hu).pow 2).neg.div_const).sub
    (hv.div (analyticAt_const.add hu) (left_pos hs hr).ne')).sub (analyticAt_id.div hd hr.1.ne')

theorem inner_mem (hm : m ∈ Ioo (0 : ℝ) 1) :
    (point (-1) m).1.1 ∈ Ioo (-m) (1 - m) := by
  have hr := (distance_spec (Or.inl rfl) hm).1
  change 1 - m + -1 * distance (-1) m ∈ Ioo (-m) (1 - m)
  constructor <;> linarith only [hr.1, hr.2]

theorem right_unique (hm : m ∈ Ioo (0 : ℝ) 1) {z : Phase}
    (hf : field m z = 0) (hy : z.1.2 = 0) (hx : 1 - m < z.1.1) :
    z = point 1 m := by
  rcases z with ⟨⟨x, y⟩, p, q⟩
  change y = 0 at hy
  change 1 - m < x at hx
  subst y
  have hpq := congrArg Prod.fst hf
  change (p + 0, q - x) = ((0, 0) : ℝ × ℝ) at hpq
  simp only [add_zero, Prod.mk.injEq, sub_eq_zero] at hpq
  obtain ⟨hp, hq⟩ := hpq
  subst p q
  let t := x - (1 - m)
  have ht : 0 < t := sub_pos.mpr hx
  have he : 1 - m + 1 * t = x := by unfold t; ring
  have h := (axis_spec (Or.inr rfl) ht (by linarith only [ht]) m).2.1
  rw [he, one_mul, show field m (axis x) = 0 from hf] at h
  have hz : force 1 m t = 0 := (congrArg (fun z : Phase => z.2.1) h).symm
  have hmono := force_strictMonoOn (s := 1) hm (convex_Ioi (0 : ℝ))
    (fun u hu => ⟨hu, by have : 0 < u := hu; positivity⟩)
  obtain ⟨hr, hrz⟩ := distance_spec (Or.inr rfl) hm
  have htd := hmono.injOn ht hr.1 (hz.trans hrz.symm)
  unfold point
  rw [← htd, he]
  rfl

private theorem reciprocal_tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    a / x - a / x^2 * (y - x) ≤ a / y := by
  rw [← sub_nonneg, show a / y - (a / x - a / x^2 * (y - x)) =
    a * (y - x)^2 / (y * x^2) by field_simp; ring]
  positivity

/-- On the exterior ray, the tangent bounds for the two reciprocals
cancel the linear part of the quadratic term at the equilibrium. -/
theorem right_max (hm : m ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    potential 1 m r ≤ level 1 m := by
  obtain ⟨hd, hf⟩ := distance_spec (Or.inr rfl) hm
  have hd₀ := hd.1
  have ha := reciprocal_tangent (sub_nonneg.mpr hm.2.le)
    (show 0 < 1 + distance 1 m by positivity) (show 0 < 1 + r by positivity)
  have hb := reciprocal_tangent hm.1.le hd₀ hr
  simp only [force, one_mul] at hf
  have hz := congrArg (fun u => u * (r - distance 1 m)) hf
  simp only [level, potential, one_mul]
  linarith only [ha, hb, hz, sq_nonneg (r - distance 1 m)]

/-- At equal distances from the right primary the exterior point has
strictly larger energy than the interior point. -/
theorem reflected_lt (hm : m ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    potential (-1) m r < potential 1 m r := by
  have ha := sub_pos.mpr hm.2
  have hb := sub_pos.mpr hr.2
  have hc := hr.1
  have he : potential 1 m r - potential (-1) m r =
      2 * (1 - m) * r^3 / ((1 - r) * (1 + r)) := by
    simp only [potential, one_mul, neg_one_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [← sub_pos, he]
  positivity

theorem inner_lt_right (hm : m ∈ Ioo (0 : ℝ) 1) : level (-1) m < level 1 m :=
  let hr := (distance_spec (Or.inl rfl) hm).1
  (reflected_lt hm hr).trans_le (right_max hm hr.1)

/-- The equilateral energy is strictly above the outer level. -/
theorem right_lt_equilateral (hm : m ∈ Ioo (0 : ℝ) 1) :
    level 1 m < m * (1 - m) / 2 - 3 / 2 := by
  have hd := (distance_spec (Or.inr rfl) hm).1.1
  have ha := reciprocal_tangent (sub_nonneg.mpr hm.2.le) one_pos
    (show 0 < 1 + distance 1 m by positivity)
  have hb := reciprocal_tangent hm.1.le one_pos hd
  simp only [one_pow, div_one] at ha hb
  simp only [level, potential, one_mul]
  linarith only [ha, hb, mul_pos (sub_pos.mpr hm.2) (pow_pos hd 2),
    mul_nonneg hm.1.le (sq_nonneg (distance 1 m - 1))]

theorem inner_reflect (hm : m ∈ Ioo (0 : ℝ) 1) : level (-1) (1 - m) = level (-1) m := by
  have hm' := Ioo.one_sub_mem hm
  obtain ⟨_, hf, he⟩ := point_spec (Or.inl rfl) hm
  obtain ⟨_, hf', he'⟩ := point_spec (Or.inl rfl) hm'
  have hx := inner_mem hm
  have hpt : point (-1) (1 - m) = -point (-1) m := by
    refine inner_equilibrium_unique hm' hf' rfl (inner_mem hm') ?_ ?_ ?_
    · rw [field_reflect, hf, neg_zero]
    · exact neg_zero
    · rw [Prod.fst_neg, Prod.fst_neg, sub_sub_cancel]
      exact ⟨neg_lt_neg hx.2, neg_lt.mp hx.1⟩
  rw [← he', hpt, H_reflect, he]

end Collinear

/-- Every off-axis equilibrium is equilateral. The two unit radii
determine its Hamiltonian without choosing a sign for the height. -/
theorem equilateral_of_field {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {z : Phase}
    (hr : Regular m z) (hf : field m z = 0) (hy : z.1.2 ≠ 0) :
    radius (-m) z.1 = 1 ∧ radius (1 - m) z.1 = 1 ∧ H m z = m * (1 - m) / 2 - 3 / 2 := by
  rcases z with ⟨⟨x, y⟩, p, q⟩
  change y ≠ 0 at hy
  let a := (1 - m) / radius (-m) (x, y)^3
  let b := m / radius (1 - m) (x, y)^3
  change ((p + y, q - x), (q - a * (x + m) - b * (x - (1 - m)), -p - (a + b) * y)) =
    (0 : Phase) at hf
  simp only [Prod.mk_eq_zero] at hf
  obtain ⟨⟨hp, hq⟩, hfx, hfy⟩ := hf
  replace hp : p = -y := eq_neg_of_add_eq_zero_left hp
  replace hq : q = x := sub_eq_zero.mp hq
  subst p q
  have hab : a + b = 1 := by
    apply mul_right_cancel₀ hy
    linarith only [hfy]
  have hb : b = m := by linear_combination hfx + (x + m) * hab
  have ha : a = 1 - m := by linarith only [hab, hb]
  have unit {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : c / d^3 = c) : d = 1 := by
    apply (pow_eq_one_iff_of_nonneg hd.le (by decide : 3 ≠ 0)).mp
    apply mul_left_cancel₀ hc.ne'
    rw [mul_one, ← (div_eq_iff (pow_ne_zero 3 hd.ne')).mp he]
  have h₁ : radius (-m) (x, y) = 1 := unit (sub_pos.mpr hm.2) hr.1 ha
  have h₂ : radius (1 - m) (x, y) = 1 := unit hm.1 hr.2 hb
  refine ⟨h₁, h₂, ?_⟩
  have sq (c : ℝ) (hc : radius c (x, y) = 1) : (x - c)^2 + y^2 = 1 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (x - c)^2 + y^2)]
    exact (congrArg (· ^ 2) hc).trans (one_pow 2)
  simp only [H, h₁, h₂, div_one]
  linear_combination -(1 - m) / 2 * sq (-m) h₁ - m / 2 * sq (1 - m) h₂

/-- There is exactly one regular equilibrium on the open segment. -/
theorem inner_equilibrium_exists {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃! z : Phase, Regular m z ∧ field m z = 0 ∧ z.1.2 = 0 ∧ z.1.1 ∈ Ioo (-m) (1 - m) := by
  obtain ⟨hr, hf, _⟩ := Collinear.point_spec (Or.inl rfl) hm
  exact ⟨Collinear.point (-1) m, ⟨hr, hf, rfl, Collinear.inner_mem hm⟩,
    fun _ hz => inner_equilibrium_unique hm hz.2.1 hz.2.2.1 hz.2.2.2 hf rfl
      (Collinear.inner_mem hm)⟩

theorem lowerLevel_spec {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃ z, Regular m z ∧ field m z = 0 ∧ z.1.2 = 0 ∧ z.1.1 ∈ Ioo (-m) (1 - m) ∧
      H m z = lowerLevel m := by
  obtain ⟨hr, hf, he⟩ := Collinear.point_spec (Or.inl rfl) hm
  exact ⟨Collinear.point (-1) m, hr, hf, rfl, Collinear.inner_mem hm, he⟩

/-- Exhaustion of the possible critical values, allowing ties. -/
theorem critical_cases {m e : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (h : Critical m e) :
    e = lowerLevel m ∨ e = Collinear.level 1 m ∨ e = Collinear.level 1 (1 - m) ∨
      e = m * (1 - m) / 2 - 3 / 2 := by
  obtain ⟨z, hr, hf, rfl⟩ := h
  by_cases hy : z.1.2 = 0
  · have ne (c : ℝ) (hc : 0 < radius c z.1) : z.1.1 ≠ c := by
      intro hx
      simp [radius, hy, hx] at hc
    rcases (ne (-m) hr.1).lt_or_gt with hl | hl
    · right; right; left
      have hm' := Ioo.one_sub_mem hm
      have hz : -z = Collinear.point 1 (1 - m) := by
        refine Collinear.right_unique hm' ?_ ?_ ?_
        · rw [field_reflect, hf, neg_zero]
        · rw [Prod.fst_neg, Prod.snd_neg, hy, neg_zero]
        · rw [Prod.fst_neg, Prod.fst_neg, sub_sub_cancel]
          linarith only [hl]
      rw [← H_reflect, hz]
      exact (Collinear.point_spec (Or.inr rfl) hm').2.2
    rcases (ne (1 - m) hr.2).lt_or_gt with hu | hu
    · left
      obtain ⟨w, _, hw, hyw, hxw, he⟩ := lowerLevel_spec hm
      rw [inner_equilibrium_unique hm hf hy ⟨hl, hu⟩ hw hyw hxw, he]
    · right; left
      rw [Collinear.right_unique hm hf hy hu]
      exact (Collinear.point_spec (Or.inr rfl) hm).2.2
  · exact Or.inr (Or.inr (Or.inr (equilateral_of_field hm hr hf hy).2.2))

/-- The Hamiltonian supplies both neck levels for every admissible mass.
The next critical value is the lesser exterior energy, even at a tie. -/
theorem neckLevels_canonical {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    NeckLevels m (lowerLevel m) (upperLevel m) := by
  have hm' := Ioo.one_sub_mem hm
  refine ⟨lowerLevel_spec hm, lt_min (Collinear.inner_lt_right hm) ?_, ?_, ?_⟩
  · rw [lowerLevel, ← Collinear.inner_reflect hm]
    exact Collinear.inner_lt_right hm'
  · unfold upperLevel
    rcases le_total (Collinear.level 1 m) (Collinear.level 1 (1 - m)) with hr | hl
    · rw [min_eq_left hr]
      exact Collinear.critical_level (Or.inr rfl) hm
    · rw [min_eq_right hl]
      exact (Critical_reflect m _).mp (Collinear.critical_level (Or.inr rfl) hm')
  · intro e he hlt
    rcases critical_cases hm he with rfl | rfl | rfl | rfl
    · exact (lt_irrefl _ hlt).elim
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (Collinear.right_lt_equilateral hm).le

theorem neckLevels_iff {m a b : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    NeckLevels m a b ↔ a = lowerLevel m ∧ b = upperLevel m := by
  refine ⟨fun h => h.unique hm (neckLevels_canonical hm), ?_⟩
  rintro ⟨rfl, rfl⟩
  exact neckLevels_canonical hm

theorem analyticOnNhd_lowerLevel : AnalyticOnNhd ℝ lowerLevel (Ioo 0 1) :=
  Collinear.analyticOnNhd_level (Or.inl rfl)

theorem continuousOn_upperLevel : ContinuousOn upperLevel (Ioo 0 1) := by
  have hc := (Collinear.analyticOnNhd_level (Or.inr rfl)).continuousOn
  have hr : ContinuousOn (fun m : ℝ => 1 - m) (Ioo 0 1) :=
    continuousOn_const.sub continuousOn_id
  exact hc.inf (hc.comp hr fun _ hm => Ioo.one_sub_mem hm)

theorem lower_analytic {P : Problem}
    (h : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    AnalyticOnNhd ℝ P.lower (Ioo 0 1) :=
  analyticOnNhd_lowerLevel.congr isOpen_Ioo fun m hm => ((neckLevels_iff hm).mp (h m hm)).1.symm

theorem upper_continuous {P : Problem}
    (h : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    ContinuousOn P.upper (Ioo 0 1) :=
  continuousOn_upperLevel.congr fun m hm => ((neckLevels_iff hm).mp (h m hm)).2

theorem gap_continuous {P : Problem}
    (h : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    ContinuousOn P.gap (Ioo 0 1) :=
  (upper_continuous h).sub (lower_analytic h).continuousOn

end Neck
