-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Levels

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-- Tangent lower bound for `a / y` at `x` (same proof as `Collinear.reciprocal_tangent`
in `Levels.lean`). -/
private theorem inv_tangent_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    a / x - a / x ^ 2 * (y - x) ≤ a / y := by
  rw [← sub_nonneg, show a / y - (a / x - a / x ^ 2 * (y - x)) =
    a * (y - x) ^ 2 / (y * x ^ 2) by field_simp; ring]
  positivity

private theorem potential_neg_one_le {m r : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    Collinear.potential (-1) m r ≤ lowerLevel m := by
  unfold lowerLevel Collinear.level
  obtain ⟨hd, hf⟩ := Collinear.distance_spec (Or.inl rfl) hm
  set d := Collinear.distance (-1) m
  have hd₀ : 0 < d := hd.1
  have hd₁ : 0 < 1 - d := sub_pos.mpr hd.2
  have hr₀ : 0 < r := hr.1
  have hr₁ : 0 < 1 - r := sub_pos.mpr hr.2
  have ha := inv_tangent_le (sub_nonneg.mpr hm.2.le) hd₁ hr₁
  have hb := inv_tangent_le hm.1.le hd₀ hr₀
  have hf' : d - (1 - m) + (1 - m) / (1 - d) ^ 2 - m / d ^ 2 = 0 := by
    rw [← hf]
    unfold Collinear.force
    rw [show (1 : ℝ) + -1 * d = 1 - d by ring]
    ring
  unfold Collinear.potential
  rw [show (1 : ℝ) + -1 * r = 1 - r by ring, show (1 : ℝ) + -1 * d = 1 - d by ring]
  rw [← sub_nonneg]
  have hdiff :
      (-(1 - m + -1 * d) ^ 2 / 2 - (1 - m) / (1 - d) - m / d) -
      (-(1 - m + -1 * r) ^ 2 / 2 - (1 - m) / (1 - r) - m / r) =
      ((1 - m) / (1 - r) - ((1 - m) / (1 - d) - (1 - m) / (1 - d) ^ 2 * ((1 - r) - (1 - d)))) +
      (m / r - (m / d - m / d ^ 2 * (r - d))) +
      (r - d) ^ 2 / 2 +
      (d - (1 - m) + (1 - m) / (1 - d) ^ 2 - m / d ^ 2) * (r - d) := by
    ring
  rw [hdiff, hf', zero_mul, add_zero]
  exact add_nonneg (add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (by positivity)

private def axialPotential (m x : ℝ) : ℝ :=
  -x ^ 2 / 2 - (1 - m) / (x + m) - m / (1 - m - x)

private theorem potential_eq_axialPotential (m x : ℝ) :
    Collinear.potential (-1) m (1 - m - x) = axialPotential m x := by
  unfold Collinear.potential axialPotential
  rw [show 1 - m + -1 * (1 - m - x) = x by ring,
      show (1 : ℝ) + -1 * (1 - m - x) = x + m by ring]

private theorem radius_left_axis {m x : ℝ} (h : -m < x) :
    radius (-m) (x, 0) = x + m := by
  dsimp only [radius]
  rw [show (x - -m) ^ 2 + (0 : ℝ) ^ 2 = (x + m) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

private theorem radius_right_axis {m x : ℝ} (h : x < 1 - m) :
    radius (1 - m) (x, 0) = 1 - m - x := by
  dsimp only [radius]
  rw [show (x - (1 - m)) ^ 2 + (0 : ℝ) ^ 2 = (1 - m - x) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

private theorem regular_of_axis {m : ℝ} {y : Phase} (hy : y.1.2 = 0)
    (hx : y.1.1 ∈ Ioo (-m) (1 - m)) : Regular m y := by
  rcases y with ⟨⟨x, y0⟩, ⟨p1, p2⟩⟩
  dsimp only at hy hx ⊢
  subst hy
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [radius_left_axis hx.1]
    linarith [hx.1]
  · dsimp only
    rw [radius_right_axis hx.2]
    linarith [hx.2]

private theorem H_of_axis {m : ℝ} {y : Phase} (hy : y.1.2 = 0)
    (hx : y.1.1 ∈ Ioo (-m) (1 - m)) :
    H m y = (y.2.1 ^ 2 + (y.2.2 - y.1.1) ^ 2) / 2 + axialPotential m y.1.1 := by
  rcases y with ⟨⟨x, y0⟩, ⟨p1, p2⟩⟩
  dsimp only at hy hx ⊢
  subst hy
  dsimp only [H, axialPotential]
  rw [radius_left_axis hx.1, radius_right_axis hx.2]
  ring

/-- Move along the horizontal axis toward the right primary at fixed
energy, rescaling the rotating-frame velocity. This is a path on the level
and imposes no condition on the trajectory through the starting point. -/
theorem axial_arc {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (he : lowerLevel m < E) (hz : H m z = E) (hy : z.1.2 = 0)
    (hx : z.1.1 ∈ Ioo (-m) (1-m)) :
    ∃ R : Set Phase, z ∈ R ∧ IsPreconnected R ∧
      (∀ y ∈ R, Regular m y ∧ H m y = E ∧ z.1.1 ≤ y.1.1) ∧
      (1-m, (0:ℝ)) ∈ closure (Prod.fst '' R) := by
  have hV_lt : ∀ x ∈ Ioo (-m) (1 - m), axialPotential m x < E := by
    intro x hx'
    have hr : 1 - m - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
    have hle : axialPotential m x ≤ lowerLevel m := by
      rw [← potential_eq_axialPotential]
      exact potential_neg_one_le hm hr
    exact lt_of_le_of_lt hle he
  have hE0_pos : 0 < E - axialPotential m z.1.1 := sub_pos.mpr (hV_lt z.1.1 hx)
  have hE0_ne : E - axialPotential m z.1.1 ≠ 0 := hE0_pos.ne'
  have hz_kin : (z.2.1 ^ 2 + (z.2.2 - z.1.1) ^ 2) / 2 = E - axialPotential m z.1.1 := by
    have hHz := H_of_axis hy hx
    linarith only [hz, hHz]
  let I : Set ℝ := Ico z.1.1 (1 - m)
  let s : ℝ → ℝ := fun x => Real.sqrt ((E - axialPotential m x) / (E - axialPotential m z.1.1))
  let γ : ℝ → Phase := fun x => ((x, (0 : ℝ)), (s x * z.2.1, s x * (z.2.2 - z.1.1) + x))
  have hI_sub : ∀ x ∈ I, x ∈ Ioo (-m) (1 - m) := fun x hxI =>
    ⟨lt_of_lt_of_le hx.1 hxI.1, hxI.2⟩
  have hV_cont : ContinuousOn (axialPotential m) I := by
    have h1 : ContinuousOn (fun x : ℝ => -x ^ 2 / 2) I :=
      ((continuousOn_id.pow 2).neg).div_const 2
    have h2 : ContinuousOn (fun x : ℝ => (1 - m) / (x + m)) I :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun x hxI =>
        (show 0 < x + m by linarith [(hI_sub x hxI).1]).ne'
    have h3 : ContinuousOn (fun x : ℝ => m / (1 - m - x)) I :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hxI =>
        (show 0 < 1 - m - x by linarith [hxI.2]).ne'
    exact (h1.sub h2).sub h3
  have hE_sub : ContinuousOn (fun x : ℝ => E - axialPotential m x) I :=
    continuousOn_const.sub hV_cont
  have hs_cont : ContinuousOn s I :=
    Real.continuous_sqrt.comp_continuousOn (hE_sub.div_const (E - axialPotential m z.1.1))
  have hγ1 : ContinuousOn (fun x : ℝ => (x, (0 : ℝ))) I :=
    continuousOn_id.prodMk continuousOn_const
  have hγ21 : ContinuousOn (fun x : ℝ => s x * z.2.1) I :=
    hs_cont.mul continuousOn_const
  have hγ22 : ContinuousOn (fun x : ℝ => s x * (z.2.2 - z.1.1) + x) I :=
    (hs_cont.mul continuousOn_const).add continuousOn_id
  have hγ_cont : ContinuousOn γ I :=
    hγ1.prodMk (hγ21.prodMk hγ22)
  refine ⟨γ '' I, ?_, ?_, ?_, ?_⟩
  · refine ⟨z.1.1, ⟨le_rfl, hx.2⟩, ?_⟩
    have hs0 : s z.1.1 = 1 := by
      dsimp only [s]
      rw [div_self hE0_ne, Real.sqrt_one]
    refine Prod.ext (Prod.ext rfl hy.symm) (Prod.ext ?_ ?_)
    · dsimp only [γ]; rw [hs0, one_mul]
    · dsimp only [γ]; rw [hs0]; ring
  · exact (isPreconnected_Ico : IsPreconnected I).image γ hγ_cont
  · rintro _ ⟨x, hxI, rfl⟩
    have hx_oo : x ∈ Ioo (-m) (1 - m) := hI_sub x hxI
    refine ⟨regular_of_axis rfl hx_oo, ?_, hxI.1⟩
    have hEx_pos : 0 < E - axialPotential m x := sub_pos.mpr (hV_lt x hx_oo)
    have hs_sq : s x ^ 2 = (E - axialPotential m x) / (E - axialPotential m z.1.1) :=
      Real.sq_sqrt (div_nonneg hEx_pos.le hE0_pos.le)
    rw [H_of_axis rfl hx_oo]
    dsimp only [γ]
    have hkin :
        ((s x * z.2.1) ^ 2 + (s x * (z.2.2 - z.1.1) + x - x) ^ 2) / 2 =
          s x ^ 2 * ((z.2.1 ^ 2 + (z.2.2 - z.1.1) ^ 2) / 2) := by
      ring
    rw [hkin, hs_sq, hz_kin]
    field_simp
    ring
  · have hproj_sub : (fun x : ℝ => (x, (0 : ℝ))) '' I ⊆ Prod.fst '' (γ '' I) := by
      rintro _ ⟨x, hxI, rfl⟩
      exact ⟨γ x, ⟨x, hxI, rfl⟩, rfl⟩
    have hf_cont : Continuous (fun x : ℝ => (x, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have h1m_mem : 1 - m ∈ closure I := by
      dsimp only [I]
      rw [closure_Ico hx.2.ne]
      exact ⟨hx.2.le, le_rfl⟩
    exact closure_mono hproj_sub
      (image_closure_subset_closure_image hf_cont ⟨1 - m, h1m_mem, rfl⟩)

end Neck
