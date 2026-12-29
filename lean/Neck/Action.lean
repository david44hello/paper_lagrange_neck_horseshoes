-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Neck

/-! # The scalar discrepancy test

The square integral detects equality on the entire angular interval. The action
identity forces a nonzero discrepancy to take both signs. For analytic families
we use the sup norm on continuous functions on the compact angular interval.
-/

private theorem zero_on_of_nonneg_of_integral_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * π))) (hn : ∀ θ ∈ Icc 0 (2 * π), 0 ≤ f θ)
    (hi : (∫ θ in 0..2 * π, f θ) = 0) : ∀ θ ∈ Icc 0 (2 * π), f θ = 0 := by
  intro θ hθ
  refine (hn θ hθ).eq_of_not_lt ?_ |>.symm
  intro h
  exact (intervalIntegral.integral_pos two_pi_pos hf
    (fun t ht ↦ hn t (Ioc_subset_Icc_self ht)) ⟨θ, hθ, h⟩).ne' hi

/-- The squared discrepancy detects vanishing even at the two endpoints. -/
theorem integral_sq_eq_zero_iff {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 (2 * π))) :
    (∫ θ in 0..2 * π, (D θ) ^ 2) = 0 ↔ ∀ θ ∈ Icc 0 (2 * π), D θ = 0 := by
  constructor
  · intro h θ hθ
    exact sq_eq_zero_iff.mp
      (zero_on_of_nonneg_of_integral_eq_zero (hD.pow 2) (fun t _ ↦ sq_nonneg (D t)) h θ hθ)
  · intro h
    calc
      _ = ∫ _θ in (0 : ℝ)..2 * π, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le two_pi_pos.le]
        exact fun θ hθ ↦ sq_eq_zero_iff.mpr (h θ hθ)
      _ = 0 := by simp

private theorem both_signs_of_positive_density {D : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 (2 * π))) (hb : Continuous (Function.uncurry b))
    (hp : ∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIoo 0 (D θ), 0 < b θ v)
    (ha : (∫ θ in 0..2 * π, ∫ v in 0..D θ, b θ v) = 0)
    (hne : ¬ ∀ θ ∈ Icc 0 (2 * π), D θ = 0) :
    (∃ θ ∈ Icc 0 (2 * π), 0 < D θ) ∧ (∃ θ ∈ Icc 0 (2 * π), D θ < 0) := by
  let F (θ : ℝ) := ∫ v in 0..D θ, b θ v
  have hF : ContinuousOn F (Icc 0 (2 * π)) :=
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (a₀ := 0) (μ := volume) hb).comp_continuousOn (continuousOn_id.prodMk hD)
  have pos (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) (h : 0 < D θ) : 0 < F θ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hb.uncurry_left θ).intervalIntegrable _ _)
      (fun v hv ↦ hp θ hθ v (Ioo_subset_uIoo hv)) h
  have neg (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) (h : D θ < 0) : F θ < 0 := by
    unfold F
    rw [intervalIntegral.integral_symm]
    exact neg_neg_of_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hb.uncurry_left θ).intervalIntegrable _ _) (fun v hv ↦ hp θ hθ v (Ioo_subset_uIoo' hv)) h)
  constructor
  · by_contra! h
    have hn : ∀ θ ∈ Icc 0 (2 * π), 0 ≤ -F θ := by
      intro θ hθ
      rcases (h θ hθ).lt_or_eq with ht | ht
      · exact neg_nonneg.mpr (neg θ hθ ht).le
      · simp [F, ht]
    have hz := zero_on_of_nonneg_of_integral_eq_zero hF.neg hn (by
      simpa only [Pi.neg_apply, intervalIntegral.integral_neg, neg_eq_zero] using ha)
    apply hne
    intro θ hθ
    exact (h θ hθ).eq_of_not_lt fun ht ↦ (neg_pos.mpr (neg θ hθ ht)).ne' (hz θ hθ)
  · by_contra! h
    have hn : ∀ θ ∈ Icc 0 (2 * π), 0 ≤ F θ := by
      intro θ hθ
      rcases (h θ hθ).lt_or_eq with ht | ht
      · exact (pos θ hθ ht).le
      · simp [F, ← ht]
    have hz := zero_on_of_nonneg_of_integral_eq_zero hF hn ha
    apply hne
    intro θ hθ
    exact ((h θ hθ).eq_of_not_lt fun ht ↦ (pos θ hθ ht).ne' (hz θ hθ)).symm

/-- A density of fixed strict sign between the graphs gives a sign change
from the zero action identity, unless the discrepancy vanishes identically.
No sign assumption on the two boundary graphs is needed. -/
theorem discrepancy_both_signs {D : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 (2 * π))) (hb : Continuous (Function.uncurry b))
    (hs : (∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIoo 0 (D θ), 0 < b θ v) ∨
          (∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIoo 0 (D θ), b θ v < 0))
    (ha : (∫ θ in 0..2 * π, ∫ v in 0..D θ, b θ v) = 0)
    (hne : ¬ ∀ θ ∈ Icc 0 (2 * π), D θ = 0) :
    (∃ θ ∈ Icc 0 (2 * π), 0 < D θ) ∧ (∃ θ ∈ Icc 0 (2 * π), D θ < 0) := by
  rcases hs with hp | hn
  · exact both_signs_of_positive_density hD hb hp ha hne
  · refine both_signs_of_positive_density (b := fun θ v ↦ -b θ v) hD hb.neg
      (fun θ hθ v hv ↦ neg_pos.mpr (hn θ hθ v hv)) ?_ hne
    simp only [intervalIntegral.integral_neg, ha, neg_zero]

/-! ## Analytic dependence on the parameters -/

/-- The scalar test on continuous angular profiles. The extension by endpoint
values only serves to give the interval integral a real-domain integrand. -/
def discrepancyB (D : C(Icc (0 : ℝ) (2 * π), ℝ)) : ℝ :=
  ∫ θ in 0..2 * π, (IccExtend two_pi_pos.le D θ) ^ 2

/-- Any representative agreeing on the closed angular interval computes the same test. -/
theorem discrepancyB_eq_integral_sq {D : C(Icc (0 : ℝ) (2 * π), ℝ)} {d : ℝ → ℝ}
    (h : ∀ θ, D θ = d θ) :
    discrepancyB D = ∫ θ in 0..2 * π, (d θ) ^ 2 := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le two_pi_pos.le]
  intro θ hθ
  simp only [IccExtend_of_mem _ _ hθ, h]

theorem discrepancyB_nonneg (D : C(Icc (0 : ℝ) (2 * π), ℝ)) : 0 ≤ discrepancyB D :=
  intervalIntegral.integral_nonneg_of_forall two_pi_pos.le (fun _ ↦ sq_nonneg _)

/-- The zero locus of the scalar test is the zero continuous profile. -/
theorem discrepancyB_eq_zero_iff {D : C(Icc (0 : ℝ) (2 * π), ℝ)} :
    discrepancyB D = 0 ↔ D = 0 := by
  unfold discrepancyB
  rw [integral_sq_eq_zero_iff D.continuous.Icc_extend'.continuousOn]
  constructor
  · intro h
    ext θ
    simpa using h θ θ.property
  · rintro rfl θ hθ
    rw [IccExtend_of_mem _ _ hθ]
    rfl

/-- The zero test for a real-domain representative, with continuity inherited
from agreement on the interval. -/
theorem discrepancyB_eq_zero_iff_of_agree {D : C(Icc (0 : ℝ) (2 * π), ℝ)} {d : ℝ → ℝ}
    (h : ∀ θ, D θ = d θ) :
    discrepancyB D = 0 ↔ ∀ θ ∈ Icc 0 (2 * π), d θ = 0 := by
  rw [discrepancyB_eq_zero_iff]
  constructor
  · rintro rfl θ hθ
    exact (h ⟨θ, hθ⟩).symm
  · intro hd
    ext θ
    exact (h θ).trans (hd θ θ.property)

/-- The action test in the nowhere-zero formulation. The sign of the density
is constant first along the zero graph, then along each vertical segment. -/
theorem discrepancy_both_signs_of_B_pos {D : C(Icc (0 : ℝ) (2 * π), ℝ)}
    {d : ℝ → ℝ} {b : ℝ → ℝ → ℝ} (h : ∀ θ, D θ = d θ)
    (hb : Continuous (Function.uncurry b))
    (hb₀ : ∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIcc 0 (d θ), b θ v ≠ 0)
    (ha : (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) = 0) (hB : 0 < discrepancyB D) :
    (∃ θ ∈ Icc 0 (2 * π), 0 < d θ) ∧ (∃ θ ∈ Icc 0 (2 * π), d θ < 0) := by
  have hd : ContinuousOn d (Icc 0 (2 * π)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun θ : Icc (0 : ℝ) (2 * π) ↦ d θ)
    rw [← funext h]
    exact D.continuous
  refine discrepancy_both_signs hd hb ?_ ha (fun hz ↦
    hB.ne' ((discrepancyB_eq_zero_iff_of_agree h).mpr hz))
  have h₀ : (0 : ℝ) ∈ Icc 0 (2 * π) := left_mem_Icc.mpr two_pi_pos.le
  have hs (θ) (hθ : θ ∈ Icc 0 (2 * π)) (v) (hv : v ∈ uIoo 0 (d θ)) :
      SignType.sign (b θ v) = SignType.sign (b 0 0) := by
    calc
      _ = SignType.sign (b θ 0) :=
        isPreconnected_uIcc.sign_eq_of_continuousOn (hb.uncurry_left θ).continuousOn
          (hb₀ θ hθ) (uIoo_subset_uIcc_self hv) left_mem_uIcc
      _ = _ := isPreconnected_Icc.sign_eq_of_continuousOn (hb.uncurry_right 0).continuousOn
        (fun t ht ↦ hb₀ t ht 0 left_mem_uIcc) hθ h₀
  rcases (hb₀ 0 h₀ 0 left_mem_uIcc).lt_or_gt with hn | hp
  · exact Or.inr fun θ hθ v hv ↦ sign_eq_neg_one_iff.mp
      ((hs θ hθ v hv).trans (sign_eq_neg_one_iff.mpr hn))
  · exact Or.inl fun θ hθ v hv ↦ sign_eq_one_iff.mp
      ((hs θ hθ v hv).trans (sign_eq_one_iff.mpr hp))

private def angularIntegral : C(Icc (0 : ℝ) (2 * π), ℝ) →L[ℝ] ℝ where
  toFun f := ∫ θ in 0..2 * π, IccExtend two_pi_pos.le f θ
  map_add' f g := intervalIntegral.integral_add
    ((f.continuous.Icc_extend' (h := two_pi_pos.le)).intervalIntegrable _ _)
    ((g.continuous.Icc_extend' (h := two_pi_pos.le)).intervalIntegrable _ _)
  map_smul' r f := intervalIntegral.integral_smul r (IccExtend two_pi_pos.le f)
  cont := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact continuous_fst.eval (continuous_projIcc.comp continuous_snd)

/-- Squaring in the Banach algebra of continuous profiles is analytic, and
integration is continuous linear. -/
theorem analyticAt_discrepancyB {D : Param → C(Icc (0 : ℝ) (2 * π), ℝ)} {z : Param}
    (hD : AnalyticAt ℝ D z) : AnalyticAt ℝ (fun w ↦ discrepancyB (D w)) z :=
  (angularIntegral.analyticAt _).comp (hD.pow 2)

/-- Analyticity for angular representatives that agree with an analytic
continuous-map family for all parameters near the point in question. -/
theorem analyticAt_integral_sq_of_agree {D : Param → C(Icc (0 : ℝ) (2 * π), ℝ)}
    {d : Param → ℝ → ℝ} {z : Param} (hD : AnalyticAt ℝ D z)
    (h : ∀ᶠ w in 𝓝 z, ∀ θ, D w θ = d w θ) :
    AnalyticAt ℝ (fun w ↦ ∫ θ in 0..2 * π, (d w θ) ^ 2) z := by
  apply (analyticAt_discrepancyB hD).congr
  filter_upwards [h] with w hw using discrepancyB_eq_integral_sq hw

end Neck
