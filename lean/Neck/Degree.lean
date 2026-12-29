-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-- A continuous bijection of the real line has a continuous inverse in either orientation. -/
theorem continuous_right_inverse_of_degree_one {A : ℝ → ℝ} (hc : Continuous A)
    (hinj : Function.Injective A) (hsurj : Function.Surjective A) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Function.RightInverse u A := by
  rcases hc.strictMono_of_inj hinj with h | h
  · let e := h.orderIsoOfSurjective A hsurj
    exact ⟨e.symm, e.symm.continuous, e.apply_symm_apply⟩
  · let e := h.dual_right.orderIsoOfSurjective _ hsurj
    exact ⟨e.symm, e.symm.continuous, e.apply_symm_apply⟩

private theorem surjective_of_degree_one {T : ℝ} (hT : 0 < T) {A : ℝ → ℝ}
    (hp : ∀ x, A (x + T) = A x + T) (hc : Continuous A) : Function.Surjective A := by
  intro y
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hT y (A 0)
  have hAT : A T = A 0 + T := by simpa only [zero_add] using hp 0
  rw [← hAT] at hn
  obtain ⟨x, -, hx⟩ := intermediate_value_Ico hT.le hc.continuousOn hn
  let g : AddConstMap ℝ ℝ T T := ⟨A, hp⟩
  exact ⟨x + n • T, (AddConstMapClass.map_add_zsmul g x n).trans (eq_sub_iff_add_eq.mp hx)⟩

private theorem continuousAt_angle_deriv {f : Param → ℝ → ℝ} {z : Param × ℝ}
    (ha : AnalyticAt ℝ (Function.uncurry f) z) :
    ContinuousAt (fun w : Param × ℝ => deriv (f w.1) w.2) z := by
  have hc : ContinuousAt (fun w => fderiv ℝ (Function.uncurry f) w (0, 1)) z :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [ha.eventually_analyticAt] with w hw
  exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2)) rfl).deriv

/-- An analytic family of degree-one lifts with positive angular derivative at the
base parameter admits continuous right inverses for all nearby parameters. -/
theorem stable_angle_inverse {p : Param} {f : Param → ℝ → ℝ}
    (hp : ∀ q θ, f q (θ + 2 * Real.pi) = f q θ + 2 * Real.pi)
    (ha : ∀ θ, AnalyticAt ℝ (Function.uncurry f) (p, θ))
    (hd : ∀ θ, 0 < deriv (f p) θ) :
    ∀ᶠ q in 𝓝 p, ∃ u : ℝ → ℝ, Continuous u ∧ Function.RightInverse u (f q) := by
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  have hunif : ∀ᶠ q in 𝓝 p, ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < deriv (f q) θ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ _
    exact (continuousAt_angle_deriv (ha θ)).eventually (lt_mem_nhds (hd θ))
  filter_upwards [hunif] with q hq
  have hper : Function.Periodic (deriv (f q)) (2 * Real.pi) := by
    intro θ
    rw [← deriv_comp_add_const, funext (hp q), deriv_add_const]
  have hpos : ∀ θ, 0 < deriv (f q) θ := by
    intro θ
    obtain ⟨t, ht, heq⟩ := hper.exists_mem_Ico₀ hT θ
    rw [heq]
    exact hq t (Ico_subset_Icc_self ht)
  have hc : Continuous (f q) := continuous_iff_continuousAt.mpr fun θ =>
    (differentiableAt_of_deriv_ne_zero (hpos θ).ne').continuousAt
  exact continuous_right_inverse_of_degree_one hc (strictMono_of_deriv_pos hpos).injective
    (surjective_of_degree_one hT (hp q) hc)

end Neck
