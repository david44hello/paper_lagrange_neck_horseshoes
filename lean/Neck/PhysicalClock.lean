-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Roof

@[expose] public section
noncomputable section
namespace Neck

open Set Filter MeasureTheory

/-- A uniform lower speed bound makes both ends of the clock unbounded. -/
theorem clock_surjective {τ v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h₀ : τ 0 = 0) (hd : ∀ t, HasDerivAt τ (v t) t) (hl : ∀ t, c ≤ v t) :
    Function.Surjective τ := by
  have hτ : Differentiable ℝ τ := fun t => (hd t).differentiableAt
  have grow {a b : ℝ} (hab : a ≤ b) : c * (b - a) ≤ τ b - τ a :=
    mul_sub_le_image_sub_of_le_deriv hτ (fun t => (hd t).deriv.symm ▸ hl t) hab
  intro s
  let r := |s| / c
  have hr : 0 ≤ r := div_nonneg (abs_nonneg s) hc.le
  have he : c * r = |s| := mul_div_cancel₀ _ hc.ne'
  have hpos : |s| ≤ τ r := by
    simpa only [sub_zero, h₀, he] using grow hr
  have hneg : |s| ≤ -τ (-r) := by
    simpa only [zero_sub, neg_neg, h₀, he] using grow (neg_nonpos.mpr hr)
  have hs : s ∈ Icc (τ (-r)) (τ r) :=
    ⟨(le_neg.mp hneg).trans (neg_abs_le s), (le_abs_self s).trans hpos⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (neg_le_self hr) hτ.continuous.continuousOn hs
  exact ⟨t, ht⟩

/-- At a fixed endpoint, each strict inequality for the inverse is an open
condition on physical time and the initial state. -/
theorem continuous_inverse_clock {X : Type*} [TopologicalSpace X]
    (τ : X → ℝ ≃o ℝ) (hτ : Continuous fun p : X × ℝ => τ p.1 p.2) :
    Continuous fun p : ℝ × X => (τ p.2).symm p.1 := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have ha : Continuous fun p : ℝ × X => τ p.2 a :=
    hτ.comp (continuous_snd.prodMk continuous_const)
  simp only [preimage, mem_Ioi, mem_Iio, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt]
  exact ⟨isOpen_lt ha continuous_fst, isOpen_lt continuous_fst ha⟩

private theorem clock_orderIso {X : Type*} [TopologicalSpace X] (T : X → ℝ → ℝ)
    (hm : ∀ x, StrictMono (T x)) (ho : ∀ x, Function.Surjective (T x))
    (hT : Continuous (Function.uncurry T)) :
    ∃ τ : X → ℝ ≃o ℝ, (∀ x, ⇑(τ x) = T x) ∧
      (Continuous fun p : ℝ × X => τ p.2 p.1) ∧
      (Continuous fun p : ℝ × X => (τ p.2).symm p.1) := by
  let τ (x : X) := StrictMono.orderIsoOfSurjective (T x) (hm x) (ho x)
  have hF : Continuous fun p : ℝ × X => T p.2 p.1 := hT.comp continuous_swap
  exact ⟨τ, fun x => rfl, hF, continuous_inverse_clock τ hT⟩

/-- Integrating a positive continuous speed on a compact flow gives an order
isomorphism of real time at every state. Both directions are jointly continuous. -/
theorem integrated_clock {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ τ : X → ℝ ≃o ℝ,
      (∀ x t, τ x t = ∫ u in (0 : ℝ)..t, f (φ u x)) ∧
      (∀ x t, HasDerivAt (τ x) (f (φ t x)) t) ∧
      (Continuous fun p : ℝ × X => τ p.2 p.1) ∧
      (Continuous fun p : ℝ × X => (τ p.2).symm p.1) := by
  obtain ⟨c, hcu, hl⟩ := isCompact_univ.exists_forall_le' hf.continuousOn (fun x _ => hp x)
  let g (x : X) (u : ℝ) := f (φ u x)
  have hg : Continuous (Function.uncurry g) := hf.comp (φ.continuous continuous_snd continuous_fst)
  let T (x : X) (t : ℝ) := ∫ u in (0 : ℝ)..t, g x u
  have h₀ (x : X) : T x 0 = 0 := by simp [T]
  have hd (x : X) (t : ℝ) : HasDerivAt (T x) (g x t) t :=
    ((hg.uncurry_left x).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hm (x : X) : StrictMono (T x) :=
    strictMono_of_hasDerivAt_pos (hd x) fun t => hp (φ t x)
  have ho (x : X) : Function.Surjective (T x) :=
    clock_surjective hcu (h₀ x) (hd x) fun t => hl (φ t x) (mem_univ _)
  have hT : Continuous (Function.uncurry T) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) (μ := volume) hg
  obtain ⟨τ, he, hF, hG⟩ := clock_orderIso T hm ho hT
  refine ⟨τ, fun x => congrFun (he x), ?_, hF, hG⟩
  intro x t
  rw [he]
  exact hd x t

/-- Invert elapsed physical time on each regularized orbit. The inverse speed
cancels the factor in the regularized equation of motion. -/
theorem physical_flow {K : Set Phase} {φ : Flow ℝ K} {m E : ℝ} {P C : Set Phase}
    (hc : IsCompact K) (hs : K ⊆ C ∪ P) (hK : ∀ x ∈ K, Regular m x ∧ H m x = E)
    (f : K → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hv : ∀ x : K, ∀ t, HasDerivAt (fun u => (φ u x).val)
      (f (φ t x) • field m (φ t x).val) t) :
    ∃ ψ : Flow ℝ K, InChamber m E P C K ψ ∧ SmoothClock φ ψ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨τ, hτ, hd, _, hinv⟩ := integrated_clock φ hf hp
  have h₀ (x : K) : τ x 0 = 0 := by simp [hτ]
  have hadd (x : K) (s t : ℝ) : τ x (s + t) = τ x t + τ (φ t x) s := by
    have hg : Continuous fun u => f (φ u x) := hf.comp (φ.continuous continuous_id continuous_const)
    simp_rw [hτ, ← φ.map_add]
    rw [intervalIntegral.integral_comp_add_right (fun u => f (φ u x)) t, zero_add]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 t) (hg.intervalIntegrable t (s + t))).symm
  let ψ : Flow ℝ K := {
    toFun := fun t x => φ ((τ x).symm t) x
    cont' := φ.continuous hinv continuous_snd
    map_add' := by
      intro s t x
      rw [← φ.map_add]
      apply congrArg (fun u => φ u x)
      apply (τ x).injective
      rw [OrderIso.apply_symm_apply, hadd, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
        add_comm]
    map_zero' := by
      intro x
      have hz : (τ x).symm 0 = 0 := (τ x).symm_apply_eq.mpr (h₀ x).symm
      rw [hz, φ.map_zero_apply]
  }
  refine ⟨ψ, ⟨hc, hs, ?_⟩, f, hf, hp, ?_⟩
  · intro x t
    obtain ⟨hr, he⟩ := hK _ (ψ t x).property
    refine ⟨hr, he, ?_⟩
    have hn := (hp (φ ((τ x).symm t) x)).ne'
    have hi : HasDerivAt (τ x).symm (f (φ ((τ x).symm t) x))⁻¹ t :=
      HasDerivAt.of_local_left_inverse (f := τ x) (τ x).symm.continuous.continuousAt
        (hd x _) hn (Eventually.of_forall (τ x).apply_symm_apply)
    have h := (hv x ((τ x).symm t)).scomp t hi
    rw [inv_smul_smul₀ hn] at h
    exact h
  · intro x t
    rw [← hτ x t]
    change φ ((τ x).symm (τ x t)) x = φ t x
    rw [OrderIso.symm_apply_apply]

end Neck
