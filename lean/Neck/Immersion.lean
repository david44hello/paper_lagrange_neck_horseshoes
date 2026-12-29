-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Tangent
import Neck.Fixed

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- If the annulus tangent plane lay in the flow surface tangent plane,
the planes would coincide, putting the time direction in the annulus. -/
private theorem exists_transverse_direction {L M : Param →ₗ[ℝ] Param × ℝ}
    (hi : Function.Injective M)
    (ht : ∀ u : Param, ∀ c : ℝ, L u = M (0, c) → u = 0 ∧ c = 0) :
    ∃ u, L u ∉ range M := by
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    exact (ht u 0 (hu.trans (map_zero M).symm)).1
  by_contra h
  have hsub : LinearMap.range L ≤ LinearMap.range M := by
    rintro _ ⟨u, rfl⟩
    by_contra hn
    exact h ⟨u, hn⟩
  have he := Submodule.eq_of_le_of_finrank_eq hsub
    ((LinearMap.finrank_range_of_inj hL).trans (LinearMap.finrank_range_of_inj hi).symm)
  have hm : M (0, 1) ∈ LinearMap.range L := he.symm ▸ LinearMap.mem_range_self M _
  obtain ⟨u, hu⟩ := hm
  exact one_ne_zero (ht u 1 hu).2

/-- Extend the immersion by translation along a transverse vector. The
last coordinate of the local inverse vanishes on this branch and has
derivative one along that vector. -/
private theorem exists_height {B : Param → Param × ℝ} {p : Param} {v : Param × ℝ}
    (hB : ContDiffAt ℝ 1 B p) (hi : Function.Injective (fderiv ℝ B p))
    (hv : v ∉ range (fderiv ℝ B p)) :
    ∃ F : Param × ℝ → ℝ, ContDiffAt ℝ 1 F (B p) ∧ fderiv ℝ F (B p) v = 1 ∧
      ∀ᶠ q in 𝓝 p, F (B q) = 0 := by
  let H := fun w : Param × ℝ => B w.1 + w.2 • v
  have hH : ContDiffAt ℝ 1 H (p, 0) := hB.fst'.add (by fun_prop)
  have hzero (q : Param) : H (q, 0) = B q := by simp [H]
  let D := (fderiv ℝ B p ∘L .fst ℝ Param ℝ) + (ContinuousLinearMap.snd ℝ Param ℝ).smulRight v
  have hk : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨q, r⟩ h
    change fderiv ℝ B p q + r • v = 0 at h
    have hr : r = 0 := by
      by_contra hn
      have he : fderiv ℝ B p q = (-r) • v := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left h
      apply hv
      exact ⟨(-r)⁻¹ • q, by rw [map_smul, he, inv_smul_smul₀ (neg_ne_zero.mpr hn)]⟩
    rw [hr, zero_smul, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero _).symm)) hr
  let L := ContinuousLinearEquiv.ofBijective D hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  have hd : HasFDerivAt H (L : Param × ℝ →L[ℝ] Param × ℝ) (p, 0) :=
    ((hB.differentiableAt one_ne_zero).hasFDerivAt.comp (p, (0 : ℝ)) hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul_const v)
  have hs := hH.hasStrictFDerivAt hd one_ne_zero
  let G := hH.localInverse hd one_ne_zero
  have hG : ContDiffAt ℝ 1 G (B p) := by
    rw [← hzero]
    exact hH.to_localInverse hd one_ne_zero
  have dG : HasFDerivAt G (L.symm : Param × ℝ →L[ℝ] Param × ℝ) (B p) := by
    rw [← hzero]
    exact hs.to_localInverse.hasFDerivAt
  refine ⟨fun x => (G x).2, hG.snd, ?_, ?_⟩
  · have hL : L (0, 1) = v := by
      change fderiv ℝ B p 0 + (1 : ℝ) • v = v
      rw [map_zero, one_smul, zero_add]
    rw [dG.snd.fderiv]
    change (L.symm v).2 = 1
    rw [← hL, L.symm_apply_apply]
  · have hc : ContinuousAt (fun q : Param => (q, (0 : ℝ))) p := by fun_prop
    filter_upwards [hc.eventually hs.eventually_left_inverse] with q hq
    rw [← hzero]
    exact congrArg Prod.snd hq

/-- The height of the incoming flow surface restricts to a regular level
on the annulus. Nearby points on the arrival circle lift near the chosen angle,
so the level contains every nearby lifted visit. -/
theorem StableImmersion.levels {s : Sections X} (h : s.StableImmersion)
    (ha : Continuous s.arrive) (hp : Function.Periodic s.arrive (2 * Real.pi))
    (hi : ∀ ⦃x y : ℝ⦄, s.arrive x = s.arrive y → (x : AddCircle (2 * Real.pi)) = y) :
    s.InLevels := by
  rintro j z ⟨y, t⟩ ⟨hw, ⟨θ, rfl⟩, hit⟩
  obtain ⟨e, hA, hB, hM, ht⟩ := h j z θ t hw hit
  let A := e ∘ s.chart j
  let B := fun p : Param => e (s.flow p.2 (s.arrive p.1))
  have he : A z = B (θ, t) := congrArg e hit
  obtain ⟨u, hu⟩ := exists_transverse_direction
    (L := (fderiv ℝ A z).toLinearMap) (M := (fderiv ℝ B (θ, t)).toLinearMap) hM ht
  obtain ⟨F, hF, hd, hon⟩ := exists_height (B := B) (p := (θ, t)) (v := fderiv ℝ A z u)
    hB hM hu
  rw [← he] at hF hd
  refine ⟨F ∘ A, hF.comp z hA, ?_, ?_⟩
  · have hder := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hA.differentiableAt one_ne_zero).hasFDerivAt
    have hunit : fderiv ℝ (F ∘ A) z u = 1 := by
      rw [hder.fderiv]
      exact hd
    intro hz
    rw [hz] at hunit
    exact zero_ne_one hunit
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hon
    have hlift := arrival_lift_near ha hp hi hU
    have hc : ContinuousAt (fun v : Param × X × ℝ => v.2) (z, s.arrive θ, t) := continuousAt_snd
    filter_upwards [hc.fst.eventually hlift, hc.snd.eventually hV] with v hv ht' hvis
    obtain ⟨b, hb, heq⟩ := hv hvis.2.1
    have hev : A v.1 = B (b, v.2.2) := by
      change e (s.chart j v.1) = e (s.flow v.2.2 (s.arrive b))
      rw [heq, hvis.2.2]
    rw [Function.comp_apply, hev]
    exact hUV (a := (b, v.2.2)) ⟨hb, ht'⟩

end Sections
end Neck
