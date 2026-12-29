-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.LocalBranch
public import Neck.PhysicalClock

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

variable {X : Type*} [MetricSpace X] [CompactSpace X] {φ : Flow ℝ X} {m E : ℝ} {P : Set Phase}
  {future : Bool} {f : ℝ → X} {K : Set X} {δ : ℝ} {y : X}

omit [CompactSpace X] in
/-- Translate the equation at a visit back to the original trajectory, then
cancel the speed by differentiating the inverse clock at physical time `t`. -/
private theorem PhysicalChart.solves_of_clock (c : PhysicalChart φ m E P)
    {T : ℝ ≃o ℝ} {t : ℝ} (hy : φ (T.symm t) y ∈ c.D)
    (hd : HasDerivAt T (c.speed (φ (T.symm t) y)) (T.symm t)) :
    SolvesAt m E (fun u => c.proj (φ (T.symm u) y)) t := by
  obtain ⟨hr, he⟩ := c.level _ hy
  refine ⟨hr, he, ?_⟩
  have hv : HasDerivAt (fun u => c.proj (φ u y))
      (c.speed (φ (T.symm t) y) • field m (c.proj (φ (T.symm t) y))) (T.symm t) := by
    have h := c.equation _ hy
    rw [← sub_self (T.symm t)] at h
    simpa only [← φ.map_add, sub_add_cancel] using h.comp_sub_const (T.symm t) (T.symm t)
  have hn := (c.pos _ hy).ne'
  have hi : HasDerivAt T.symm (c.speed (φ (T.symm t) y))⁻¹ t :=
    HasDerivAt.of_local_left_inverse (f := T) T.symm.continuous.continuousAt hd hn
      (Eventually.of_forall T.apply_symm_apply)
  have h := hv.scomp t hi
  rw [inv_smul_smul₀ hn] at h
  exact h

/-- Clamp the speed away from zero on the whole space, preserving it on `K`.
The upper bound on elapsed physical time is uniform in the starting point. -/
private theorem PhysicalChart.arc_clock (c : PhysicalChart φ m E P)
    (hk : IsCompact K) (hd : K ⊆ c.D) :
    ∃ (T : X → ℝ ≃o ℝ) (C : ℝ), (∀ x, (T x).symm 0 = 0) ∧
      (∀ x s, |T x s| ≤ C * |s|) ∧
      ∀ x t, φ ((T x).symm t) x ∈ K →
        SolvesAt m E (fun u => c.proj (φ ((T x).symm u) x)) t := by
  obtain ⟨b, hb, hl⟩ := hk.exists_forall_le' c.smooth.continuousOn
    (fun x hx => c.pos x (hd hx))
  let v (x : X) := max (c.speed x) b
  have hv : Continuous v := c.smooth.max continuous_const
  have hp (x : X) : 0 < v x := hb.trans_le (le_max_right _ _)
  obtain ⟨T, hT, hder, _, _⟩ := integrated_clock φ hv hp
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hv.norm.continuousOn
  refine ⟨T, C, fun x => (T x).symm_apply_eq.mpr (by simp [hT]), ?_, ?_⟩
  · intro x s
    rw [hT]
    simpa only [Real.norm_eq_abs, sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => v (φ u x)) (a := 0) (b := s) (C := C)
        (fun u _ => hC (mem_image_of_mem _ (mem_univ (φ u x))))
  · intro x t hx
    apply c.solves_of_clock (hd hx)
    have h := hder x ((T x).symm t)
    rwa [show v (φ ((T x).symm t) x) = _ from max_eq_left (hl _ hx)] at h

/-- Project a uniformly approaching family of half-orbits in physical time.
A common cut in regularized time gives a common physical cut in either direction. -/
theorem PhysicalChart.half (c : PhysicalChart φ m E P)
    (hδ : 0 < δ) (hk : IsCompact K) (hd : K ⊆ c.D)
    (hs : ∀ a ∈ Ioo (-δ) δ, ∀ t : ℝ, (if future then 0 ≤ t else t ≤ 0) → φ t (f a) ∈ K)
    (ht : ∀ V ∈ 𝓝ˢ c.Q, ∀ᶠ t in (if future then atTop else atBot), ∀ a ∈ Ioo (-δ) δ, φ t (f a) ∈ V) :
    ∃ F : ℝ → ℝ → Phase, (∀ a, F a 0 = c.proj (f a)) ∧ HalfFamily m E P future F := by
  obtain ⟨T, C, h₀, hb, hsol⟩ := c.arc_clock hk hd
  refine ⟨fun a t => c.proj (φ ((T (f a)).symm t) (f a)), ?_, δ, hδ, ?_, ?_⟩
  · intro a
    simp only [h₀, φ.map_zero_apply]
  · intro a ha t ht'
    apply hsol
    apply hs a ha
    cases future
    · exact ((T (f a)).symm.monotone ht').trans (h₀ _).le
    · exact (h₀ _).ge.trans ((T (f a)).symm.monotone ht')
  · intro ε hε
    let V := {x | Metric.infDist (c.proj x) P < ε}
    have hV : V ∈ 𝓝ˢ c.Q := by
      refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
      have hxP : c.proj x ∈ P := c.neck.le (mem_image_of_mem c.proj hx)
      have hc := c.cont.continuousAt (c.regular.mem_nhds (c.safe hx))
      filter_upwards [hc (Metric.ball_mem_nhds _ hε)] with z hz
      exact (Metric.infDist_le_dist_of_mem hxP).trans_lt hz
    specialize ht V hV
    cases future
    · obtain ⟨s, htail⟩ := eventually_atBot.mp ht
      filter_upwards [eventually_le_atBot (-(C * |s|))] with t ht' a ha
      exact htail _ ((T (f a)).symm_apply_le.mpr (ht'.trans (abs_le.mp (hb (f a) s)).1)) a ha
    · obtain ⟨s, htail⟩ := eventually_atTop.mp ht
      filter_upwards [eventually_ge_atTop (C * |s|)] with t ht' a ha
      exact htail _ ((T (f a)).le_symm_apply.mpr ((abs_le.mp (hb (f a) s)).2.trans ht')) a ha

/-- A full orbit confined to a compact part of the chart gives a solution
for all physical times, with the same point at time zero. -/
theorem PhysicalChart.full (c : PhysicalChart φ m E P)
    (hk : IsCompact K) (hd : K ⊆ c.D) (hs : ∀ t : ℝ, φ t y ∈ K) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ Solution m E (fun t => c.proj (φ (τ t) y)) := by
  obtain ⟨T, _, h₀, _, hsol⟩ := c.arc_clock hk hd
  exact ⟨(T y).symm, h₀ y, fun t => hsol y t (hs _)⟩

end Neck
