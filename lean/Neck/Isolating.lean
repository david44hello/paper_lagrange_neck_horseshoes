-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Primary

@[expose] public section
noncomputable section
open Set Filter
namespace Neck

theorem HasFieldDerivAt.along {m E d t : ℝ} {f : Phase → ℝ} {γ : ℝ → Phase}
    (h : HasFieldDerivAt m f d (γ t)) (hs : SolvesAt m E γ t) :
    HasDerivAt (f ∘ γ) d t := by
  rw [← h.2]
  exact h.1.hasFDerivAt.comp_hasDerivAt t hs.2.2

namespace SaddleChart

private theorem periodic_max {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) (hc : Continuous f) :
    ∃ t, IsLocalMax f t ∧ ∀ s, f s ≤ f t := by
  obtain ⟨_, ⟨t, rfl⟩, hm⟩ :=
    (hp.compact_of_continuous hT.ne' hc).exists_isGreatest (range_nonempty f)
  have h (s) : f s ≤ f t := hm (mem_range_self s)
  exact ⟨t, Eventually.of_forall h, h⟩

/-- A periodic scalar mode satisfying `f' = a f` with `a` nowhere zero vanishes.
At a maximum of its square the derivative must be zero. -/
theorem periodic_mode_eq_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T)
    (hd : ∀ t, ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt f (a * f t) t) (s : ℝ) : f s = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => by
    obtain ⟨_, _, h⟩ := hd t
    exact h.continuousAt
  have hp₂ : Function.Periodic (f ^ 2) T := fun t => by simp only [Pi.pow_apply, hp t]
  obtain ⟨t, hmax, hle⟩ := periodic_max hT hp₂ (hc.pow 2)
  obtain ⟨a, ha, ht⟩ := hd t
  have he := hmax.hasDerivAt_eq_zero (ht.pow 2)
  have hft : f t = 0 := by
    by_contra h
    simp [h, ha] at he
  have hs : f s ^ 2 ≤ f t ^ 2 := hle s
  rw [hft, zero_pow (by decide : 2 ≠ 0)] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

/-- A periodic motion with nonzero angular velocity covers its action circle.
Maximizing the perpendicular projection first gives a point where the
projection on the target is zero. Thus the maximum along the target is
nonnegative and cannot select the antipode. -/
theorem rotation_hits {u v : ℝ → ℝ} {a b T : ℝ} (hT : 0 < T)
    (hu : Function.Periodic u T) (hv : Function.Periodic v T)
    (hd : ∀ t, ∃ ω : ℝ, ω ≠ 0 ∧ HasDerivAt u (-ω * v t) t ∧ HasDerivAt v (ω * u t) t)
    (hr : ∀ t, centerAction (u t) (v t) = centerAction a b) :
    ∃ t, u t = a ∧ v t = b := by
  have project (c d : ℝ) : ∃ t, d * u t - c * v t = 0 ∧
      ∀ s, c * u s + d * v s ≤ c * u t + d * v t := by
    let f := fun t => c * u t + d * v t
    have hp : Function.Periodic f T := fun t => by simp only [f, hu t, hv t]
    have hf (t) : ∃ ω : ℝ, ω ≠ 0 ∧ HasDerivAt f (ω * (d * u t - c * v t)) t := by
      obtain ⟨ω, hω, h₁, h₂⟩ := hd t
      refine ⟨ω, hω, ?_⟩
      exact ((h₁.const_mul c).add (h₂.const_mul d)).congr_deriv (by ring)
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => by
      obtain ⟨_, _, h⟩ := hf t
      exact h.continuousAt
    obtain ⟨t, ht, hm⟩ := periodic_max hT hp hc
    obtain ⟨ω, hω, h⟩ := hf t
    exact ⟨t, (mul_eq_zero.mp (ht.hasDerivAt_eq_zero h)).resolve_left hω, hm⟩
  obtain ⟨s, hs, _⟩ := project (-b) a
  obtain ⟨t, ht, hm⟩ := project a b
  rw [neg_mul, sub_neg_eq_add] at hs
  have hn := hs.symm.le.trans (hm s)
  have hrad : u t ^ 2 + v t ^ 2 = a ^ 2 + b ^ 2 := by
    have h := hr t
    unfold centerAction at h
    linarith only [h]
  have he : a * u t + b * v t = a ^ 2 + b ^ 2 := by
    apply (sq_eq_sq₀ hn (add_nonneg (sq_nonneg a) (sq_nonneg b))).mp
    calc
      _ = (a ^ 2 + b ^ 2) * (u t ^ 2 + v t ^ 2) - (b * u t - a * v t) ^ 2 := by ring
      _ = _ := by rw [hrad, ht]; ring
  have hz : (u t - a) ^ 2 + (v t - b) ^ 2 = 0 := by linarith only [hrad, he]
  obtain ⟨h₁, h₂⟩ := sq_add_sq_eq_zero.mp hz
  exact ⟨t, sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

variable {m E T : ℝ} {U P : Set Phase} {γ : ℝ → Phase} (c : SaddleChart m U)

/-- Both hyperbolic coordinates vanish on a confined periodic solution. -/
theorem center_of_periodic (hγ : Solution m E γ) (hU : ∀ t, γ t ∈ U)
    (hT : 0 < T) (hp : Function.Periodic γ T) (s : ℝ) :
    c.x (γ s) = 0 ∧ c.y (γ s) = 0 := by
  constructor
  · refine periodic_mode_eq_zero hT (hp.comp c.x) ?_ s
    intro t
    obtain ⟨a, _, ha, _, hx, _⟩ := c.saddle _ (hU t)
    exact ⟨a, ha, hx.along (hγ t)⟩
  · refine periodic_mode_eq_zero hT (hp.comp c.y) ?_ s
    intro t
    obtain ⟨_, b, _, hb, _, hy⟩ := c.saddle _ (hU t)
    exact ⟨b, hb, hy.along (hγ t)⟩

/-- On the center plane a single physical energy determines a single action. -/
theorem action_eq_of_energy_eq {z w : Phase} (hz : z ∈ U) (hw : w ∈ U)
    (hzx : c.x z = 0) (hzy : c.y z = 0) (hwx : c.x w = 0) (hwy : c.y w = 0)
    (he : H m z = H m w) :
    centerAction (c.u z) (c.v z) = centerAction (c.u w) (c.v w) := by
  exact le_antisymm
    (le_of_not_gt fun h => he.not_gt (c.energy w hw hwx hwy z hz hzx hzy h))
    (le_of_not_gt fun h => he.not_lt (c.energy z hz hzx hzy w hw hwx hwy h))

/-- A periodic orbit contained in the chart fills the entire central energy slice. -/
theorem periodicOrbit_eq (ho : PeriodicOrbit m E P) (hP : P ⊆ U) :
    P = {z ∈ U | c.x z = 0 ∧ c.y z = 0 ∧ H m z = E} := by
  obtain ⟨γ, hγ, rfl, ⟨T, hT, hp⟩, _⟩ := ho
  have hU (t) := hP (mem_range_self (f := γ) t)
  have hc := c.center_of_periodic hγ hU hT hp
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨hU t, (hc t).1, (hc t).2, (hγ t).2.1⟩
  rintro z ⟨hz, hx, hy, he⟩
  have ha (t : ℝ) := c.action_eq_of_energy_eq (hU t) hz (hc t).1 (hc t).2 hx hy
    ((hγ t).2.1.trans he.symm)
  obtain ⟨t, hu, hv⟩ := rotation_hits (a := c.u z) (b := c.v z) hT
    (hp.comp c.u) (hp.comp c.v) (fun s => by
      obtain ⟨ω, hω, h₁, h₂⟩ := c.rotation _ (hU s) (hc s).1 (hc s).2
      exact ⟨ω, hω, h₁.along (hγ s), h₂.along (hγ s)⟩)
    ha
  exact ⟨t, c.inj (hU t) hz (Prod.ext
    (Prod.ext ((hc t).1.trans hx.symm) ((hc t).2.trans hy.symm)) (Prod.ext hu hv))⟩

include c in
/-- Uniqueness at fixed energy among periodic orbits contained in the chart. -/
theorem periodicOrbit_unique {Q : Set Phase} (ho : PeriodicOrbit m E P) (hP : P ⊆ U)
    (ho' : PeriodicOrbit m E Q) (hQ : Q ⊆ U) : P = Q :=
  (c.periodicOrbit_eq ho hP).trans (c.periodicOrbit_eq ho' hQ).symm

end SaddleChart

/-- Local isolation in the physical ball, with no claim about orbits leaving it. -/
theorem SaddleBlock.isNeck {p : Param} {N : Set Phase} (h : SaddleBlock p N) :
    IsNeck p N := by
  obtain ⟨ho, r, hr, hN, U, hU, ⟨c⟩⟩ := h
  refine ⟨r, hr, hN, fun Q hQ hB => ?_⟩
  exact c.periodicOrbit_unique hQ (hB.trans hU) ho (hN.trans hU)

end Neck
