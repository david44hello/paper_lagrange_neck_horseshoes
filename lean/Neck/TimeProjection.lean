-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Neck.Defs
public import Neck.Atlas

@[expose] public section
noncomputable section
namespace Neck

open Filter Topology
namespace Sections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Project an ambient equation onto as many coordinates as there are unknowns.
Every nearby solution of the original equation lies on the resulting C¹ graph. -/
private theorem implicit_projection {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : ℝ × F → E} {x : ℝ} {y : F} {L : F →L[ℝ] E}
    (hH : ContDiffAt ℝ 1 H (x, y)) (hd : HasFDerivAt (fun w => H (x, w)) L y)
    (hi : Function.Injective L) :
    ∃ g : ℝ → F, ContDiffAt ℝ 1 g x ∧
      ∀ᶠ q in 𝓝 (x, y), H q = H (x, y) → g q.1 = q.2 := by
  -- Invert on the finite-dimensional range, then extend by Hahn–Banach.
  have hr : Function.Injective L.rangeRestrict :=
    fun _ _ he => hi (congrArg Subtype.val he)
  obtain ⟨u, hu⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hr
  obtain ⟨P, hP⟩ := u.exist_extension_of_finiteDimensional_range
  rw [hP] at hu
  have hp : ContDiffAt ℝ 1 (P ∘ H) (x, y) := P.contDiff.contDiffAt.comp _ hH
  have hinv : (fderiv ℝ (P ∘ H) (x, y) ∘L .inr ℝ ℝ F).IsInvertible := by
    rw [← fderiv_vertical (hp.differentiableAt one_ne_zero)]
    refine ⟨ContinuousLinearEquiv.refl ℝ F, ?_⟩
    exact (ContinuousLinearMap.ext fun w => (hu w).symm).trans
      (P.hasFDerivAt.comp y hd).fderiv.symm
  refine ⟨hp.implicitFunction one_ne_zero hinv, hp.contDiffAt_implicitFunction one_ne_zero hinv, ?_⟩
  filter_upwards [hp.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with q hq he
  exact hq.mp (congrArg P he)

variable {X : Type*} [MetricSpace X] {s : Sections X}

/-- Near a transverse visit to the annulus, the departure angle determines
the flight time differentiably. Only the departing flow surface needs joint C¹
regularity in angle and time. -/
theorem Strip.localClock (a : Strip s E)
    (hs : ContDiff ℝ 1 (fun p : Param => a.r.Φ p.2 (a.r.e (s.depart p.1)))) :
    s.LocalClock := by
  intro x t θ v hv hhit
  let z : Param := (θ, v)
  let χ := a.r.e ∘ s.chart false
  let B := fun p : Param => a.r.Φ p.2 (a.r.e (s.depart p.1))
  have hit (p w : Param) (h : s.flow p.2 (s.depart p.1) = s.chart false w) : B p = χ w :=
    (a.r.extension _ _).trans (congrArg a.r.e h)
  have he := hit (x, t) z hhit
  have ht : HasDerivAt (fun u => B (x, u)) (a.r.R (χ z)) t := by
    rw [← he]
    exact (a.r.invariant t x 0).velocity
  have hc : ContDiffAt ℝ 1 χ z := (a.smooth z hv).of_le (by norm_num)
  obtain ⟨_, hreg⟩ := a.regular z hv
  let H := fun q : ℝ × ℝ × Param => B (q.1, q.2.1) - χ q.2.2
  have hH : ContDiffAt ℝ 1 H (x, t, z) :=
    (hs.contDiffAt.fun_comp (x, t, z) (f := fun q => (q.1, q.2.1)) (by fun_prop)).sub
      (hc.fun_comp (x, t, z) (f := fun q => q.2.2) (by fun_prop))
  have hd := (ht.hasFDerivAt.comp (t, z) hasFDerivAt_fst).sub
    ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp (t, z) hasFDerivAt_snd)
  obtain ⟨g, hg, hloc⟩ := implicit_projection hH hd (by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨c, w⟩ hw
    change c • a.r.R (χ z) - fderiv ℝ χ z w = 0 at hw
    obtain ⟨hw₀, hc₀⟩ := hreg.independent (sub_eq_zero.mp hw).symm
    exact Prod.ext hc₀ hw₀)
  refine ⟨fun u => (g u).1, (hg.differentiableAt one_ne_zero).fst, ?_⟩
  have hp : Tendsto (fun q : Param × Param => (q.1.1, q.1.2, q.2))
      (𝓝 ((x, t), z)) (𝓝 (x, t, z)) :=
    (show Continuous (fun q : Param × Param => (q.1.1, q.1.2, q.2)) by fun_prop).continuousAt
  filter_upwards [hp.eventually hloc] with q hq h
  have hz : H (q.1.1, q.1.2, q.2) = H (x, t, z) := by
    change B q.1 - χ q.2 = B (x, t) - χ z
    rw [hit _ _ h, he, sub_self, sub_self]
  exact congrArg Prod.fst (hq hz).symm

end Sections
end Neck
