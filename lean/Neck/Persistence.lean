-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Section

@[expose] public section
noncomputable section
open Filter Topology
namespace Neck

variable {X : Type*} [MetricSpace X]

/-- Each transverse crossing admits jointly C¹ families of the two traces
through its point. The new parametrizations may differ from the witnesses
of the crossing. The trace conditions hold separately near the base point. -/
def TransportFamily (s : Param → Sections X) (p : Param) : Prop :=
  ∀ j f g a, (s p).OutTrace j f a → (s p).InTrace j g a → f a = g a →
    DifferentiableAt ℝ f a → DifferentiableAt ℝ g a → Sections.Wedge f g a ≠ 0 →
    ∃ (b : ℝ) (F G : Param → ℝ → Param),
      F p b = f a ∧ G p b = g a ∧
      ContDiffAt ℝ 1 (Function.uncurry F) (p, b) ∧
      ContDiffAt ℝ 1 (Function.uncurry G) (p, b) ∧
      Sections.Wedge (F p) (G p) b ≠ 0 ∧
      ∀ᶠ z : Param × ℝ in 𝓝 (p, b),
        (s z.1).OutTrace j (F z.1) z.2 ∧ (s z.1).InTrace j (G z.1) z.2

private theorem wedge_eq_deriv {f g : ℝ → Param} {b : ℝ}
    (hf : DifferentiableAt ℝ f b) (hg : DifferentiableAt ℝ g b) :
    Sections.Wedge f g b =
      (deriv f b).1 * (deriv g b).2 - (deriv f b).2 * (deriv g b).1 := by
  rw [(hf.fst.hasDerivAt.prodMk hf.snd.hasDerivAt).deriv,
    (hg.fst.hasDerivAt.prodMk hg.snd.hasDerivAt).deriv]
  rfl

private theorem transverse_isInvertible {L : Param →L[ℝ] Param} {u v : Param}
    (hL : ∀ z : Param, L z = z.1 • u - z.2 • v)
    (h : u.1 * v.2 - u.2 * v.1 ≠ 0) : L.IsInvertible := by
  have hk : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change L z = 0 at hz
    rw [hL] at hz
    have h₁ : z.1 * u.1 - z.2 * v.1 = 0 := congrArg Prod.fst hz
    have h₂ : z.1 * u.2 - z.2 * v.2 = 0 := congrArg Prod.snd hz
    apply Prod.ext
    · change z.1 = 0
      apply mul_left_cancel₀ h
      linear_combination v.2 * h₁ - v.1 * h₂
    · change z.2 = 0
      apply mul_left_cancel₀ h
      linear_combination u.2 * h₁ - u.1 * h₂
  exact ⟨ContinuousLinearEquiv.ofBijective L hk
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk), rfl⟩

private theorem slice_diff {F : Param → ℝ → Param} {p : Param} {b : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (p, b)) :
    DifferentiableAt ℝ (F p) b :=
  (hF.differentiableAt one_ne_zero).comp b (hasFDerivAt_prodMk_right p b).differentiableAt

private theorem continuousAt_slice_deriv {F : Param → ℝ → Param} {p : Param} {b : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (p, b)) :
    ContinuousAt (fun z : Param × ℝ => deriv (F z.1) z.2) (p, b) := by
  have hc : ContDiffAt ℝ 1
      (Function.uncurry (fun z : Param × ℝ => F z.1)) ((p, b), b) :=
    hF.comp ((p, b), b) (f := fun z => (z.1.1, z.2)) (by fun_prop)
  have hd : ContDiffAt ℝ 0 (fun z : Param × ℝ => fderiv ℝ (F z.1) z.2) (p, b) :=
    hc.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  exact hd.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))

/-- At a transverse meeting, the two curve parameters solving the
intersection equation can be chosen jointly C¹ in the external parameter. -/
theorem exists_contDiffAt_intersection {F G : Param → ℝ → Param} {p : Param} {b : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (p, b))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (p, b))
    (he : F p b = G p b) (hw : Sections.Wedge (F p) (G p) b ≠ 0) :
    ∃ u : Param → Param, u p = (b, b) ∧ ContDiffAt ℝ 1 u p ∧
      ∀ᶠ q in 𝓝 p, F q (u q).1 = G q (u q).2 := by
  let H : Param × Param → Param := fun z => F z.1 z.2.1 - G z.1 z.2.2
  have hH : ContDiffAt ℝ 1 H (p, (b, b)) :=
    (hF.fun_comp (p, (b, b)) (f := fun z => (z.1, z.2.1)) (by fun_prop)).sub
      (hG.fun_comp (p, (b, b)) (f := fun z => (z.1, z.2.2)) (by fun_prop))
  have hi : (fderiv ℝ H (p, (b, b)) ∘L .inr ℝ Param Param).IsInvertible := by
    have hf := slice_diff hF
    have hg := slice_diff hG
    rw [wedge_eq_deriv hf hg] at hw
    refine transverse_isInvertible ?_ hw
    -- Compute the derivative with the external parameter fixed.
    have hd := (hH.differentiableAt one_ne_zero).hasFDerivAt.comp (b, b)
      (hasFDerivAt_prodMk_right p (b, b))
    have hs := (hf.hasFDerivAt.comp (b, b) hasFDerivAt_fst).sub
      (hg.hasFDerivAt.comp (b, b) hasFDerivAt_snd)
    rw [hd.unique hs]
    intro z
    change fderiv ℝ (F p) b z.1 - fderiv ℝ (G p) b z.2 = _
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv]
  refine ⟨hH.implicitFunction one_ne_zero hi, hH.implicitFunction_apply_self one_ne_zero hi,
    hH.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  filter_upwards [hH.eventually_apply_implicitFunction one_ne_zero hi] with q hq
  exact sub_eq_zero.mp (hq.trans (sub_eq_zero.mpr he))

-- Translate the two curve parameters independently, including the lifts
-- and their times in the trace witnesses.
private theorem crossing_of_intersection {s : Sections X} {j : Bool}
    {f g : ℝ → Param} {x y : ℝ} (ho : s.OutTrace j f x) (hi : s.InTrace j g y)
    (he : f x = g y) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (hw : (deriv f x).1 * (deriv g y).2 - (deriv f x).2 * (deriv g y).1 ≠ 0) :
    s.Crossing := by
  have hs (a : ℝ) : ContinuousAt (fun t => a + t) 0 := by fun_prop
  have ht (a : ℝ) : Tendsto (fun t => a + t) (𝓝 0) (𝓝 a) := by
    simpa using (hs a).tendsto
  have df : HasDerivAt (fun t => f (x + t)) (deriv f x) 0 :=
    HasDerivAt.comp_const_add x 0 (by simpa using hf.hasDerivAt)
  have dg : HasDerivAt (fun t => g (y + t)) (deriv g y) 0 :=
    HasDerivAt.comp_const_add y 0 (by simpa using hg.hasDerivAt)
  refine ⟨j, fun t => f (x + t), fun t => g (y + t), 0, ?_, ?_, by simpa using he,
    df.differentiableAt, dg.differentiableAt, ?_⟩
  · obtain ⟨a, A, ha, hA, h⟩ := ho
    exact ⟨fun t => a (x + t), fun t => A (x + t), ha.comp_of_eq (hs x) (add_zero x),
      hA.comp_of_eq (hs x) (add_zero x), (ht x).eventually h⟩
  · obtain ⟨a, A, ha, hA, h⟩ := hi
    exact ⟨fun t => a (y + t), fun t => A (y + t), ha.comp_of_eq (hs y) (add_zero y),
      hA.comp_of_eq (hs y) (add_zero y), (ht y).eventually h⟩
  · rw [wedge_eq_deriv df.differentiableAt dg.differentiableAt, df.deriv, dg.deriv]
    exact hw

/-- One pair of transverse C¹ trace families suffices for persistence.
The two curve parameters can move independently. -/
theorem crossing_persists_of_traces {s : Param → Sections X} {p : Param}
    {j : Bool} {F G : Param → ℝ → Param} {b : ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (p, b))
    (hG : ContDiffAt ℝ 1 (Function.uncurry G) (p, b))
    (he : F p b = G p b) (htr : Sections.Wedge (F p) (G p) b ≠ 0)
    (htrace : ∀ᶠ z : Param × ℝ in 𝓝 (p, b),
      (s z.1).OutTrace j (F z.1) z.2 ∧ (s z.1).InTrace j (G z.1) z.2) :
    ∀ᶠ q in 𝓝 p, (s q).Crossing := by
  obtain ⟨u, hu, hu', hmeet⟩ := exists_contDiffAt_intersection hF hG he htr
  have hlim : Tendsto u (𝓝 p) (𝓝 (b, b)) := by
    rw [← hu]
    exact hu'.continuousAt
  have hx := tendsto_id.prodMk_nhds hlim.fst_nhds
  have hy := tendsto_id.prodMk_nhds hlim.snd_nhds
  -- Evaluate the tangent vectors at the two moving curve parameters.
  have dF := (continuousAt_slice_deriv hF).tendsto.comp hx
  have dG := (continuousAt_slice_deriv hG).tendsto.comp hy
  have hdet := (dF.fst_nhds.mul dG.snd_nhds).sub (dF.snd_nhds.mul dG.fst_nhds)
  rw [wedge_eq_deriv (slice_diff hF) (slice_diff hG)] at htr
  filter_upwards [hmeet, hx.eventually htrace, hy.eventually htrace,
    hx.eventually (hF.eventually (by simp)), hy.eventually (hG.eventually (by simp)),
    hdet.eventually_ne htr] with q hq hox hiy hFx hGy hne
  exact crossing_of_intersection hox.1 hiy.2 hq (slice_diff hFx) (slice_diff hGy) hne

/-- A transverse crossing persists under local C¹ transport of the traces. -/
theorem crossing_persists {s : Param → Sections X} {p : Param}
    (ht : TransportFamily s p) (hc : (s p).Crossing) :
    ∀ᶠ q in 𝓝 p, (s q).Crossing := by
  obtain ⟨j, f, g, a, ho, hi, he, hf, hg, hw⟩ := hc
  obtain ⟨b, F, G, hfp, hgp, hF, hG, htr, htrace⟩ := ht j f g a ho hi he hf hg hw
  exact crossing_persists_of_traces hF hG (hfp.trans (he.trans hgp.symm)) htr htrace

/-- When trace transport is available at each parameter, the crossing locus is open. -/
theorem isOpen_crossing {s : Param → Sections X} (ht : ∀ p, TransportFamily s p) :
    IsOpen {p | (s p).Crossing} :=
  isOpen_iff_mem_nhds.mpr fun p hc => crossing_persists (ht p) hc

end Neck
