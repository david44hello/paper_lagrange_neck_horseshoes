-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Neck

/-! Analytic implicit functions on real or complex Banach spaces.
Mathlib's implicit function theorem includes order `ω`. The identity
`ContDiffAt.implicitFunction_def` relates its analytic branch to the one
constructed from a strict Fréchet derivative. -/

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Joint analyticity of the inverse parametrized by the two components
of an implicit function datum. -/
theorem _root_.ImplicitFunctionData.analyticAt_implicitFunction
    {D : ImplicitFunctionData 𝕜 E F G}
    (h₁ : AnalyticAt 𝕜 D.leftFun D.pt) (h₂ : AnalyticAt 𝕜 D.rightFun D.pt) :
    AnalyticAt 𝕜 D.implicitFunction.uncurry (D.prodFun D.pt) :=
  (D.contDiffAt_implicitFunction (h₁.contDiffAt (n := ω)) h₂.contDiffAt (by simp)).analyticAt

variable {f : E × F → G} {p : E × F}

/-- The canonical branch solving `f (x, y) = f p` is analytic at `p.1`
when the partial derivative with respect to `y` is invertible at `p`. -/
theorem _root_.HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain
    {L : E × F →L[𝕜] G} (hd : HasStrictFDerivAt f L p)
    (hi : (L ∘L .inr 𝕜 E F).IsInvertible) (ha : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (hd.implicitFunctionOfProdDomain hi) p.1 := by
  obtain rfl := hd.hasFDerivAt.fderiv
  have h := (ha.contDiffAt (n := ω)).contDiffAt_implicitFunction (by simp) hi
  rw [ContDiffAt.implicitFunction_def] at h
  exact h.analyticAt

/-- The level set through `p` is locally the graph of a single analytic
branch. The equation along the branch is also stated as a germ in `E`. -/
theorem exists_analyticAt_implicit (ha : AnalyticAt 𝕜 f p)
    (hi : (fderiv 𝕜 f p ∘L .inr 𝕜 E F).IsInvertible) :
    ∃ g : E → F, AnalyticAt 𝕜 g p.1 ∧ g p.1 = p.2 ∧
      (∀ᶠ x in 𝓝 p.1, f (x, g x) = f p) ∧
      ∀ᶠ q in 𝓝 p, f q = f p ↔ g q.1 = q.2 := by
  have hd := ha.hasStrictFDerivAt
  have hgraph := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  exact ⟨_, hd.analyticAt_implicitFunctionOfProdDomain hi ha, hgraph.self_of_nhds.mp rfl,
    hd.eventually_apply_implicitFunctionOfProdDomain hi, hgraph⟩

/-- Open product neighborhoods on which the implicit branch is analytic,
stays in the vertical neighborhood, and describes the entire level set. -/
theorem exists_analyticOnNhd_implicit (ha : AnalyticAt 𝕜 f p)
    (hi : (fderiv 𝕜 f p ∘L .inr 𝕜 E F).IsInvertible) :
    ∃ (g : E → F) (U : Set E) (V : Set F), IsOpen U ∧ p.1 ∈ U ∧ IsOpen V ∧ p.2 ∈ V ∧
      AnalyticOnNhd 𝕜 g U ∧ g p.1 = p.2 ∧ MapsTo g U V ∧
      ∀ x ∈ U, ∀ y ∈ V, f (x, y) = f p ↔ g x = y := by
  obtain ⟨g, hg, hp, _, hgraph⟩ := exists_analyticAt_implicit ha hi
  obtain ⟨W, V, hW, hpW, hV, hpV, hWV⟩ := mem_nhds_prod_iff'.mp hgraph
  have hpre : g ⁻¹' V ∈ 𝓝 p.1 :=
    hg.continuousAt.preimage_mem_nhds (hV.mem_nhds (hp.symm ▸ hpV))
  obtain ⟨U, hU, ho, hpU⟩ := mem_nhds_iff.mp
    (inter_mem (hW.mem_nhds hpW) (inter_mem hpre hg.eventually_analyticAt))
  exact ⟨g, U, V, ho, hpU, hV, hpV, fun _ hx => (hU hx).2.2, hp, fun _ hx => (hU hx).2.1,
    fun x hx y hy => hWV (a := (x, y)) ⟨(hU hx).1, hy⟩⟩

/-- A continuous local solution on a fixed level agrees locally with the
analytic branch through its value. Continuity is only needed at `x`. -/
theorem analyticAt_of_implicit {g : E → F} {x : E} {z : G}
    (ha : AnalyticAt 𝕜 f (x, g x))
    (hi : (fderiv 𝕜 f (x, g x) ∘L .inr 𝕜 E F).IsInvertible)
    (hc : ContinuousAt g x) (hz : ∀ᶠ t in 𝓝 x, f (t, g t) = z) :
    AnalyticAt 𝕜 g x := by
  obtain ⟨ψ, hψ, _, _, hgraph⟩ := exists_analyticAt_implicit ha hi
  apply hψ.congr
  filter_upwards [hz, (continuousAt_id.prodMk hc).tendsto.eventually hgraph] with t ht hiff
  exact hiff.mp (ht.trans hz.self_of_nhds.symm)

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
/-- Identify the derivative of a vertical slice with the linear map
appearing in the product-domain implicit function theorem. -/
theorem fderiv_vertical (hf : DifferentiableAt 𝕜 f p) :
    fderiv 𝕜 (fun y => f (p.1, y)) p.2 = fderiv 𝕜 f p ∘L .inr 𝕜 E F :=
  (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

omit [CompleteSpace E] in
/-- For a scalar equation the invertibility condition follows from the
ordinary derivative of the vertical slice. -/
theorem isInvertible_inr_of_deriv_ne_zero {q : E × 𝕜} {h : E × 𝕜 → 𝕜}
    (ha : AnalyticAt 𝕜 h q) (hy : deriv (fun y => h (q.1, y)) q.2 ≠ 0) :
    (fderiv 𝕜 h q ∘L .inr 𝕜 E 𝕜).IsInvertible := by
  rw [← fderiv_vertical ha.differentiableAt]
  exact ⟨_, ((differentiableAt_of_deriv_ne_zero hy).hasDerivAt.hasFDerivAt_equiv hy).fderiv.symm⟩

/-- A simple scalar root varies analytically with a Banach space parameter. -/
theorem _root_.AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    {f : E × 𝕜 → 𝕜} {p : E × 𝕜} (ha : AnalyticAt 𝕜 f p) (hp : f p = 0)
    (hy : deriv (fun y => f (p.1, y)) p.2 ≠ 0) :
    ∃ g : E → 𝕜, AnalyticAt 𝕜 g p.1 ∧ g p.1 = p.2 ∧
      (∀ᶠ x in 𝓝 p.1, f (x, g x) = 0) ∧
      ∀ᶠ q in 𝓝 p, f q = 0 ↔ g q.1 = q.2 := by
  simpa only [hp] using exists_analyticAt_implicit ha (isInvertible_inr_of_deriv_ne_zero ha hy)

/-- A continuous choice of simple scalar roots is analytic at the base point. -/
theorem analyticAt_of_implicit_scalar {f : E × 𝕜 → 𝕜} {g : E → 𝕜} {x : E}
    (ha : AnalyticAt 𝕜 f (x, g x)) (hy : deriv (fun y => f (x, y)) (g x) ≠ 0)
    (hc : ContinuousAt g x) (hz : ∀ᶠ t in 𝓝 x, f (t, g t) = 0) :
    AnalyticAt 𝕜 g x :=
  analyticAt_of_implicit ha (isInvertible_inr_of_deriv_ne_zero ha hy) hc hz

end Neck
