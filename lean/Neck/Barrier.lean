-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

namespace SaddleSurface
variable {m : ℝ} {D : Set Phase} {q : Phase → Param}

/-- At a point of D with nonzero coordinate pair and nonnegative product, the level tangent
with projected components (v,u) increases the product strictly. The
flow component contributes zero to the derivative. -/
theorem not_maximum (h : SaddleSurface m D q) {z : Phase}
    (hz : z ∈ D) (hq : q z ≠ 0) (hp : 0 ≤ (q z).1 * (q z).2) :
    ¬ IsMaxOn (fun y => (q y).1 * (q y).2) D z := by
  intro hmax
  obtain ⟨hd, a, he⟩ := h.normal z hz
  obtain ⟨w,hw,hw'⟩ := h.rank z hz hp ((q z).2,(q z).1)
  obtain ⟨t,γ,h₀,hγ,hD⟩ := h.transverse z hz hq w hw
  have hqγ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h₀.symm
  rw [map_sub,map_smul,hw',he] at hqγ
  have hi : IsLocalMax (fun s => (q (γ s)).1 * (q (γ s)).2) 0 := by
    filter_upwards [hD] with s hs
    rw [h₀]
    exact hmax hs
  have hd₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hqγ
  have hd₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hqγ
  have zero := hi.hasDerivAt_eq_zero (hd₁.mul hd₂)
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h₀] at zero
  have sq : (q z).1 ^ 2 + (q z).2 ^ 2 = 0 := by linarith only [zero]
  exact hq (Prod.ext (sq_add_sq_eq_zero.mp sq).1 (sq_add_sq_eq_zero.mp sq).2)

/-- Compactness first excludes positive values anywhere on the sphere.
A zero product at a nonzero coordinate pair would also be a maximum. -/
theorem negative (h : SaddleSurface m D q) (hc : IsCompact D)
    {z : Phase} (hz : z ∈ D) (hq : q z ≠ 0) : (q z).1 * (q z).2 < 0 := by
  let I := fun y => (q y).1 * (q y).2
  have hd : ContinuousOn q D :=
    fun x hx => (h.normal x hx).1.continuousAt.continuousWithinAt
  obtain ⟨w, hw, hm⟩ := hc.exists_isMaxOn ⟨z,hz⟩ (hd.fst.mul hd.snd)
  have upper : I w ≤ 0 := by
    by_contra! hp
    have hn : q w ≠ 0 := by
      intro he
      simp [I,he] at hp
    exact h.not_maximum hw hn hp.le hm
  by_contra! hp
  exact h.not_maximum hz hq hp (fun y hy => (hm hy).trans (upper.trans hp))

end SaddleSurface
end Neck
