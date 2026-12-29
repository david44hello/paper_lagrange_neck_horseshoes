-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Section

@[expose] public section
noncomputable section
namespace Neck
namespace Sections

/-- A coordinate change with injective derivative preserves a transverse intersection. -/
theorem Wedge.comp_ne_zero {f g : ℝ → Param} {a : ℝ} {L : Param → Param}
    (he : f a = g a) (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (hL : DifferentiableAt ℝ L (f a)) (hD : Function.Injective (fderiv ℝ L (f a)))
    (hw : Wedge f g a ≠ 0) : Wedge (L ∘ f) (L ∘ g) a ≠ 0 := by
  have coords {p : ℝ → Param} {u : Param} (hp : HasDerivAt p u a) :
      deriv (fun t => (p t).1) a = u.1 ∧ deriv (fun t => (p t).2) a = u.2 :=
    ⟨((hasFDerivAt_fst (𝕜 := ℝ) (p := p a)).comp_hasDerivAt a hp).deriv,
     ((hasFDerivAt_snd (𝕜 := ℝ) (p := p a)).comp_hasDerivAt a hp).deriv⟩
  have wedge_eq {p q : ℝ → Param} {u v : Param} (hp : HasDerivAt p u a)
      (hq : HasDerivAt q v a) : Wedge p q a = u.1 * v.2 - u.2 * v.1 := by
    rw [Wedge, (coords hp).1, (coords hp).2, (coords hq).1, (coords hq).2]
  rw [wedge_eq hf.hasDerivAt hg.hasDerivAt] at hw
  rw [wedge_eq (hL.hasFDerivAt.comp_hasDerivAt a hf.hasDerivAt)
    (hL.hasFDerivAt.comp_hasDerivAt_of_eq a hg.hasDerivAt he)]
  let D := fderiv ℝ L (f a)
  let u := deriv f a
  let v := deriv g a
  -- Pull back a linear relation and take its determinant with v.
  have independent (x y : ℝ) (h : x • D u = y • D v) : x = 0 := by
    have h' : x • u = y • v := hD (by rw [map_smul, map_smul]; exact h)
    have h₁ : x * u.1 = y * v.1 := congrArg Prod.fst h'
    have h₂ : x * u.2 = y * v.2 := congrArg Prod.snd h'
    by_contra hx
    apply mul_ne_zero hx hw
    linear_combination v.2 * h₁ - v.1 * h₂
  intro h
  have hdet : (D u).1 * (D v).2 = (D u).2 * (D v).1 := sub_eq_zero.mp h
  have hv : D v = 0 := by
    apply Prod.ext
    · apply independent (D v).1 (D u).1
      exact Prod.ext (mul_comm _ _) ((mul_comm _ _).trans hdet.symm)
    · apply independent (D v).2 (D u).2
      exact Prod.ext ((mul_comm _ _).trans hdet) (mul_comm _ _)
  have hv' : deriv g a = 0 := hD (hv.trans (map_zero D).symm)
  apply hw
  simp [hv']

end Sections
end Neck
