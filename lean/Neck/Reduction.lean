-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Section
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

theorem differentiableAt_H {m : ℝ} {x : Phase} (h : Regular m x) : DifferentiableAt ℝ (H m) x := by
  have hr (c) (hc : 0 < radius c x.1) :
      DifferentiableAt ℝ (fun y : Phase => radius c y.1) x := by
    have hn : (x.1.1 - c)^2 + x.1.2^2 ≠ 0 := (Real.sqrt_pos.mp hc).ne'
    unfold radius
    exact DifferentiableAt.sqrt (by fun_prop) hn
  have ha := hr _ h.1
  have hb := hr _ h.2
  have ha' := (show DifferentiableAt ℝ (fun _ : Phase => 1-m) x by fun_prop).mul (ha.inv h.1.ne')
  have hb' := (show DifferentiableAt ℝ (fun _ : Phase => m) x by fun_prop).mul (hb.inv h.2.ne')
  have hq : DifferentiableAt ℝ (fun y : Phase =>
      (y.2.1^2 + y.2.2^2) / 2 + y.1.2 * y.2.1 - y.1.1 * y.2.2) x := by fun_prop
  unfold H
  simp only [div_eq_mul_inv] at hq ⊢
  exact (hq.sub ha').sub hb'

variable {m E : ℝ} {x u v : Phase} {P C orbit : Set Phase}

theorem HalfFamily.tangent {b : Bool} {F : ℝ → ℝ → Phase} (h : HalfFamily m E P b F)
    (hx : F 0 0 = x) (hd : HasDerivAt (fun t => F t 0) v 0) :
    fderiv ℝ (H m) x v = 0 := by
  subst x
  obtain ⟨δ, hδ, hs, _⟩ := h
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have he (t) (ht : t ∈ Ioo (-δ) δ) := hs t ht 0 (by simp)
  have hH := (differentiableAt_H (he 0 h₀).1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd rfl
  have hconst : (fun t : ℝ => E) =ᶠ[𝓝 0] H m ∘ (fun t => F t 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht using (he t ht).2.1.symm
  exact hH.unique ((hasDerivAt_const _ E).congr_of_eventuallyEq hconst.symm)

theorem AlongFlow.determinant {π : Phase → Param} (hk : AlongFlow m x π)
    (hu : fderiv ℝ (H m) x u = 0) (hv : fderiv ℝ (H m) x v = 0)
    (hi : LinearIndependent ℝ ![field m x, u, v]) :
    let D := fderiv ℝ π x
    (D u).1 * (D v).2 - (D u).2 * (D v).1 ≠ 0 := by
  let D := fderiv ℝ π x
  have hi' (a b : ℝ) (h : a • D u + b • D v = 0) : a = 0 ∧ b = 0 := by
    obtain ⟨k,hk'⟩ := hk (a • u + b • v) (by simp [hu,hv]) (by rw [map_add, map_smul, map_smul]; exact h)
    have hz : ∑ i : Fin 3, ![-k,a,b] i • ![field m x,u,v] i = (0 : Phase) := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_assoc]
      change -k • field m x + (a • u + b • v) = 0
      rw [hk', neg_smul, neg_add_cancel]
    have he := Fintype.linearIndependent_iff.mp hi _ hz
    exact ⟨he 1,he 2⟩
  change (D u).1 * (D v).2 - (D u).2 * (D v).1 ≠ 0
  intro hz
  have h₁ := hi' (D v).1 (-(D u).1) (by
    ext <;> simp <;> nlinarith)
  have h₂ := hi' (D v).2 (-(D u).2) (by
    ext <;> simp <;> nlinarith)
  have hv' : D v = 0 := Prod.ext h₁.1 h₂.1
  exact one_ne_zero (hi' 0 1 (by simp [hv'])).2

end Neck
