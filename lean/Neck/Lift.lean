-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

/-- A lift of an injective circle map on a subarc cannot travel more than one turn. -/
theorem lift_turn_bound {a b L : ℝ} (hL : 0 < L) (hab : a ≤ b) (hba : b - a ≤ L)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Icc a b))
    (hi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → y - x < L → |f y - f x| ≠ L) :
    |f b - f a| ≤ L := by
  by_contra! h
  have hcont := (hc.sub (continuousOn_const (c := f a))).abs
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hab hcont
    (show L ∈ Ioo |f a - f a| |f b - f a| from ⟨by simpa, h⟩)
  exact hi a (left_mem_Icc.mpr hab) t (Ioo_subset_Icc_self ht) ht.1
    ((sub_lt_sub_right ht.2 a).trans_le hba) he

/-- A primitive of a periodic form has bounded increments over one turn. -/
theorem primitive_turn_bound {L : ℝ} (hL : 0 < L) (A : ℝ → ℝ) (hc : Continuous A)
    (J : ℝ) (hJ : ∀ x, A (x + L) = A x + J) :
    ∃ C : ℝ, ∀ x y : ℝ, |x - y| ≤ L → |A x - A y| ≤ C := by
  let F (p : ℝ × ℝ) := |A (p.1 + p.2) - A p.1|
  have hf : Continuous F :=
    ((hc.comp (continuous_fst.add continuous_snd)).sub (hc.comp continuous_fst)).abs
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := L)).prod
    (isCompact_Icc (a := -L) (b := L))).bddAbove_image hf.continuousOn
  refine ⟨C, fun x y hxy => ?_⟩
  have hp : Function.Periodic (fun t => F (t,x-y)) L := by
    intro t
    unfold F
    dsimp
    rw [add_right_comm t L, hJ, hJ, add_sub_add_right_eq_sub]
  obtain ⟨z, hz, he⟩ := hp.exists_mem_Ico₀ hL y
  have hb : F (z,x-y) ≤ C :=
    hC ⟨(z,x-y), ⟨Ico_subset_Icc_self hz, abs_le.mp hxy⟩, rfl⟩
  change F (y,x-y) = F (z,x-y) at he
  rw [← he] at hb
  simpa [F] using hb

end Neck
