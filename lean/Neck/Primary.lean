-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Inputs
public import Neck.Parameter
public import Neck.EnergyBand
public import Neck.HalfTurn
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

theorem lower_reflection {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    lowerLevel (1-m) = lowerLevel m :=
  ((neckLevels_canonical (Ioo.one_sub_mem hm)).unique (Ioo.one_sub_mem hm)
    (neckLevels_canonical hm).reflect).1

theorem equilibrium_reflection {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    Collinear.point (-1) (1-m) = -Collinear.point (-1) m := by
  obtain ⟨_, h₁, _⟩ := Collinear.point_spec (Or.inl rfl) (Ioo.one_sub_mem hm)
  obtain ⟨_, h₂, _⟩ := Collinear.point_spec (Or.inl rfl) hm
  refine inner_equilibrium_unique (Ioo.one_sub_mem hm) h₁ rfl
    (Collinear.inner_mem (Ioo.one_sub_mem hm)) (by rw [field_reflect, h₂, neg_zero])
    (by change -(0:ℝ) = 0; exact neg_zero) ?_
  obtain ⟨h₃,h₄⟩ := Collinear.inner_mem hm
  change -(1-m) < -(Collinear.point (-1) m).1.1 ∧ -(Collinear.point (-1) m).1.1 < 1-(1-m)
  constructor <;> linarith

end Neck
