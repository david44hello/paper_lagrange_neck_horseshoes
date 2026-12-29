-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Inputs
public import Neck.Test

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

theorem Homoclinic.connection {m E : ℝ} {N C O : Set Phase} (h : Homoclinic m E N C O) :
    PhysicalConnection m E N C := by
  obtain ⟨γ,hs,rfl,hr,hd,hb,ht,htrans⟩ := h
  exact ⟨γ,hs,Eventually.of_forall fun t => hr ⟨t,rfl⟩,
    Eventually.of_forall fun t => hr ⟨t,rfl⟩,hd,hb,ht,htrans⟩

end Neck
