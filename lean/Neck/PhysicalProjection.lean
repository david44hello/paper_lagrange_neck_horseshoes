-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Connections
public import Neck.BoundedVisit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

variable {m E : ℝ} {P C : Set Phase} {x u v : Phase}
  {F G : ℝ → ℝ → Phase} {X : Type*} [MetricSpace X] {s : Sections X}

/-- The intrinsic lifts follow from compactness and uniqueness of the
central visit. The nonzero wedge follows by projecting level tangents. -/
theorem TailProjection.traces (h : TailProjection s m x F G)
    (ht : s.TravelData)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.depart x) = s.depart y → t = 0)
    (hF : F 0 0 = x) (df : HasDerivAt (fun a => F a 0) u 0) (hu : HalfFamily m E P false F)
    (hG : G 0 0 = x) (dg : HasDerivAt (fun a => G a 0) v 0) (hv : HalfFamily m E P true G)
    (hi : LinearIndependent ℝ ![field m x, u, v]) :
    ∃ j f g, s.OutTrace j f 0 ∧ s.InTrace j g 0 ∧ f 0 = g 0 ∧
      DifferentiableAt ℝ f 0 ∧ DifferentiableAt ℝ g 0 ∧ Sections.Wedge f g 0 ≠ 0 := by
  obtain ⟨j, π, hd, hk, hc, ho, hi'⟩ := h
  have cf := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 df hF.symm
  have cg := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dg hG.symm
  have hf := ht.out_of_bounded (j := j) (f := fun a => π (F a 0))
    (hc.comp_of_eq cf.continuousAt (congrArg π hF)) ho once
  have hg := ht.in_of_bounded (j := j) (f := fun a => π (G a 0))
    (hc.comp_of_eq cg.continuousAt (congrArg π hG)) hi'
  refine ⟨j, _, _, hf, hg, by rw [hF, hG], cf.differentiableAt, cg.differentiableAt, ?_⟩
  unfold Sections.Wedge
  convert hk.determinant (hu.tangent hF df) (hv.tangent hG dg) hi using 1
  congr 2
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 cf).deriv
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 cg).deriv
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 cf).deriv
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 cg).deriv

theorem PhysicalConnection.iff_exists_witness :
    PhysicalConnection m E P C ↔ ∃ γ F G, PhysicalConnection.Witness m E P C γ F G := by
  constructor
  · rintro ⟨γ,hs,hb,ht,ho,h₁,h₂,u,v,⟨F,hF⟩,⟨G,hG⟩,hi⟩
    exact ⟨γ,F,G,hs,hb,ht,ho,h₁,h₂,u,v,hF,hG,hi⟩
  · rintro ⟨γ,F,G,hs,hb,ht,ho,h₁,h₂,u,v,hF,hG,hi⟩
    exact ⟨γ,hs,hb,ht,ho,h₁,h₂,u,v,⟨F,hF⟩,⟨G,hG⟩,hi⟩

theorem PhysicalConnection.project_tails (hc : PhysicalConnection m E P C)
    (h : ProjectsTails s m E P C) (ht : s.TravelData)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.depart x) = s.depart y → t = 0) : s.Crossing := by
  obtain ⟨γ,F,G,⟨_,_,_,_,_,_,u,v,⟨hF,df,hu⟩,⟨hG,dg,hv⟩,hi⟩,hp⟩ := h hc
  obtain ⟨j,f,g,hh⟩ := hp.traces ht once hF df hu hG dg hv hi
  exact ⟨j,f,g,0,hh⟩

end Neck
