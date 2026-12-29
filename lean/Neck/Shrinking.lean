-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.SeedLabels

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

variable {P : Problem} {G U : Set Param} {m a : ℝ} {D : Set SunSeed}

theorem SymmetricSunExamples.restrict {η : ℝ} (hs : SymmetricSunExamples m D) (hη : 0 < η) :
    SymmetricSunExamples m {d ∈ D | (d.param m).2 < η} := by
  refine ⟨?_,fun d hd => hs.2 d hd.1⟩
  intro δ hδ
  obtain ⟨d, hd, h₁, h₂⟩ := hs.1 (min δ η) (lt_min hδ hη)
  have hlt : d.energy - lowerLevel (1-m) < min δ η := by linarith only [h₂]
  exact ⟨d,⟨hd,hlt.trans_le (min_le_right _ _)⟩,h₁,h₂.trans_le
    (add_le_add_right (min_le_left _ _) _)⟩

/-- Choose the same small range for both masses. At either parameter
the fixed coordinate then lies strictly beyond every point of the
corresponding dividing sphere, expressed in the original axes. -/
theorem SmallDividers.exitCharts (hs : SmallDividers P G) (hm : m ∈ Ioo (0:ℝ) 1)
    (ha : (Collinear.point (-1) (1-m)).1.1 < a)
    (hb : SymmetricSunExamples m D)
    (hf : ∀ d ∈ D, d.param m ∈ excessRange G → d.ExitFrame P m a)
    (hu : Band P.gap U) (hsym : MapsTo mirror U U) (hg : U ⊆ excessRange G) :
    ∃ D' : Set SunSeed, SymmetricSunExamples m D' ∧
      ∀ d ∈ D', d.param m ∈ U → d.ExitChart P m := by
  let δ := a - (Collinear.point (-1) (1-m)).1.1
  have hδ : 0 < δ := sub_pos.mpr ha
  obtain ⟨η, hη, hA⟩ := hs m hm δ hδ
  obtain ⟨τ, hτ, hB⟩ := hs (1-m) (Ioo.one_sub_mem hm) δ hδ
  refine ⟨_,hb.restrict (lt_min hη hτ),?_⟩
  intro d hd hp
  obtain ⟨r, ε, v, F, hε, hc, hv, cov, sig, u, hu', hrev, hpos⟩ := hf d hd.1 (hg hp)
  have hw : ((0,u,u) : ℝ × ℝ × ℝ) ∈ SunSeed.wedge r :=
    ⟨mem_univ _, ⟨⟨hu'.1.le,hu'.2⟩,⟨hu'.1.le,hu'.2⟩⟩,add_pos hu'.1 hu'.1⟩
  have hy := congrArg (fun z : Phase => z.1.2) hrev
  change -(F (0,u,u)).1.2 = (F (0,u,u)).1.2 at hy
  have he := (hu.location hp).2.1
  refine ⟨r,ε,v,F,hε,hc,hv,cov,sig,_,hw,by linarith only [hy],
    ⟨((Collinear.inner_mem (Ioo.one_sub_mem hm)).1.trans ha).trans_le hpos.1,hpos.2⟩,?_,?_⟩
  · intro z hz
    have h := (abs_lt.mp (hA _ ⟨he,hd.2.trans_le (min_le_left _ _)⟩ (hg hp) z hz)).1
    apply lt_of_lt_of_le _ hpos.1
    unfold δ at h
    rw [equilibrium_reflection hm] at h
    simp only [Prod.fst_neg] at h
    linarith only [h]
  · intro z hz
    have h := (abs_lt.mp (hB _ ⟨he,hd.2.trans_le (min_le_right _ _)⟩ (hg (hsym hp)) z hz)).2
    apply lt_of_lt_of_le _ hpos.1
    unfold δ at h
    linarith only [h]

end Neck
