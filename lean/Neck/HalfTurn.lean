-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Mirror

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-! Exchanging the primaries by a half-turn preserves physical time. -/

def flipSet (T : Set Phase) : Set Phase := (fun x : Phase => -x) '' T

@[simp] theorem flipSet_flipSet (A : Set Phase) : flipSet (flipSet A) = A := by
  simp only [flipSet, image_image, neg_neg, image_id']

theorem flipSet_injective : Function.Injective flipSet :=
  Function.Involutive.injective flipSet_flipSet

theorem infDist_flipSet (x : Phase) (P : Set Phase) :
    Metric.infDist (-x) (flipSet P) = Metric.infDist x P :=
  Metric.infDist_image (x := x) (t := P) isometry_neg

variable {m E : ℝ} {P C O K : Set Phase} {γ : ℝ → Phase} {future : Bool}

theorem SolvesAt.reflect {t : ℝ} (h : SolvesAt m E γ t) :
    SolvesAt (1 - m) E (fun s => -γ s) t := by
  refine ⟨(Regular_reflect m _).2 h.1, (H_reflect m _).trans h.2.1, ?_⟩
  rw [field_reflect]
  exact h.2.2.neg

theorem Solution.reflect (h : Solution m E γ) :
    Solution (1 - m) E (fun t => -γ t) :=
  fun t => (h t).reflect

theorem PeriodicOrbit.reflect (h : PeriodicOrbit m E P) :
    PeriodicOrbit (1 - m) E (flipSet P) := by
  obtain ⟨γ, hγ, rfl, ⟨T, hT, hper⟩, t, ht⟩ := h
  exact ⟨_, hγ.reflect, range_comp' Neg.neg γ, ⟨T, hT, hper.comp Neg.neg⟩,
    t, neg_injective.ne ht⟩

theorem HalfFamily.reflect {F : ℝ → ℝ → Phase} (h : HalfFamily m E P future F) :
    HalfFamily (1 - m) E (flipSet P) future (fun u t => -F u t) := by
  obtain ⟨δ, hδ, hs, ha⟩ := h
  refine ⟨δ, hδ, fun u hu t ht => (hs u hu t ht).reflect, ?_⟩
  intro ε hε
  filter_upwards [ha ε hε] with t ht
  intro u hu
  rw [infDist_flipSet]
  exact ht u hu

theorem TailVariation.reflect {x v : Phase} (h : TailVariation m E P future x v) :
    TailVariation (1 - m) E (flipSet P) future (-x) (-v) := by
  obtain ⟨F, hx, hd, hf⟩ := h
  exact ⟨fun u t => -F u t, congrArg Neg.neg hx, hd.neg, hf.reflect⟩

end Neck
