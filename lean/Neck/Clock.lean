-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Entropy

@[expose] public section
noncomputable section
namespace Neck

open Set

variable {X : Type*} [MetricSpace X]

/-- The physical time elapsed along a regularized orbit. Continuity and strict
monotonicity are required only in time. The bounds are uniform in the state. -/
structure IsClock (φ ψ : Flow ℝ X) (clock : X → ℝ → ℝ) (c C : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  continuous : ∀ x, Continuous (clock x)
  strictMono : ∀ x, StrictMono (clock x)
  zero : ∀ x, clock x 0 = 0
  bounds : ∀ x t, |clock x t| ∈ Icc (c * |t|) (C * |t|)
  orbit : ∀ x t, ψ (clock x t) x = φ t x

/-- A bounded positive change from the regularized flow `φ` to the physical flow `ψ`. -/
def ClockChange (φ ψ : Flow ℝ X) : Prop :=
  ∃ (clock : X → ℝ → ℝ) (c C : ℝ), IsClock φ ψ clock c C

variable {φ ψ : Flow ℝ X}

namespace BinarySection

variable (H : BinarySection φ)

/-- The section has a hitting neighborhood at every positive time scale.
The compact tube with times between `r` and `lower / 3` in absolute value
misses the section by uniqueness of short hits. -/
theorem box_of_pos {r : ℝ} (hr : 0 < r) :
    H.base ⊆ interior {y | ∃ s : ℝ, |s| < r ∧ φ s y ∈ H.base} := by
  let R := H.lower / 3
  let T := Icc (-R) R ∩ {t : ℝ | r ≤ |t|}
  let K := Function.uncurry φ '' (T ×ˢ H.base)
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hK : IsCompact K := (hT.prod H.base_compact).image φ.cont'
  let V := interior {y | ∃ s : ℝ, |s| < R ∧ φ s y ∈ H.base}
  refine subset_interior_iff.mpr ⟨V ∩ Kᶜ, isOpen_interior.inter hK.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx
    refine ⟨H.box hx, ?_⟩
    rintro ⟨⟨t, z⟩, ⟨⟨ht, hrt⟩, hz⟩, rfl⟩
    have ht' : |t| ≤ R := abs_le.mpr ht
    have he : t = 0 := H.hit_unique (x := z) hx
      (by rwa [φ.map_zero_apply])
      (by rw [sub_zero]; exact ht'.trans_lt (by dsimp [R]; linarith [H.lower_pos]))
    exact (hr.trans_le hrt).ne' (by rw [he, abs_zero])
  · intro y hy
    obtain ⟨s, hs, hhit⟩ := interior_subset hy.1
    refine ⟨s, ?_, hhit⟩
    by_contra! h
    have hneg : -s ∈ T := by
      refine ⟨abs_le.mp ?_, ?_⟩
      · rw [abs_neg]
        exact hs.le
      · change r ≤ |-s|
        rwa [abs_neg]
    exact hy.2 ⟨(-s, φ s y), ⟨hneg, hhit⟩, by simp [← φ.map_add]⟩

/-- Transport a binary section to physical time, keeping the first-return map,
symbol pieces and stride. The physical roof has bounds `c * H.lower` and
`C * H.upper`, so `(H.timeChange hc).entropy_lower` gives the physical entropy
bound `log 2 / (H.stride * (C * H.upper))`. -/
def timeChange {clock : X → ℝ → ℝ} {c C : ℝ} (hc : IsClock φ ψ clock c C) :
    BinarySection ψ where
  base := H.base
  base_compact := H.base_compact
  piece := H.piece
  piece_subset := H.piece_subset
  compact := H.compact
  disjoint := H.disjoint
  roof := fun x => clock x (H.roof x)
  lower := c * H.lower
  upper := C * H.upper
  lower_pos := mul_pos hc.lower_pos H.lower_pos
  bounds := by
    intro x hx
    obtain ⟨hl, hu⟩ := H.bounds x hx
    have ht := H.lower_pos.trans_le hl
    have hp : 0 < clock x (H.roof x) := (hc.zero x).symm.trans_lt (hc.strictMono x ht)
    have hb := hc.bounds x (H.roof x)
    rw [abs_of_pos hp, abs_of_pos ht] at hb
    exact ⟨(mul_le_mul_of_nonneg_left hl hc.lower_pos.le).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_left hu hc.upper_pos.le)⟩
  returns := by
    intro x hx
    rw [hc.orbit]
    exact H.returns x hx
  first := by
    intro x hx t ht
    have hr := H.lower_pos.trans_le (H.bounds x hx).1
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hr.le (hc.continuous x).continuousOn
      (show t ∈ Ioo (clock x 0) (clock x (H.roof x)) by rwa [hc.zero])
    rw [hc.orbit]
    exact H.first x hx s hs
  box := by
    have hp := div_pos (mul_pos hc.lower_pos H.lower_pos) (by norm_num : (0 : ℝ) < 3)
    refine (H.box_of_pos (div_pos hp hc.upper_pos)).trans (interior_mono ?_)
    rintro y ⟨s, hs, hhit⟩
    refine ⟨clock y s, (hc.bounds y s).2.trans_lt ?_, by rwa [hc.orbit]⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hc.upper_pos).mp hs
  stride := H.stride
  stride_pos := H.stride_pos
  words := by
    simp only [hc.orbit]
    exact H.words

end BinarySection

/-- A binary section in regularized time gives positive entropy for the
physical time-one map on the compact state space. -/
theorem entropy_time_change [CompactSpace X] (H : BinarySection φ) (hc : ClockChange φ ψ) :
    0 < Dynamics.coverEntropy (ψ 1) Set.univ := by
  obtain ⟨clock, c, C, h⟩ := hc
  exact (H.timeChange h).entropy_pos

end Neck
