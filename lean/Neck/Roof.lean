-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Clock

@[expose] public section
noncomputable section
namespace Neck

open Set MeasureTheory

variable {X : Type*} [MetricSpace X]

variable {φ ψ : Flow ℝ X}

private theorem positive_bounds {S : Set X} {f : X → ℝ} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ S, f x ∈ Icc c C := by
  obtain ⟨c, hc, hl⟩ := hS.exists_forall_le' hf hp
  obtain ⟨C, hu⟩ := hS.bddAbove_image hf
  exact ⟨c, max c C, hc, hc.trans_le (le_max_left _ _), fun x hx =>
    ⟨hl x hx, (hu (mem_image_of_mem f hx)).trans (le_max_right _ _)⟩⟩

/-- The zero-coordinate cylinders in `A` give two compact pieces in `S`.
Lifting a two-sided extension of a word realizes its symbols every `k` returns. -/
theorem FullShiftRoof.binarySection (h : FullShiftRoof φ) : Nonempty (BinarySection φ) := by
  obtain ⟨S, A, ρ, code, k, hS, hA, hAS, hk, hρ, hp, hr, hfirst, hfill,
    hR, hcode, honto, hshift⟩ := h
  obtain ⟨a, b, ha, _, hb⟩ := positive_bounds hS hρ hp
  let F := (fun x => φ (ρ x) x)^[k]
  have hread (i : ℕ) (x : X) (hx : x ∈ A) : code (F^[i] x) 0 = code x i := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply, ih _ (hR hx), hshift x hx, Nat.cast_succ]
  refine ⟨{
    base := S
    base_compact := hS
    piece := fun d => {x ∈ A | code x 0 = d}
    piece_subset := fun _ _ hx => hAS hx.1
    compact := ?_
    disjoint := ?_
    roof := ρ
    lower := a
    upper := b
    lower_pos := ha
    bounds := hb
    returns := hr
    first := hfirst
    box := box_of_suspension (div_pos ha (by norm_num)) hS hρ hr hfirst hfill
    stride := k
    stride_pos := hk
    words := ?_
  }⟩
  · intro d
    have hbit : ContinuousOn (fun x => code x 0) A :=
      (continuous_apply (0 : ℤ)).comp_continuousOn hcode
    exact hA.of_isClosed_subset (hA.isClosed.isClosed_eq hbit continuousOn_const)
      (fun _ hx => hx.1)
  · exact disjoint_left.mpr fun _ h₀ h₁ => Bool.false_ne_true (h₀.2.symm.trans h₁.2)
  · intro n w
    let index : Fin n → ℤ := fun i => i.val
    have hinj : Function.Injective index := fun i j hij =>
      Fin.ext (Int.ofNat_injective hij)
    obtain ⟨x, hx, he⟩ := honto (mem_univ (Function.extend index w (fun _ => false)))
    refine ⟨x, hAS hx, ?_⟩
    intro i
    rw [Function.iterate_mul]
    refine ⟨hR.iterate i.val hx, ?_⟩
    rw [hread i.val x hx, he]
    exact hinj.extend_apply w _ i

/-- Compactness supplies uniform speed bounds. The integral mean value theorem
applies to either orientation of the time interval. -/
theorem SmoothClock.clockChange [CompactSpace X] (ht : SmoothClock φ ψ) : ClockChange φ ψ := by
  obtain ⟨f, hf, hp, horbit⟩ := ht
  obtain ⟨c, C, hc, hC, hb⟩ := positive_bounds isCompact_univ hf.continuousOn (fun x _ => hp x)
  let g := fun (x : X) (u : ℝ) => f (φ u x)
  have hg (x : X) : Continuous (g x) :=
    hf.comp (φ.continuous continuous_id continuous_const)
  let clock := fun (x : X) (t : ℝ) => ∫ u in (0 : ℝ)..t, g x u
  have hd (x : X) (t : ℝ) : HasDerivAt (clock x) (g x t) t :=
    ((hg x).integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨clock, c, C, {
    lower_pos := hc
    upper_pos := hC
    continuous := fun x => continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt
    strictMono := fun x => strictMono_of_hasDerivAt_pos (hd x) (fun t => hp (φ t x))
    zero := fun x => by simp [clock]
    bounds := ?_
    orbit := horbit
  }⟩
  intro x t
  obtain ⟨u, _, hu⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := 0) (b := t) (g := fun _ => 1) (μ := volume)
    (hg x).continuousOn intervalIntegrable_const (fun _ _ => zero_le_one)
  have he : clock x t = f (φ u x) * t := by
    simpa only [clock, g, mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hu
  rw [he, abs_mul, abs_of_pos (hp _)]
  obtain ⟨hl, hr⟩ := hb (φ u x) (mem_univ _)
  exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg t),
    mul_le_mul_of_nonneg_right hr (abs_nonneg t)⟩

/-- Positive entropy for physical time on the original compact state space. -/
theorem entropy_of_roof [CompactSpace X] {φ ψ : Flow ℝ X} (h : FullShiftRoof φ)
    (ht : SmoothClock φ ψ) : 0 < Dynamics.coverEntropy (ψ 1) Set.univ := by
  obtain ⟨H⟩ := h.binarySection
  exact entropy_time_change H ht.clockChange

end Neck
