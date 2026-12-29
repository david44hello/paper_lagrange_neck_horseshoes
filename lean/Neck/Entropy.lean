-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
namespace Neck

open Set Filter Topology Dynamics ExpGrowth
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-! ### From real-time separation to entropy of the time-one map -/

theorem flow_nat_eq_iterate (φ : Flow ℝ X) (k : ℕ) (x : X) :
    φ k x = (φ 1)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, φ.map_add, ih, Function.iterate_succ_apply']

/-- A single scale for sampling orbit segments of arbitrary length. -/
theorem flow_sampling [CompactSpace X] (φ : Flow ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (x y : X),
      (∀ k < m, dist ((φ 1)^[k] x) ((φ 1)^[k] y) < δ) →
      ∀ t ∈ Ico (0 : ℝ) m, dist (φ t x) (φ t y) < ε := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous φ.cont'.continuousOn) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro m x y hxy t ht
  let k := ⌊t⌋₊
  have hk : (k : ℝ) ≤ t := Nat.floor_le ht.1
  have hkm : k < m := by exact_mod_cast hk.trans_lt ht.2
  have hs : t - k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hk, by dsimp [k]; linarith [Nat.lt_floor_add_one t]⟩
  have hd : dist (φ k x) (φ k y) < δ := by
    rw [flow_nat_eq_iterate, flow_nat_eq_iterate]
    exact hxy k hkm
  have h := hu (t - k, φ k x) ⟨hs, mem_univ _⟩ (t - k, φ k y) ⟨hs, mem_univ _⟩
    (by simp [Prod.dist_eq, hd])
  simpa only [Function.uncurry_apply_pair, ← φ.map_add, sub_add_cancel] using h

/-- Distinct words cannot share a dynamical ball of half the sampling scale. -/
theorem binary_net_bound (T : X → X) {δ : ℝ} (hδ : 0 < δ) (m n : ℕ)
    (f : (Fin n → Bool) → X)
    (h : ∀ u v, (∀ k < m, dist (T^[k] (f u)) (T^[k] (f v)) < δ) → u = v) :
    (2 : ℝ≥0∞) ^ n ≤
      netMaxcard T univ {p : X × X | dist p.1 p.2 < δ / 2} m := by
  classical
  let U := {p : X × X | dist p.1 p.2 < δ / 2}
  have hinj : Function.Injective f := fun u v huv =>
    h u v fun _ _ => by simp [huv, hδ]
  have hnet : IsDynNetIn T univ U m (Finset.univ.image f : Finset X) := by
    refine ⟨subset_univ _, ?_⟩
    intro x hx y hy hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    refine disjoint_left.mpr fun z hxz hyz => hne (congrArg f (h u v ?_))
    intro k hk
    have hx' : dist (T^[k] (f u)) (T^[k] z) < δ / 2 :=
      mem_dynEntourage.mp (show (f u, z) ∈ dynEntourage T U m from hxz) k hk
    have hy' : dist (T^[k] (f v)) (T^[k] z) < δ / 2 :=
      mem_dynEntourage.mp (show (f v, z) ∈ dynEntourage T U m from hyz) k hk
    linarith [dist_triangle_right (T^[k] (f u)) (T^[k] (f v)) (T^[k] z)]
  have hb := ENat.toENNReal_mono hnet.card_le_netMaxcard
  simpa [Finset.card_image_of_injective _ hinj, Fintype.card_fun, U] using hb

/-- The ratio between the number of integer samples and the word length tends to
the physical time budget per symbol, even when the latter is nonintegral. -/
theorem binary_entropy_lower [CompactSpace X] (φ : Flow ℝ X) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε)
    (h : ∀ n : ℕ, ∃ f : (Fin n → Bool) → X, ∀ u v, u ≠ v →
      ∃ t ∈ Ico (0 : ℝ) (C * n), ε ≤ dist (φ t (f u)) (φ t (f v))) :
    (↑(Real.log 2 / C) : EReal) ≤ coverEntropy (φ 1) univ := by
  obtain ⟨δ, hδ, hsample⟩ := flow_sampling φ hε
  let U := {p : X × X | dist p.1 p.2 < δ / 2}
  let a : ℕ → ℝ≥0∞ := fun m => netMaxcard (φ 1) univ U m
  let M : ℕ → ℕ := fun n => ⌈C * n⌉₊
  have hcount : (fun n => (2 : ℝ≥0∞) ^ n) ≤ a ∘ M := by
    intro n
    obtain ⟨f, hf⟩ := h n
    apply binary_net_bound (φ 1) hδ (M n) n f
    intro u v huv
    by_contra hne
    obtain ⟨t, ht, hfar⟩ := hf u v hne
    exact hfar.not_gt (hsample _ _ _ huv t ⟨ht.1, ht.2.trans_le (Nat.le_ceil _)⟩)
  have hmono : Monotone a := fun _ _ hle =>
    ENat.toENNReal_mono (netMaxcard_monotone_time _ _ _ hle)
  have hlim : Tendsto (fun n => (M n : EReal) / n) atTop (𝓝 (C : EReal)) := by
    have hreal : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 C) :=
      (tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop
    simpa only [EReal.coe_div, EReal.coe_coe_eq_natCast] using EReal.tendsto_coe.mpr hreal
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy (φ 1) univ
    (show U ∈ uniformity X from Metric.dist_mem_uniformity (half_pos hδ)))
  rw [EReal.coe_div, EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hC) (EReal.coe_ne_top _)]
  change (Real.log 2 : EReal) ≤ (C : EReal) * expGrowthSup a
  rw [← hmono.expGrowthSup_comp hlim (EReal.coe_pos.mpr hC).ne' (EReal.coe_ne_top _)]
  have hg := expGrowthSup_monotone hcount
  rw [expGrowthSup_pow] at hg
  rw [← ENNReal.log_ofReal_of_pos (show (0 : ℝ) < 2 by norm_num)]
  simpa using hg

/-! ### A geometric binary section -/

/-- In a suspension filled by first-return arcs with continuous roof, the box
condition holds at every positive time scale. The compact set of points in the
middle of the arcs misses the section. -/
theorem box_of_suspension {φ : Flow ℝ X} {S : Set X} {roof : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hS : IsCompact S) (hroof : ContinuousOn roof S)
    (hreturn : ∀ x ∈ S, φ (roof x) x ∈ S)
    (hfirst : ∀ x ∈ S, ∀ t ∈ Ioo 0 (roof x), φ t x ∉ S)
    (hfill : ∀ y : X, ∃ x ∈ S, ∃ t ∈ Icc 0 (roof x), φ t x = y) :
    S ⊆ interior {y | ∃ s : ℝ, |s| < r ∧ φ s y ∈ S} := by
  obtain ⟨B, hB⟩ := hS.bddAbove_image hroof
  let D := Icc r B ×ˢ S
  let M := {p ∈ D | p.1 + r ≤ roof p.2}
  have hD : IsCompact D := isCompact_Icc.prod hS
  have hM : IsCompact M := by
    refine hD.of_isClosed_subset ?_ (fun _ hp => hp.1)
    exact hD.isClosed.isClosed_le (continuous_fst.add continuous_const).continuousOn
      (hroof.comp continuousOn_snd (fun _ hp => hp.2))
  refine subset_interior_iff.mpr ⟨(Function.uncurry φ '' M)ᶜ,
    (hM.image φ.cont').isClosed.isOpen_compl, ?_, ?_⟩
  · rintro y hy ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, hmid⟩, rfl⟩
    change t + r ≤ roof x at hmid
    exact hfirst x hx t ⟨hr.trans_le ht.1, by linarith⟩ hy
  · intro y hy
    obtain ⟨x, hx, t, ht, rfl⟩ := hfill y
    rcases lt_or_ge t r with hstart | hstart
    · exact ⟨-t, by rwa [abs_neg, abs_of_nonneg ht.1], by simpa [← φ.map_add]⟩
    rcases lt_or_ge (roof x - t) r with hend | hend
    · exact ⟨roof x - t, by rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)],
        by simpa [← φ.map_add] using hreturn x hx⟩
    · have htB : t ≤ B := ht.2.trans (hB (mem_image_of_mem roof hx))
      exact (hy ⟨(t, x), ⟨⟨⟨hstart, htB⟩, hx⟩, by change t + r ≤ roof x; linarith⟩, rfl⟩).elim

/-- The roof and box concern all first returns to the compact base. The two
compact symbol pieces may cover only part of the base. Every finite word is
realized at visits spaced `stride` returns apart, with no restriction on the
intervening visits. -/
structure BinarySection (φ : Flow ℝ X) where
  base : Set X
  base_compact : IsCompact base
  piece : Bool → Set X
  piece_subset : ∀ b, piece b ⊆ base
  compact : ∀ b, IsCompact (piece b)
  disjoint : Disjoint (piece false) (piece true)
  roof : X → ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  bounds : ∀ x ∈ base, roof x ∈ Icc lower upper
  returns : ∀ x ∈ base, φ (roof x) x ∈ base
  first : ∀ x ∈ base, ∀ t ∈ Ioo 0 (roof x), φ t x ∉ base
  box : base ⊆ interior {y | ∃ s : ℝ, |s| < lower / 3 ∧ φ s y ∈ base}
  stride : ℕ
  stride_pos : 0 < stride
  words : ∀ (n : ℕ) (w : Fin n → Bool), ∃ x ∈ base, ∀ i : Fin n,
    (fun y => φ (roof y) y)^[stride * i.val] x ∈ piece (w i)

namespace BinarySection

variable {φ : Flow ℝ X} (H : BinarySection φ)

theorem upper_pos : 0 < H.upper := by
  obtain ⟨x, hx, _⟩ := H.words 0 (fun _ => false)
  exact H.lower_pos.trans_le ((H.bounds x hx).1.trans (H.bounds x hx).2)

theorem stride_time_pos : 0 < (H.stride : ℝ) * H.upper :=
  mul_pos (Nat.cast_pos.mpr H.stride_pos) H.upper_pos

theorem symbol_eq {x : X} {b c : Bool} (hb : x ∈ H.piece b) (hc : x ∈ H.piece c) :
    b = c := by
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp H.disjoint hb hc).elim
  · exact (disjoint_left.mp H.disjoint hc hb).elim
  · rfl

/-- No two hits on the same orbit occur less than `lower` apart. -/
theorem hit_unique {x : X} {t u : ℝ} (ht : φ t x ∈ H.base) (hu : φ u x ∈ H.base)
    (h : |t - u| < H.lower) : t = u := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  rcases lt_trichotomy t u with htu | htu | htu
  · have hgap : u - t ∈ Ioo 0 (H.roof (φ t x)) :=
      ⟨sub_pos.mpr htu, lt_of_lt_of_le (by linarith) (H.bounds _ ht).1⟩
    exact (H.first _ ht _ hgap (by rwa [← φ.map_add, sub_add_cancel])).elim
  · exact htu
  · have hgap : t - u ∈ Ioo 0 (H.roof (φ u x)) :=
      ⟨sub_pos.mpr htu, h₂.trans_le (H.bounds _ hu).1⟩
    exact (H.first _ hu _ hgap (by rwa [← φ.map_add, sub_add_cancel])).elim

/-- A short tube over the opposite symbol is compact and misses the given piece.
A nearby orbit can hit the base outside both pieces, but any short hit in a
symbol piece must have the same symbol. -/
theorem piece_radius (b : Bool) :
    ∃ ε > 0, ∀ x ∈ H.piece b, ∀ y, dist x y < ε →
      ∀ s : ℝ, |s| < H.lower / 3 → ∀ c, φ s y ∈ H.piece c → b = c := by
  let r := H.lower / 3
  let K := Function.uncurry φ '' (Icc (-r) r ×ˢ H.piece (!b))
  have hK : IsCompact K := (isCompact_Icc.prod (H.compact (!b))).image φ.cont'
  have hsub : H.piece b ⊆ Kᶜ := by
    intro x hx
    rintro ⟨⟨t,z⟩, ⟨ht,hz⟩, he⟩
    change φ t z = x at he
    have ht' : |t| ≤ r := abs_le.mpr ht
    have heq : t = 0 := H.hit_unique (x := z)
      (by rw [he]; exact H.piece_subset b hx)
      (by rw [φ.map_zero_apply]; exact H.piece_subset _ hz)
      (by rw [sub_zero]; exact ht'.trans_lt (by dsimp [r]; linarith [H.lower_pos]))
    rw [heq, φ.map_zero_apply] at he
    subst x
    have := H.symbol_eq hx hz
    cases b <;> contradiction
  obtain ⟨ε, hε, hV⟩ := (H.compact b).exists_thickening_subset_open
    hK.isClosed.isOpen_compl hsub
  refine ⟨ε, hε, ?_⟩
  intro x hx y hxy s hs c hc
  have hy := hV (Metric.mem_thickening_iff.mpr ⟨x, hx, (dist_comm y x).trans_lt hxy⟩)
  by_contra hn
  have hother : c = !b := by revert hn; cases b <;> cases c <;> simp
  rw [hother] at hc
  have hneg : -s ∈ Icc (-r) r := abs_le.mp (by rw [abs_neg]; exact hs.le)
  exact hy ⟨(-s, φ s y), ⟨hneg, hc⟩, by simp [← φ.map_add]⟩

/-- A uniform hitting radius at every point of the base, including uncoded visits. -/
theorem box_radius :
    ∃ ε > 0, ∀ x ∈ H.base, ∀ y, dist x y < ε →
      ∃ s : ℝ, |s| < H.lower / 3 ∧ φ s y ∈ H.base := by
  obtain ⟨ε, hε, hV⟩ := H.base_compact.exists_thickening_subset_open isOpen_interior H.box
  refine ⟨ε, hε, ?_⟩
  intro x hx y hxy
  exact interior_subset (hV (Metric.mem_thickening_iff.mpr ⟨x, hx, (dist_comm y x).trans_lt hxy⟩))

/-! ### Matching successive visits in physical time -/

/-- The first-return map on the section. -/
def poincare (x : X) : X := φ (H.roof x) x

/-- Physical time of visit `k`, counting the starting point as visit zero. -/
def visit (x : X) : ℕ → ℝ
  | 0 => 0
  | k + 1 => visit x k + H.roof (H.poincare^[k] x)

theorem visit_state (x : X) (k : ℕ) : φ (H.visit x k) x = H.poincare^[k] x := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    rw [visit, add_comm, φ.map_add, ih, Function.iterate_succ_apply']
    rfl

theorem visit_mem {x : X} (hx : x ∈ H.base) (k : ℕ) : φ (H.visit x k) x ∈ H.base := by
  have hm : MapsTo H.poincare H.base H.base := fun x h => H.returns x h
  rw [H.visit_state]
  exact hm.iterate k hx

theorem visit_gap {x : X} (hx : x ∈ H.base) (k : ℕ) :
    H.visit x (k + 1) - H.visit x k ∈ Icc H.lower H.upper := by
  rw [visit, add_sub_cancel_left, ← H.visit_state]
  exact H.bounds _ (H.visit_mem hx k)

theorem visit_bounds {x : X} (hx : x ∈ H.base) (k : ℕ) :
    H.visit x k ∈ Icc 0 (H.upper * k) := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := H.visit_gap hx k
    rw [Nat.cast_succ, mul_add, mul_one]
    exact ⟨by linarith [H.lower_pos, ih.1], by linarith [ih.2]⟩

theorem visit_time {n k : ℕ} {x : X} (hx : x ∈ H.base) (hk : k < n) :
    H.visit x k ∈ Ico 0 (H.upper * n) := by
  obtain ⟨h₁, h₂⟩ := H.visit_bounds hx k
  exact ⟨h₁, h₂.trans_lt (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk) H.upper_pos)⟩

/-- Every hit after visit `k` is at or after visit `k+1`. -/
theorem next_visit_le {x : X} (hx : x ∈ H.base) {k : ℕ} {t : ℝ}
    (ht : H.visit x k < t) (h : φ t x ∈ H.base) : H.visit x (k + 1) ≤ t := by
  rw [visit, ← H.visit_state]
  by_contra! he
  exact H.first _ (H.visit_mem hx k) (t - H.visit x k)
    ⟨sub_pos.mpr ht, by linarith⟩ (by rwa [← φ.map_add, sub_add_cancel])

/-- Once two visits are matched, a hit near the next visit of the first orbit
must come strictly after the previous visit of the second orbit. -/
theorem next_visit_close {x y : X} (hx : x ∈ H.base) (hy : y ∈ H.base) {k : ℕ}
    (hk : |H.visit x k - H.visit y k| < H.lower / 3)
    (h : ∃ s : ℝ, |s| < H.lower / 3 ∧ φ s (φ (H.visit x (k + 1)) y) ∈ H.base) :
    H.visit y (k + 1) - H.visit x (k + 1) < H.lower / 3 := by
  obtain ⟨s, hs, hhit⟩ := h
  rw [← φ.map_add] at hhit
  have hafter : H.visit y k < s + H.visit x (k + 1) := by
    linarith [(abs_lt.mp hk).1, (abs_lt.mp hs).1, (H.visit_gap hx k).1, H.lower_pos]
  linarith [H.next_visit_le hy hafter hhit, (abs_lt.mp hs).2]

/-- Nearby orbit segments match all base visits in order. Whenever both matched
visits are in symbol pieces, their symbols agree. -/
theorem match_visits :
    ∃ ε > 0, ∀ (n : ℕ) (x y : X), x ∈ H.base → y ∈ H.base →
      (∀ t ∈ Ico (0 : ℝ) (H.upper * n), dist (φ t x) (φ t y) < ε) →
      ∀ k < n, |H.visit x k - H.visit y k| < H.lower / 3 ∧
        ∀ b c, H.poincare^[k] x ∈ H.piece b → H.poincare^[k] y ∈ H.piece c → b = c := by
  obtain ⟨ε, hε, hbox⟩ := H.box_radius
  obtain ⟨a, ha, h₀⟩ := H.piece_radius false
  obtain ⟨b, hb, h₁⟩ := H.piece_radius true
  refine ⟨min ε (min a b), lt_min hε (lt_min ha hb), ?_⟩
  intro n x y hx hy hxy
  have htime : ∀ k < n, |H.visit x k - H.visit y k| < H.lower / 3 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [visit] using div_pos H.lower_pos (show (0 : ℝ) < 3 by norm_num)
    | succ k ih =>
      intro hk
      have hp := ih (Nat.lt_of_succ_lt hk)
      have dx := (lt_min_iff.mp (hxy _ (H.visit_time hx hk))).1
      have dy := (lt_min_iff.mp (hxy _ (H.visit_time hy hk))).1
      rw [dist_comm] at dy
      have hleft := H.next_visit_close hx hy hp (hbox _ (H.visit_mem hx _) _ dx)
      rw [abs_sub_comm] at hp
      have hright := H.next_visit_close hy hx hp (hbox _ (H.visit_mem hy _) _ dy)
      exact abs_lt.mpr ⟨by linarith, hright⟩
  intro k hk
  refine ⟨htime k hk, ?_⟩
  intro d e hd he
  rw [← H.visit_state] at hd he
  have hs : |H.visit y k - H.visit x k| < H.lower / 3 := by
    rw [abs_sub_comm]
    exact htime k hk
  have hhit : φ (H.visit y k - H.visit x k) (φ (H.visit x k) y) ∈ H.piece e := by
    rwa [← φ.map_add, sub_add_cancel]
  obtain ⟨da, db⟩ := lt_min_iff.mp (lt_min_iff.mp (hxy _ (H.visit_time hx hk))).2
  cases d
  · exact h₀ _ hd _ da _ hs e hhit
  · exact h₁ _ hd _ db _ hs e hhit

/-- All word lengths share one separation scale. Each symbol takes at most
`stride` times the upper bound for one return. -/
theorem real_separation :
    ∃ ε > 0, ∀ n : ℕ, ∃ f : (Fin n → Bool) → X, ∀ u v, u ≠ v →
      ∃ t ∈ Ico (0 : ℝ) (H.stride * H.upper * n), ε ≤ dist (φ t (f u)) (φ t (f v)) := by
  obtain ⟨ε, hε, hmatch⟩ := H.match_visits
  refine ⟨ε, hε, ?_⟩
  intro n
  choose f hf hword using H.words n
  refine ⟨f, ?_⟩
  intro u v hne
  by_contra! h
  apply hne
  funext i
  have hbudget : H.upper * ↑(H.stride * n) = H.stride * H.upper * n := by
    rw [Nat.cast_mul]
    ring
  rw [← hbudget] at h
  have hm := hmatch (H.stride * n) (f u) (f v) (hf u) (hf v) h (H.stride * i.val)
    (Nat.mul_lt_mul_of_pos_left i.isLt H.stride_pos)
  exact hm.2 _ _ (hword u i) (hword v i)

/-- Entropy per unit of physical time for a binary coding of a return iterate. -/
theorem entropy_lower [CompactSpace X] :
    (↑(Real.log 2 / (H.stride * H.upper)) : EReal) ≤ coverEntropy (φ 1) univ := by
  obtain ⟨ε, hε, h⟩ := H.real_separation
  exact binary_entropy_lower φ H.stride_time_pos hε h

include H in
theorem entropy_pos [CompactSpace X] : 0 < coverEntropy (φ 1) univ :=
  lt_of_lt_of_le (EReal.coe_pos.mpr (div_pos (Real.log_pos (by norm_num)) H.stride_time_pos))
    H.entropy_lower

/-- Ambient-set version for a compact invariant subsystem. -/
theorem entropy_lower_on {K : Set X} {hK : IsInvariant φ K}
    (A : BinarySection (φ.restrict hK)) (hc : IsCompact K) :
    (↑(Real.log 2 / (A.stride * A.upper)) : EReal) ≤ coverEntropy (φ 1) K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  rw [← coverEntropy_restrict (hK 1)]
  exact A.entropy_lower

theorem entropy_pos_on {K : Set X} {hK : IsInvariant φ K}
    (A : BinarySection (φ.restrict hK)) (hc : IsCompact K) :
    0 < coverEntropy (φ 1) K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  rw [← coverEntropy_restrict (hK 1)]
  exact A.entropy_pos

end BinarySection

end Neck
