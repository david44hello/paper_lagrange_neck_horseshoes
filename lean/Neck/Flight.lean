-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Flight

/-- The graph of the hit relation in the angle-time plane. -/
def graph (R : ℝ → ℝ → Prop) : Set Param := {p | R p.1 p.2}

/-- A section through each hit with a scalar analytic obstruction. The equivalence
is only required in a neighborhood in the angle-time plane. -/
def LocalSection (R : ℝ → ℝ → Prop) : Prop :=
  ∀ x u, R x u → ∃ f F : ℝ → ℝ,
    (∀ᶠ q in 𝓝 x, ContinuousAt f q) ∧ AnalyticAt ℝ F x ∧
    ∀ᶠ p : Param in 𝓝 (x, u), R p.1 p.2 ↔ p.2 = f p.1 ∧ F p.1 = 0

/-- A uniform oscillation estimate along continuous hit sections of at most one turn. -/
def VariationBound (R : ℝ → ℝ → Prop) (C : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b - a ≤ 2 * π → ∀ T : ℝ → ℝ,
    ContinuousOn T (Icc a b) → (∀ q ∈ Icc a b, R q (T q)) →
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |T x - T y| ≤ C

variable {R : ℝ → ℝ → Prop} {C : ℝ} {T : ℝ → ℝ}

/-- An uncountable projection forces accumulation in the plane, even if
no bound on the hit times is known yet. -/
theorem exists_accumulation (hc : IsClosed (graph R))
    (hm : ¬ {x | ∃ u, R x u}.Countable) :
    (derivedSet (graph R)).Nonempty := by
  by_contra h
  have hd : DiscreteTopology (graph R) :=
    discreteTopology_of_noAccPts fun p _ hp => h ⟨p, hp⟩
  apply hm
  refine ((hc.isLindelof.countable hd).image Prod.fst).mono ?_
  rintro x ⟨u, hu⟩
  exact ⟨(x, u), hu, rfl⟩

/-- At an accumulation point of the graph, the obstruction vanishes locally.
Here T is any function agreeing with the times of actual hits. -/
theorem LocalSection.patch (hl : LocalSection R) (hc : IsClosed (graph R))
    (hT : ∀ ⦃q u⦄, R q u → u = T q)
    {x : ℝ} (hx : (x, T x) ∈ derivedSet (graph R)) :
    ∀ᶠ q in 𝓝 x, (q, T q) ∈ derivedSet (graph R) ∧ ContinuousAt T q := by
  have hr : R x (T x) := (isClosed_iff_derivedSet_subset _).mp hc hx
  obtain ⟨f, F, hf, hF, he⟩ := hl x (T x) hr
  have hzero : ∀ᶠ q in 𝓝 x, F q = 0 := by
    apply hF.frequently_zero_iff_eventually_zero.mp
    rw [frequently_nhdsWithin_iff]
    apply (continuousAt_fst (p := (x, T x))).tendsto.frequently
    refine ((accPt_iff_frequently.mp hx).and_eventually he).mono ?_
    rintro ⟨q, u⟩ ⟨⟨hne, hqu⟩, hlocal⟩
    refine ⟨(hlocal.mp hqu).2, ?_⟩
    change q ≠ x
    rintro rfl
    exact hne (Prod.ext rfl (hT hqu))
  have hfx : T x = f x := (he.self_of_nhds.mp hr).1
  have hmap : Tendsto (fun q => (q, f q)) (𝓝 x) (𝓝 (x, T x)) := by
    rw [hfx]
    exact (continuousAt_id.prodMk hf.self_of_nhds).tendsto
  have hit : ∀ᶠ q in 𝓝 x, R q (f q) := by
    filter_upwards [hmap.eventually he, hzero] with q hq hz
    exact hq.mpr ⟨rfl, hz⟩
  have heq : f =ᶠ[𝓝 x] T := hit.mono fun _ h => hT h
  have hhit : ∀ᶠ q in 𝓝 x, R q (T q) := hit.mono fun q h => (hT h) ▸ h
  filter_upwards [hf, heq.eventuallyEq_nhds, hhit.eventually_nhds] with q hcf hq hneigh
  have hct := hcf.congr hq
  refine ⟨?_, hct⟩
  rw [mem_derivedSet, accPt_iff_frequently]
  apply (continuousAt_id.prodMk hct).tendsto.frequently
  have hnear : ∃ᶠ y in 𝓝 q, y ≠ q :=
    (accPt_iff_frequently.mp (isOpen_univ.preperfect q (mem_univ _))).mono fun _ h => h.1
  exact (hnear.and_eventually hneigh).mono fun _ h =>
    ⟨fun e => h.1 (congrArg Prod.fst e), h.2⟩

/-- Continue from a single accumulation point for a full turn. Periodicity
is not needed for this step. -/
theorem continue_Icc (hl : LocalSection R) (hc : IsClosed (graph R))
    (hv : VariationBound R C) (hT : ∀ ⦃q u⦄, R q u → u = T q)
    {a : ℝ} (ha : (a, T a) ∈ derivedSet (graph R)) :
    ∀ q ∈ Icc a (a + 2 * π), R q (T q) ∧ ContinuousAt T q := by
  have hsub := (isClosed_iff_derivedSet_subset _).mp hc
  -- A compact rectangle gives a closed projection even before continuity is known.
  let K := Icc a (a + 2 * π) ×ˢ Metric.closedBall (T a) (|C| + 1)
  let s := Prod.fst '' (K ∩ derivedSet (graph R))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : IsClosed s :=
    ((hK.inter_right (isClosed_derivedSet _)).image continuous_fst).isClosed
  have has : a ∈ s :=
    ⟨(a, T a), ⟨⟨left_mem_Icc.mpr (le_add_of_nonneg_right (by positivity)),
      Metric.mem_closedBall_self (by positivity)⟩, ha⟩, rfl⟩
  have acc : ∀ ⦃q⦄, q ∈ s → (q, T q) ∈ derivedSet (graph R) := by
    rintro _ ⟨⟨q, u⟩, ⟨_, hu⟩, rfl⟩
    have he : u = T q := hT (hsub hu)
    subst u
    exact hu
  have cont : ∀ ⦃q⦄, q ∈ s → ContinuousAt T q :=
    fun _ hq => (hl.patch hc hT (acc hq)).self_of_nhds.2
  have cover : Icc a (a + 2 * π) ⊆ s := by
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset has
    intro x hx hax
    have hxs := hax (right_mem_Icc.mpr hx.1)
    -- Control on the interval already covered puts its endpoint strictly inside
    -- the time window. A local patch can therefore extend to the right in s.
    have hbound : |T x - T a| ≤ C :=
      hv a x hx.1 (by linarith [hx.2]) T
        (fun _ hq => (cont (hax hq)).continuousWithinAt)
        (fun _ hq => hsub (acc (hax hq)))
        x (right_mem_Icc.mpr hx.1) a (left_mem_Icc.mpr hx.1)
    have hball : T x ∈ Metric.ball (T a) (|C| + 1) := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt (hbound.trans (le_abs_self _)) (lt_add_one _)
    have hnear := (cont hxs).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hball)
    change ∀ᶠ q in 𝓝[>] x, q ∈ s
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hl.patch hc hT (acc hxs), hnear, Iio_mem_nhds hx.2] with q hp hq hu hgt
    exact ⟨(q, T q), ⟨⟨⟨hx.1.trans (le_of_lt hgt), le_of_lt hu⟩,
      Metric.ball_subset_closedBall hq⟩, hp.1⟩, rfl⟩
  exact fun _ hq => ⟨hsub (acc (cover hq)), cont (cover hq)⟩

/-- The relation is the graph of a continuous periodic time, with the original
oscillation bound now valid between arbitrary angles. -/
structure GlobalTime (R : ℝ → ℝ → Prop) (C : ℝ) (T : ℝ → ℝ) : Prop where
  hit_iff : ∀ x u, R x u ↔ u = T x
  continuous : Continuous T
  periodic : Function.Periodic T (2 * π)
  variation : ∀ x y, |T x - T y| ≤ C

/-- A single accumulation point in the angle-time plane suffices for continuation. -/
theorem exists_global_time_of_accumulation
    (hu : ∀ ⦃x u v⦄, R x u → R x v → u = v)
    (hp : ∀ x u, R (x + 2 * π) u ↔ R x u)
    (hc : IsClosed (graph R)) (ha : (derivedSet (graph R)).Nonempty)
    (hl : LocalSection R) (hv : VariationBound R C) :
    ∃ T, GlobalTime R C T := by
  -- This choice is unrestricted at angles where a hit has yet to be proved.
  let T := fun q => Classical.epsilon (R q)
  have hT : ∀ ⦃q u⦄, R q u → u = T q :=
    fun _ u h => hu h (Classical.epsilon_spec ⟨u, h⟩)
  have hper : Function.Periodic R (2 * π) := fun q => funext fun u => propext (hp q u)
  have htper : Function.Periodic T (2 * π) := hper.comp Classical.epsilon
  obtain ⟨⟨a, u⟩, hau⟩ := ha
  have he : u = T a := hT ((isClosed_iff_derivedSet_subset _).mp hc hau)
  subst u
  have cover := continue_Icc hl hc hv hT hau
  have hπ : 0 < 2 * π := by positivity
  have hall : ∀ q, R q (T q) ∧ ContinuousAt T q := by
    intro q
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hπ q a
    obtain ⟨hr, ht⟩ := cover _ (Ico_subset_Icc_self hn)
    rw [hper.zsmul n q, htper.zsmul n q] at hr
    have hshift : ContinuousAt (fun y : ℝ => y + n • (2 * π)) q :=
      continuousAt_id.add continuousAt_const
    exact ⟨hr, (ht.comp_of_eq hshift rfl).congr (Eventually.of_forall (htper.zsmul n))⟩
  have hct : Continuous T := continuous_iff_continuousAt.mpr fun q => (hall q).2
  refine ⟨T, ?_, hct, htper, ?_⟩
  · intro q u
    exact ⟨fun h => hT h, fun e => e.symm ▸ (hall q).1⟩
  · intro x y
    obtain ⟨z, hz, heq⟩ := htper.exists_mem_Ico hπ y x
    rw [heq]
    have hx := le_add_of_nonneg_right (a := x) hπ.le
    exact hv x (x + 2 * π) hx (by linarith) T hct.continuousOn
      (fun q _ => (hall q).1) x (left_mem_Icc.mpr hx) z (Ico_subset_Icc_self hz)

/-- Uncountably many source angles with hits force a global continuous flight time. -/
theorem exists_global_time
    (hu : ∀ ⦃x u v⦄, R x u → R x v → u = v)
    (hp : ∀ x u, R (x + 2 * π) u ↔ R x u)
    (hc : IsClosed (graph R)) (hm : ¬ {x | ∃ u, R x u}.Countable)
    (hl : LocalSection R) (hv : VariationBound R C) :
    ∃ T, GlobalTime R C T :=
  exists_global_time_of_accumulation hu hp hc (exists_accumulation hc hm) hl hv

theorem GlobalTime.hit (h : GlobalTime R C T) (x : ℝ) : R x (T x) :=
  (h.hit_iff x _).mpr rfl

theorem GlobalTime.unique_hit (h : GlobalTime R C T) (x : ℝ) : ∃! u, R x u :=
  ⟨T x, h.hit x, fun u => (h.hit_iff x u).mp⟩

theorem GlobalTime.bounded (h : GlobalTime R C T) : ∃ B : ℝ, ∀ x, |T x| ≤ B := by
  refine ⟨C + |T 0|, fun x => ?_⟩
  calc
    |T x| = |T x - T 0 + T 0| := by rw [sub_add_cancel]
    _ ≤ |T x - T 0| + |T 0| := abs_add_le _ _
    _ ≤ C + |T 0| := add_le_add_left (h.variation x 0) _

theorem GlobalTime.compact_range (h : GlobalTime R C T) : IsCompact (range T) :=
  h.periodic.compact_of_continuous (by positivity) h.continuous

theorem GlobalTime.compact_graph (h : GlobalTime R C T) {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {p : Param | p.1 ∈ K ∧ R p.1 p.2} := by
  have he : {p : Param | p.1 ∈ K ∧ R p.1 p.2} = (fun q => (q, T q)) '' K := by
    ext ⟨q, u⟩
    simp [h.hit_iff, eq_comm]
  rw [he]
  exact hK.image (continuous_id.prodMk h.continuous)

theorem GlobalTime.compact_graph_Icc (h : GlobalTime R C T) (a b : ℝ) :
    IsCompact {p : Param | p.1 ∈ Icc a b ∧ R p.1 p.2} :=
  h.compact_graph isCompact_Icc

end Flight
end Neck
