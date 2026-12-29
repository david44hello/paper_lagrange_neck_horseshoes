-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Section
public import Neck.Flight
public import Neck.Lift

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- Primitives on the two lifted circles with a common action per turn.
The identity only concerns the endpoints of an actual continuous lifted flight. -/
structure ActionLaw (s : Sections X) (J : ℝ) (Au As : ℝ → ℝ) : Prop where
  pos : 0 < J
  unstable_cont : Continuous Au
  stable_cont : Continuous As
  unstable_step : ∀ x, Au (x + 2 * π) = Au x + J
  stable_step : ∀ x, As (x + 2 * π) = As x + J
  identity : ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ T F : ℝ → ℝ,
    ContinuousOn T (Icc a b) → ContinuousOn F (Icc a b) →
    (∀ x ∈ Icc a b, s.flow (T x) (s.depart x) = s.arrive (F x)) →
    As (F b) - As (F a) = Au b - Au a + (T b - T a)

/-- Section geometry before any continuation. Angles are compared in the
quotient by one turn. The arrival circle meets each orbit at most once. -/
structure TravelData (s : Sections X) : Prop where
  depart_cont : Continuous s.depart
  arrive_cont : Continuous s.arrive
  depart_periodic : Function.Periodic s.depart (2 * π)
  arrive_periodic : Function.Periodic s.arrive (2 * π)
  depart_orbit : ∀ ⦃x y t : ℝ⦄, s.flow t (s.depart x) = s.depart y →
    (x : AddCircle (2 * π)) = y
  arrive_inj : ∀ ⦃x y : ℝ⦄, s.arrive x = s.arrive y → (x : AddCircle (2 * π)) = y
  arrive_once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.arrive x) = s.arrive y → t = 0
  local_section : Flight.LocalSection s.Hit
  action : ∃ J Au As, s.ActionLaw J Au As

variable {s : Sections X}

theorem TravelData.arrive_closed (ht : s.TravelData) : IsClosed (range s.arrive) :=
  (ht.arrive_periodic.compact_of_continuous two_pi_pos.ne' ht.arrive_cont).isClosed

theorem TravelData.hit_unique (ht : s.TravelData) ⦃x u v : ℝ⦄
    (hu : s.Hit x u) (hv : s.Hit x v) : u = v := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  apply sub_eq_zero.mp
  apply ht.arrive_once (x := b) (y := a)
  rw [hb, ← s.flow.map_add, sub_add_cancel, ha]

theorem TravelData.hit_periodic (ht : s.TravelData) (x u : ℝ) :
    s.Hit (x + 2 * π) u ↔ s.Hit x u := by
  unfold Hit
  rw [ht.depart_periodic x]

/-- Equal terminal points force equal source angles modulo a turn,
even when the two flight times differ. -/
theorem TravelData.terminal_inj (ht : s.TravelData) {x y u v : ℝ}
    (he : s.flow u (s.depart x) = s.flow v (s.depart y)) :
    (x : AddCircle (2 * π)) = y := by
  apply ht.depart_orbit (t := -v + u)
  rw [s.flow.map_add, he, ← s.flow.map_add, neg_add_cancel, s.flow.map_zero']

/-- Descend the arrival parametrization to the compact circle. Its inverse
on the image is continuous, so the usual covering theorem lifts any path. -/
theorem TravelData.lift_arrival (ht : s.TravelData) {p : ℝ → X}
    (hc : Continuous p) (hr : ∀ x, p x ∈ range s.arrive) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x, p x = s.arrive (F x) := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let e : AddCircle (2 * π) → X := ht.arrive_periodic.lift
  have he : Continuous e :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * π))).continuous_iff.mpr
      ht.arrive_cont
  have hi : Function.Injective e := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact fun h => ht.arrive_inj (x := x) (y := y) h
  choose g hg using hr
  let f : ℝ → AddCircle (2 * π) := fun x => g x
  have hf : Continuous f := by
    apply (he.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    rwa [show e ∘ f = p from funext hg]
  obtain ⟨F, ⟨_, hF⟩, _⟩ := (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
    ⟨f, hf⟩ 0 (g 0) rfl
  exact ⟨F, F.continuous, fun x => (hg x).symm.trans (congrArg e (congrFun hF x).symm)⟩

/-- Extend the path constantly beyond both endpoints before lifting it. -/
theorem TravelData.lift_interval (ht : s.TravelData) {a b : ℝ} (hab : a ≤ b)
    {T : ℝ → ℝ} (hc : ContinuousOn T (Icc a b)) (hh : ∀ x ∈ Icc a b, s.Hit x (T x)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x ∈ Icc a b, s.flow (T x) (s.depart x) = s.arrive (F x) := by
  let q : ℝ → ℝ := fun x => projIcc a b hab x
  have hq : Continuous q := continuous_subtypeVal.comp continuous_projIcc
  have hm : ∀ x, q x ∈ Icc a b := fun x => (projIcc a b hab x).property
  have hp : Continuous (fun x => s.flow (T (q x)) (s.depart (q x))) :=
    s.flow.cont'.comp ((hc.comp_continuous hq hm).prodMk (ht.depart_cont.comp hq))
  obtain ⟨F, hF, hf⟩ := ht.lift_arrival hp (fun x => hh _ (hm x))
  refine ⟨F, hF, fun x hx => ?_⟩
  have he : q x = x := congrArg Subtype.val (projIcc_of_mem hab hx)
  simpa only [he] using hf x

/-- An angular lift over a source interval of at most one turn varies by
at most one turn between its endpoints. No monotonicity is assumed. -/
theorem TravelData.lift_turn (ht : s.TravelData) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * π) {T F : ℝ → ℝ} (hc : ContinuousOn F (Icc a b))
    (he : ∀ x ∈ Icc a b, s.flow (T x) (s.depart x) = s.arrive (F x)) :
    |F b - F a| ≤ 2 * π := by
  apply lift_turn_bound two_pi_pos hab hlen F hc
  intro x hx y hy hxy hshort heq
  have hsame : s.arrive (F y) = s.arrive (F x) := by
    rcases (abs_eq two_pi_pos.le).mp heq with h | h
    · rw [sub_eq_iff_eq_add'.mp h, ht.arrive_periodic]
    · rw [sub_eq_iff_eq_add'.mp h, ht.arrive_periodic.neg]
  have hmod := ht.terminal_inj ((he y hy).trans (hsame.trans (he x hx).symm))
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hxi : x ∈ Ico x (x + 2 * π) := ⟨le_rfl, lt_add_of_pos_right _ two_pi_pos⟩
  have hyi : y ∈ Ico x (x + 2 * π) := ⟨hxy.le, by linarith⟩
  exact hxy.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico hxi hyi).mp hmod.symm)

/-- The oscillation of time is bounded by the sum of the one-turn
oscillations of the two action primitives. -/
theorem TravelData.variation_bound (ht : s.TravelData) :
    ∃ C, Flight.VariationBound s.Hit C := by
  obtain ⟨J, Au, As, h⟩ := ht.action
  obtain ⟨Cu, hu⟩ := primitive_turn_bound two_pi_pos Au h.unstable_cont J h.unstable_step
  obtain ⟨Cs, hs⟩ := primitive_turn_bound two_pi_pos As h.stable_cont J h.stable_step
  refine ⟨Cs + Cu, ?_⟩
  intro a b hab hlen T hc hh
  obtain ⟨F, hF, he⟩ := ht.lift_interval hab hc hh
  have bound : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |T y - T x| ≤ Cs + Cu := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hd : y - x ≤ 2 * π := (sub_le_sub hy.2 hx.1).trans hlen
    have hf := fun z hz => he z (hsub hz)
    have hturn := ht.lift_turn hxy hd hF.continuousOn hf
    have hid := h.identity hxy T F (hc.mono hsub) hF.continuousOn hf
    calc
      |T y - T x| = |(As (F y) - As (F x)) - (Au y - Au x)| := by rw [hid, add_sub_cancel_left]
      _ ≤ |As (F y) - As (F x)| + |Au y - Au x| := abs_sub _ _
      _ ≤ Cs + Cu := add_le_add (hs _ _ hturn)
        (hu _ _ (by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]))
  intro x hx y hy
  rcases le_total y x with hxy | hxy
  · exact bound y hy x hx hxy
  · rw [abs_sub_comm]
    exact bound x hx y hy hxy

/-- Continuation also works with merely uncountably many source angles. -/
theorem TravelData.global_time (ht : s.TravelData)
    (hm : ¬ {x | ∃ t, s.Hit x t}.Countable) :
    ∃ C T, Flight.GlobalTime s.Hit C T := by
  obtain ⟨C, hv⟩ := ht.variation_bound
  exact ⟨C, Flight.exists_global_time ht.hit_unique ht.hit_periodic
    (s.closed_hits ht.depart_cont ht.arrive_closed) hm ht.local_section hv⟩

theorem TravelData.global_time_of_coincide (ht : s.TravelData) (h : s.Coincide) :
    ∃ C T, Flight.GlobalTime s.Hit C T :=
  ht.global_time fun hc => Set.not_countable_univ (hc.mono fun x _ => s.hit_of_coincide h x)

/-- The lift now exists on the whole line for any continuous full time. -/
theorem TravelData.lift_full (ht : s.TravelData) {T : ℝ → ℝ} (hc : Continuous T)
    (hh : ∀ x, s.Hit x (T x)) :
    ∃ A : ℝ → ℝ, Continuous A ∧ ∀ x, s.flow (T x) (s.depart x) = s.arrive (A x) :=
  ht.lift_arrival (s.flow.cont'.comp (hc.prodMk ht.depart_cont)) hh

/-- An increment law for one turn determines all integer translates. -/
theorem add_turns {f : ℝ → ℝ} {J : ℝ} (hf : ∀ x, f (x + 2 * π) = f x + J)
    (x : ℝ) (n : ℤ) : f (x + n • (2 * π)) = f x + n • J := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, add_smul, one_smul, one_smul, ← add_assoc, hf, ih, add_assoc]
  | pred n ih =>
    rw [sub_smul, sub_smul, one_smul, one_smul, ← add_sub_assoc, ← add_sub_assoc]
    apply add_right_cancel (b := J)
    rw [← hf, sub_add_cancel, sub_add_cancel, ih]

theorem angle_shift {x y : ℝ} (h : (x : AddCircle (2 * π)) = y) :
    ∃ n : ℤ, x = y + n • (2 * π) := by
  have hz : ((x - y : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  exact ⟨n, sub_eq_iff_eq_add'.mp hn.symm⟩

/-- Compare the primitive increments at the two ends of a turn.
Periodicity cancels the time contribution. Positivity forces the integer
number of turns of the terminal angle to equal one. -/
theorem TravelData.degree_one (ht : s.TravelData) {T A : ℝ → ℝ}
    (hc : Continuous T) (hp : Function.Periodic T (2 * π)) (ha : Continuous A)
    (he : ∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) (x : ℝ) :
    A (x + 2 * π) = A x + 2 * π := by
  obtain ⟨J, Au, As, h⟩ := ht.action
  have hsame : s.arrive (A (x + 2 * π)) = s.arrive (A x) := by
    rw [← he, hp, ht.depart_periodic, he]
  obtain ⟨n, hn⟩ := angle_shift (ht.arrive_inj hsame)
  have hid := h.identity (le_add_of_nonneg_right (a := x) two_pi_pos.le)
    T A hc.continuousOn ha.continuousOn (fun q _ => he q)
  rw [hn, add_turns h.stable_step, h.unstable_step, hp, sub_self, add_zero,
    add_sub_cancel_left, add_sub_cancel_left, zsmul_eq_mul] at hid
  have hone : (n : ℝ) = 1 := mul_right_cancel₀ h.pos.ne' (hid.trans (one_mul J).symm)
  have hn1 : n = 1 := by exact_mod_cast hone
  rw [hn, hn1, one_smul]

/-- A degree-one lift covers one full fundamental interval by the
intermediate value theorem. Integer translates cover the line. -/
theorem surjective_of_degree_one {A : ℝ → ℝ} (ha : Continuous A)
    (hd : ∀ x, A (x + 2 * π) = A x + 2 * π) : Function.Surjective A := by
  intro y
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos y (A 0)
  have hy : y + n • (2 * π) ∈ Icc (A 0) (A (0 + 2 * π)) := by
    rw [hd]
    exact Ico_subset_Icc_self hn
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (le_add_of_nonneg_right two_pi_pos.le)
    ha.continuousOn hy
  exact ⟨x + (-n) • (2 * π), by rw [add_turns hd, hx, neg_smul, add_neg_cancel_right]⟩

/-- Source uniqueness on each orbit and the degree-one law exclude folds. -/
theorem TravelData.strictMono (ht : s.TravelData) {T A : ℝ → ℝ} (ha : Continuous A)
    (he : ∀ x, s.flow (T x) (s.depart x) = s.arrive (A x))
    (hd : ∀ x, A (x + 2 * π) = A x + 2 * π) : StrictMono A := by
  have hi : Function.Injective A := by
    intro x y hxy
    have heq : s.flow (T x) (s.depart x) = s.flow (T y) (s.depart y) := by
      rw [he, hxy, he]
    obtain ⟨n, hn⟩ := angle_shift (ht.terminal_inj heq)
    rw [hn, add_turns hd] at hxy
    have hzero : n • (2 * π) = 0 := add_left_cancel (hxy.trans (add_zero _).symm)
    rw [hn, hzero, add_zero]
  refine (ha.strictMono_of_inj hi).resolve_right fun h => ?_
  have hl := h (lt_add_of_pos_right (0 : ℝ) two_pi_pos)
  rw [hd] at hl
  exact (lt_add_of_pos_right _ two_pi_pos).asymm hl

/-- The global flight time with its uniform bound, and a strictly increasing
degree-one lift of the terminal angle. -/
theorem travel_strict (ht : s.TravelData) (h : s.Coincide) :
    ∃ (C : ℝ) (T A : ℝ → ℝ), Flight.GlobalTime s.Hit C T ∧ Continuous A ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * π) = A x + 2 * π) ∧ StrictMono A ∧ Function.Surjective A := by
  obtain ⟨C, T, hT⟩ := ht.global_time_of_coincide h
  obtain ⟨A, ha, he⟩ := ht.lift_full hT.continuous hT.hit
  have hd := ht.degree_one hT.continuous hT.periodic ha he
  exact ⟨C, T, A, hT, ha, he, hd, ht.strictMono ha he hd, surjective_of_degree_one ha hd⟩

/-- Extra local geometry for analytic regularity. Near each lifted hit,
the terminal angles of nearby hits lie on an analytic graph with nonzero
derivative. This does not assert existence of hits at nearby source angles. -/
def AnalyticTerminal (s : Sections X) : Prop :=
  ∀ x u v, s.flow u (s.depart x) = s.arrive v →
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f x ∧ deriv f x ≠ 0 ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (x, u, v),
        s.flow p.2.1 (s.depart p.1) = s.arrive p.2.2 → p.2.2 = f p.1

theorem AnalyticTerminal.regular (hr : s.AnalyticTerminal) {T A : ℝ → ℝ}
    (hc : Continuous T) (ha : Continuous A)
    (he : ∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) (x : ℝ) :
    AnalyticAt ℝ A x ∧ deriv A x ≠ 0 := by
  obtain ⟨f, hf, hd, hlocal⟩ := hr x (T x) (A x) (he x)
  have ht : Tendsto (fun y => (y, T y, A y)) (𝓝 x) (𝓝 (x, T x, A x)) :=
    (continuous_id.prodMk (hc.prodMk ha)).continuousAt
  have heq : A =ᶠ[𝓝 x] f := (ht.eventually hlocal).mono fun y hy => hy (he y)
  exact ⟨hf.congr heq.symm, heq.deriv_eq.symm ▸ hd⟩

/-- With the extra local graph hypothesis the terminal lift is a real
analytic order isomorphism, with positive derivative and analytic inverse. -/
theorem travel_analytic (ht : s.TravelData) (h : s.Coincide) (hr : s.AnalyticTerminal) :
    ∃ (C : ℝ) (T : ℝ → ℝ) (A : ℝ ≃o ℝ), Flight.GlobalTime s.Hit C T ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * π) = A x + 2 * π) ∧
      (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧ (∀ x, AnalyticAt ℝ A.symm x) := by
  obtain ⟨C, T, A, hT, ha, he, hd, hm, hs⟩ := travel_strict ht h
  let e := hm.orderIsoOfSurjective A hs
  have hreg : ∀ x, AnalyticAt ℝ e x ∧ deriv e x ≠ 0 := hr.regular hT.continuous ha he
  refine ⟨C, T, e, hT, he, hd, fun x => (hreg x).1,
    fun x => lt_of_le_of_ne e.monotone.deriv_nonneg (hreg x).2.symm, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  apply (analyticAt_comp_iff_of_deriv_ne_zero (g := e.symm) (hreg x).1 (hreg x).2).mp
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply]
  exact analyticAt_id

/-- Coincident saturations give a continuous periodic flight time
and a surjective degree-one lift of the arrival angle. -/
theorem travel (ht : s.TravelData) (h : s.Coincide) :
    ∃ T A : ℝ → ℝ, Continuous T ∧ Function.Periodic T (2 * π) ∧
      (∀ x, s.Hit x (T x)) ∧ Continuous A ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * π) = A x + 2 * π) ∧ Function.Surjective A := by
  obtain ⟨_, T, A, hT, ha, he, hd, _, hs⟩ := travel_strict ht h
  exact ⟨T, A, hT.continuous, hT.periodic, hT.hit, ha, he, hd, hs⟩

end Sections
end Neck
