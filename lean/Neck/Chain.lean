-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Collar

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace Sections

/-- A continuous arc in the incoming circle has analytic time by the height
equation. Its tangent has only an angular component, which cannot vanish
because the source and time coordinates give an immersion. -/
theorem analytic_hit_arc {A : ℝ × ℝ → HitVars} {T B : ℝ → ℝ} {x : ℝ}
    (ha : AnalyticAt ℝ A (x, T x))
    (htrans : deriv (fun t => (A (x, t)).2.2) (T x) ≠ 0)
    (hinj : Function.Injective (fderiv ℝ A (x, T x)))
    (hc : ContinuousAt T x)
    (he : ∀ᶠ y in 𝓝 x, A (y, T y) = (B y, 0, 0)) :
    AnalyticAt ℝ T x ∧ AnalyticAt ℝ B x ∧
      fderiv ℝ A (x, T x) (1, deriv T x) = (deriv B x, 0, 0) ∧ deriv B x ≠ 0 := by
  have ht : AnalyticAt ℝ T x := by
    apply analyticAt_of_implicit_scalar (f := fun z => (A z).2.2)
      (analyticAt_snd.comp (analyticAt_snd.comp ha)) htrans hc
    exact he.mono fun _ h => congrArg (fun v : HitVars => v.2.2) h
  have hb : AnalyticAt ℝ B x := by
    apply (analyticAt_fst.comp (ha.comp_of_eq (analyticAt_id.prod ht) rfl)).congr
    exact he.mono fun _ h => congrArg Prod.fst h
  have hd : fderiv ℝ A (x, T x) (1, deriv T x) = (deriv B x, 0, 0) := by
    have hpath := (hasDerivAt_id' x).prodMk ht.differentiableAt.hasDerivAt
    have hzero := hasDerivAt_const x (0 : ℝ)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt x hpath).unique
      ((hb.differentiableAt.hasDerivAt.prodMk (hzero.prodMk hzero)).congr_of_eventuallyEq he)
  refine ⟨ht, hb, hd, fun hz => ?_⟩
  rw [hz] at hd
  have hz' : (1, deriv T x) = (0 : ℝ × ℝ) := hinj (hd.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hz')

/- The source-time plane has basis (1,b), (0,1), where b is the time
derivative along the arc. Height detects the second coefficient. -/
private theorem hit_linear_isInvertible {D : (ℝ × ℝ) →L[ℝ] HitVars}
    {L : HitVars →L[ℝ] HitVars} {a b : ℝ}
    (htan : D (1, b) = (a, 0, 0)) (ha : a ≠ 0) (htr : (D (0, 1)).2.2 ≠ 0)
    (hL : ∀ z, L z = D (z.1, z.2.2) - (0, z.2.1, 0)) :
    L.IsInvertible := by
  have hk : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change L z = 0 at hz
    have hsplit : (z.1, z.2.2) =
        z.1 • ((1, b) : ℝ × ℝ) + (z.2.2 - z.1 * b) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hL, sub_eq_zero, hsplit, map_add, map_smul, map_smul, htan] at hz
    have ht : z.2.2 - z.1 * b = 0 := by
      have hh := congrArg (fun v : HitVars => v.2.2) hz
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_right htr
    rw [ht, zero_smul, add_zero] at hz
    have hx : z.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst hz : z.1 * a = 0)).resolve_right ha
    rw [hx, zero_smul] at hz
    rw [hx, zero_mul, sub_zero] at ht
    have hr := congrArg (fun v : HitVars => v.2.1) hz.symm
    exact Prod.ext hx (Prod.ext hr ht)
  exact ⟨ContinuousLinearEquiv.ofBijective L hk
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk), rfl⟩

private theorem hit_fderiv_isInvertible {A : ℝ × ℝ → HitVars} {x θ u a b : ℝ}
    (ha : AnalyticAt ℝ A (x, u))
    (htrans : deriv (fun t => (A (x, t)).2.2) u ≠ 0)
    (htan : fderiv ℝ A (x, u) (1, b) = (a, 0, 0)) (hne : a ≠ 0) :
    (fderiv ℝ (fun v : HitVars => A (θ + v.1, v.2.2) - (θ, v.2.1, 0))
      (x - θ, 0, u)).IsInvertible := by
  have hd := ha.differentiableAt.hasFDerivAt
  have ht : (fderiv ℝ A (x, u) (0, 1)).2.2 ≠ 0 := by
    have he := (hd.snd.snd.comp_hasDerivAt u
      ((hasDerivAt_const u x).prodMk (hasDerivAt_id' u))).deriv
    exact fun hz => htrans (he.trans hz)
  refine hit_linear_isInvertible htan hne ht ?_
  let v : HitVars := (x - θ, 0, u)
  have hd' : HasFDerivAt A (fderiv ℝ A (x, u)) (θ + v.1, v.2.2) := by
    simpa [v] using hd
  have hv := hasFDerivAt_id (𝕜 := ℝ) v
  have hF := (hd'.comp v ((hv.fst.const_add θ).prodMk hv.snd.snd)).sub
    ((hasFDerivAt_const θ v).prodMk (hv.snd.fst.prodMk (hasFDerivAt_const (0 : ℝ) v)))
  intro z
  exact DFunLike.congr_fun hF.fderiv z

variable {X : Type*} [MetricSpace X] {s : Param → Sections X}
  {c : Clocks s} {p : Param} {x θ u : ℝ} {V : Set Param}

/-- Local coordinates of the Hamiltonian trajectory with arguments
(parameter, source angle, time) and values (angle, radius, height).
The equivalence with the annular chart is local in all five arguments. -/
structure HitCoordinates (c : Clocks s) (p : Param) (x θ u : ℝ) where
  coord : Param × ℝ × ℝ → HitVars
  analytic : AnalyticAt ℝ coord (p, x, u)
  chart_iff : ∀ᶠ z : (Param × ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((p, x, u), θ, 0),
    c.ham z.1.1 z.1.2.2 ((s z.1.1).depart z.1.2.1) = (s z.1.1).chart false z.2 ↔
      coord z.1 = (z.2.1, z.2.2, 0)
  transverse : deriv (fun t => (coord (p, x, t)).2.2) u ≠ 0
  immersion : Function.Injective (fderiv ℝ (fun z : ℝ × ℝ => coord (p, z)) (x, u))

theorem width_lower_of_continuousAt (hw : ContinuousAt (fun q => (s q).width) p)
    (hp : 0 < (s p).width) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width := by
  obtain ⟨δ, hd, hlt⟩ := exists_between hp
  exact ⟨δ, hd, (hw.tendsto.eventually_const_lt hlt).mono fun _ h => h.le⟩

private theorem HitCoordinates.analytic_slice (h : HitCoordinates c p x θ u) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => h.coord (p, z)) (x, u) :=
  h.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem HitCoordinates.coord_arc {T B : ℝ → ℝ}
    (h : HitCoordinates c p x (B x) (T x))
    (ht : ContinuousAt T x) (hb : ContinuousAt B x)
    (harc : ∀ᶠ y in 𝓝 x, c.ham p (T y) ((s p).depart y) = (s p).chart false (B y, 0)) :
    ∀ᶠ y in 𝓝 x, h.coord (p, y, T y) = (B y, 0, 0) := by
  have hc : Tendsto (fun y => ((p, y, T y), B y, (0 : ℝ))) (𝓝 x)
      (𝓝 ((p, x, T x), B x, 0)) :=
    (continuousAt_const.prodMk (continuousAt_id.prodMk ht)).prodMk
      (hb.prodMk continuousAt_const)
  filter_upwards [harc, hc.eventually h.chart_iff] with y hy hiff
  exact hiff.mp hy

/-- One continuous local arc of exact Hamiltonian hits suffices for
regularity with respect to the offset, radius and time. -/
theorem HitCoordinates.simpleHit (h : HitCoordinates c p x θ u)
    (hV : V ∈ 𝓝 p) (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width)
    {T B : ℝ → ℝ} (ht : ContinuousAt T x) (hb : ContinuousAt B x)
    (hu : T x = u) (hθ : B x = θ)
    (harc : ∀ᶠ y in 𝓝 x, c.ham p (T y) ((s p).depart y) = (s p).chart false (B y, 0)) :
    SimpleHit (Hits c V) (p, θ) (x - θ, 0, u) := by
  subst u θ
  have he := h.coord_arc ht hb harc
  obtain ⟨_, _, htan, hne⟩ :=
    analytic_hit_arc h.analytic_slice h.transverse h.immersion ht he
  let w : Slice × HitVars := ((p, B x), x - B x, 0, T x)
  let G : Slice × HitVars → Param × ℝ × ℝ :=
    fun z => (z.1.1, z.1.2 + z.2.1, z.2.2.2)
  let F : Slice × HitVars → HitVars :=
    fun z => h.coord (G z) - (z.1.2, z.2.2.1, 0)
  have hG : AnalyticAt ℝ G w :=
    (analyticAt_fst.comp analyticAt_fst).prod
      (((analyticAt_snd.comp analyticAt_fst).add (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))
  have hG0 : G w = (p, x, T x) := by simp [G, w]
  have hF : AnalyticAt ℝ F w := (h.analytic.comp_of_eq hG hG0).sub
    ((analyticAt_snd.comp analyticAt_fst).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).prod analyticAt_const))
  refine ⟨F, hF, ?_, ?_⟩
  · rw [← fderiv_vertical hF.differentiableAt]
    exact hit_fderiv_isInvertible (θ := B x) h.analytic_slice h.transverse htan hne
  have hF0 : F w = 0 := by
    unfold F
    rw [hG0, sub_eq_zero]
    exact he.self_of_nhds
  have hc : Tendsto (fun z : Slice × HitVars => (G z, z.1.2, z.2.2.1)) (𝓝 w)
      (𝓝 ((p, x, T x), B x, 0)) := by
    rw [← hG0]
    exact hG.continuousAt.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd.snd.fst)
  obtain ⟨δ, hd, hδ⟩ := hw
  have hq : Tendsto (fun z : Slice × HitVars => z.1.1) (𝓝 w) (𝓝 p) :=
    continuousAt_fst.fst
  have hr : ∀ᶠ z : Slice × HitVars in 𝓝 w, |z.2.2.1| < δ :=
    continuousAt_snd.snd.fst.abs.eventually_lt continuousAt_const (by simpa [w] using hd)
  change ∀ᶠ z in 𝓝 w, Hits c V z.1 z.2 ↔ F z = F w
  filter_upwards [hc.eventually h.chart_iff, hq.eventually hV,
    hq.eventually hδ, hr] with z hi hz hzδ hzr
  rw [hF0]
  exact ⟨fun hhit => sub_eq_zero.mpr (hi.mp hhit.2.2),
    fun hzero => ⟨hz, hzr.trans_le hzδ, hi.mpr (sub_eq_zero.mp hzero)⟩⟩

private theorem flow_period_of_eq {φ : Flow ℝ X} {y : X} {a b : ℝ}
    (h : φ a y = φ b y) : φ (a - b) y = y := by
  rw [sub_eq_neg_add, φ.map_add, h, ← φ.map_add, neg_add_cancel, φ.map_zero']

/-- At an arrival, uniqueness of Reeb time forces uniqueness of Hamiltonian
time. A nonzero Hamiltonian period would make the continuous Reeb time
along this orbit periodic, whereas the two clock identities make it onto. -/
theorem Clocks.ham_time_injective (ht : (s p).TravelData)
    (hrc : Continuous (c.toReeb p))
    (hr : ∀ t y, (s p).flow (c.toReeb p (t, y)) y = c.ham p t y)
    (hh : ∀ t y, c.ham p (c.toHam p (t, y)) y = (s p).flow t y)
    (hit : c.ham p u ((s p).depart x) = (s p).arrive θ) :
    Function.Injective (fun t => c.ham p t ((s p).depart x)) := by
  let y := (s p).depart x
  let R : ℝ → ℝ := fun t => c.toReeb p (t, y)
  have hinj : Function.Injective (fun t => (s p).flow t y) := by
    intro a b hab
    change (s p).flow a y = (s p).flow b y at hab
    apply sub_eq_zero.mp
    apply ht.arrive_once (x := θ) (y := θ)
    have he : (s p).flow (R u) y = (s p).arrive θ := (hr u y).trans hit
    rw [← he, ← (s p).flow.map_add, add_comm, (s p).flow.map_add, flow_period_of_eq hab]
  have hon : range R = univ := Set.eq_univ_of_forall fun t =>
    ⟨c.toHam p (t, y), hinj ((hr _ y).trans (hh t y))⟩
  have hc : Continuous R := hrc.comp (continuous_id.prodMk continuous_const)
  intro a b hab
  change c.ham p a y = c.ham p b y at hab
  by_contra hne
  have hper : Function.Periodic R (a - b) := by
    intro t
    apply hinj
    change (s p).flow (R (t + (a - b))) y = (s p).flow (R t) y
    unfold R
    rw [hr, hr, (c.ham p).map_add, flow_period_of_eq hab]
  exact (hper.compact_of_continuous (sub_ne_zero.mpr hne) hc).ne_univ hon

private theorem lift_full_through {r : Sections X} (ht : r.TravelData) (hf : r.Full)
    {t : ℝ} (hit : r.flow t (r.depart x) = r.arrive θ) :
    ∃ T B : ℝ → ℝ, Continuous T ∧ Continuous B ∧ T x = t ∧ B x = θ ∧
      ∀ y, r.flow (T y) (r.depart y) = r.arrive (B y) := by
  obtain ⟨T, hT, hall⟩ := hf
  obtain ⟨B, hB, he⟩ := ht.lift_full hT hall
  have htime : T x = t := ht.hit_unique (hall x) ⟨θ, hit.symm⟩
  have hθ : r.arrive θ = r.arrive (B x) := by rw [← hit, ← htime, he]
  obtain ⟨n, hn⟩ := angle_shift (ht.arrive_inj hθ)
  refine ⟨T, fun y => B y + n • (2 * Real.pi), hT, hB.add continuous_const,
    htime, hn.symm, fun y => ?_⟩
  rw [he, ht.arrive_periodic.zsmul n]

/-- The regularity field of `Charts` from one full continuous Reeb flight.
The angle lift can be shifted by a turn multiple to pass through any
prescribed arrival, and the Hamiltonian time there is unique. -/
theorem regular_of_full
    (hV : V ∈ 𝓝 p) (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width)
    (ht : (s p).TravelData) (hf : (s p).Full)
    (hin : ∀ θ, (s p).chart false (θ, 0) = (s p).arrive θ)
    (hrc : Continuous (c.toReeb p)) (hhc : Continuous (c.toHam p))
    (hr : ∀ t y, (s p).flow (c.toReeb p (t, y)) y = c.ham p t y)
    (hh : ∀ t y, c.ham p (c.toHam p (t, y)) y = (s p).flow t y)
    (hcoord : ∀ x θ u, c.ham p u ((s p).depart x) = (s p).arrive θ →
      Nonempty (HitCoordinates c p x θ u)) :
    ∀ x θ u, c.ham p u ((s p).depart x) = (s p).arrive θ →
      SimpleHit (Hits c V) (p, θ) (x - θ, 0, u) := by
  intro x θ u hit
  obtain ⟨h⟩ := hcoord x θ u hit
  obtain ⟨T, B, hT, hB, htime, hθ, he⟩ := lift_full_through ht hf ((hr _ _).trans hit)
  let U : ℝ → ℝ := fun y => c.toHam p (T y, (s p).depart y)
  have hU : Continuous U := hhc.comp (hT.prodMk ht.depart_cont)
  have hu : U x = u := by
    apply Clocks.ham_time_injective ht hrc hr hh hit
    change c.ham p (U x) ((s p).depart x) = c.ham p u ((s p).depart x)
    unfold U
    rw [hh, htime, hr]
  refine h.simpleHit hV hw hU.continuousAt hB.continuousAt hu hθ ?_
  exact Eventually.of_forall fun y => ((hh _ _).trans (he y)).trans (hin _).symm

/-- The same coordinate data give the terminal graph used in `travel_analytic`.
Only the conversion from Reeb time to Hamiltonian time is needed here. -/
theorem HitCoordinates.analyticTerminal_of_full
    (ht : (s p).TravelData) (hf : (s p).Full)
    (hin : ∀ θ, (s p).chart false (θ, 0) = (s p).arrive θ)
    (hhc : Continuous (c.toHam p))
    (hh : ∀ t y, c.ham p (c.toHam p (t, y)) y = (s p).flow t y)
    (hcoord : ∀ x θ u, c.ham p u ((s p).depart x) = (s p).arrive θ →
      Nonempty (HitCoordinates c p x θ u)) :
    (s p).AnalyticTerminal := by
  intro x t θ hit
  obtain ⟨T, B, hT, hB, _, rfl, he⟩ := lift_full_through ht hf hit
  let U : ℝ → ℝ := fun y => c.toHam p (T y, (s p).depart y)
  have hU : Continuous U := hhc.comp (hT.prodMk ht.depart_cont)
  have hitU (y : ℝ) : c.ham p (U y) ((s p).depart y) = (s p).arrive (B y) :=
    (hh _ _).trans (he y)
  obtain ⟨h⟩ := hcoord x (B x) (U x) (hitU x)
  have harc := h.coord_arc hU.continuousAt hB.continuousAt
    (Eventually.of_forall fun y => (hitU y).trans (hin _).symm)
  obtain ⟨_, ha, _, hn⟩ :=
    analytic_hit_arc h.analytic_slice h.transverse h.immersion hU.continuousAt harc
  refine ⟨B, ha, hn, ?_⟩
  have hsrc : Tendsto (fun z : HitVars => z.1) (𝓝 (x, t, B x)) (𝓝 x) := continuousAt_fst
  have hc : Tendsto (fun z : HitVars => ((p, z.1, U z.1), z.2.2, (0 : ℝ)))
      (𝓝 (x, t, B x)) (𝓝 ((p, x, U x), B x, 0)) :=
    (continuous_const.prodMk (continuous_fst.prodMk (hU.comp continuous_fst))).prodMk
      (continuous_snd.snd.prodMk continuous_const) |>.continuousAt
  filter_upwards [hsrc.eventually harc, hc.eventually h.chart_iff] with z hz hi hflow
  have htime : T z.1 = z.2.1 := ht.hit_unique ⟨_, (he z.1).symm⟩ ⟨_, hflow.symm⟩
  have hhit : c.ham p (U z.1) ((s p).depart z.1) = (s p).chart false (z.2.2, 0) := by
    unfold U
    rw [hh, htime, hflow, hin]
  exact congrArg Prod.fst ((hi.mp hhit).symm.trans hz)

end Sections
end Neck
