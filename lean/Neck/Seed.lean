-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Isolating
public import Neck.Connections

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-- Two isolating radii at the same parameter can be compared directly. -/
theorem IsNeck.eq_of_periodic {p : Param} {N Q : Set Phase}
    (hn : IsNeck p N) (hq : IsNeck p Q)
    (hnp : PeriodicOrbit p.1 (lowerLevel p.1 + p.2) N)
    (hqp : PeriodicOrbit p.1 (lowerLevel p.1 + p.2) Q) : N = Q := by
  obtain ⟨r, _, hN, uN⟩ := hn
  obtain ⟨s, _, hQ, uQ⟩ := hq
  rcases le_total r s with h | h
  · exact uQ _ hnp (hN.trans (Metric.ball_subset_ball h))
  · exact (uN _ hqp (hQ.trans (Metric.ball_subset_ball h))).symm

/-- The half-turn transports the isolating ball, without any chamber data. -/
theorem IsNeck.reflect {p : Param} {N : Set Phase} (hn : IsNeck p N)
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) : IsNeck (mirror p) (flipSet N) := by
  obtain ⟨r, hr, hN, huniq⟩ := hn
  unfold IsNeck mirror
  simp only [equilibrium_reflection hp, lower_reflection hp]
  refine ⟨r, hr, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_neg_neg]
    exact hN hx
  intro Q hQ hball
  have ho := hQ.reflect
  rw [sub_sub_cancel] at ho
  apply flipSet_injective
  rw [flipSet_flipSet]
  refine huniq _ ho ?_
  rintro _ ⟨x, hx, rfl⟩
  have hd := Metric.mem_ball.mp (hball hx)
  rw [← dist_neg_neg x, neg_neg] at hd
  exact hd

theorem isometry_timeReversal : Isometry timeReversal := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [timeReversal_apply, Prod.dist_eq, dist_neg_neg]

theorem PeriodicOrbit.timeReverse {m E : ℝ} {N : Set Phase}
    (h : PeriodicOrbit m E N) : PeriodicOrbit m E (timeReversal '' N) := by
  obtain ⟨γ, hγ, rfl, ⟨T, hT, hper⟩, t, ht⟩ := h
  refine ⟨_, hγ.timeReverse, ?_, ⟨T, hT, ?_⟩, -t, ?_⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨-s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨-s, by simp only [neg_neg]⟩
  · intro s
    simpa only [neg_add] using congrArg timeReversal (hper.neg (-s))
  · rw [neg_neg, neg_zero]
    exact timeReversal_involutive.injective.ne ht

/-- Time reversal fixes the inner equilibrium and hence preserves its
isolating ball. Uniqueness identifies the reversed periodic orbit. -/
theorem IsNeck.timeReversal_image {p : Param} {N : Set Phase}
    (hn : IsNeck p N) (ho : PeriodicOrbit p.1 (lowerLevel p.1 + p.2) N) :
    timeReversal '' N = N := by
  obtain ⟨_, _, hball, huniq⟩ := hn
  have hfix : timeReversal (Collinear.point (-1) p.1) = Collinear.point (-1) p.1 := by
    simp [Collinear.point, Collinear.axis, timeReversal_apply]
  refine huniq _ ho.timeReverse ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_ball, ← hfix, isometry_timeReversal.dist_eq]
  exact hball hx

theorem infDist_timeReversal {N : Set Phase} (hr : timeReversal '' N = N) (x : Phase) :
    Metric.infDist (timeReversal x) N = Metric.infDist x N := by
  simpa only [hr] using Metric.infDist_image (x := x) (t := N) isometry_timeReversal

/-- Reverse the entire local arc and its negative half-orbits, including
the uniform approach required in the definition of a variation. -/
theorem TailVariation.timeReverse {m E : ℝ} {N : Set Phase} {x u : Phase}
    (hu : TailVariation m E N false x u) (hr : timeReversal '' N = N) :
    TailVariation m E N true (timeReversal x) (timeReversal u) := by
  obtain ⟨F, hx, hd, δ, hδ, hs, ha⟩ := hu
  refine ⟨fun a t => timeReversal (F a (-t)), ?_, ?_, δ, hδ, ?_, ?_⟩
  · simp only [neg_zero, hx]
  · simp only [neg_zero]
    exact timeReversal.hasFDerivAt.comp_hasDerivAt 0 hd
  · intro a ha t ht
    exact (hs a ha (-t) (neg_nonpos.mpr ht)).timeReverse
  · intro ε hε
    filter_upwards [tendsto_neg_atTop_atBot.eventually (ha ε hε)] with t ht
    intro a hag
    rw [infDist_timeReversal hr]
    exact ht a hag

theorem PhysicalConnection.mono {m E : ℝ} {N C D : Set Phase}
    (h : PhysicalConnection m E N C) (hCD : C ⊆ D) : PhysicalConnection m E N D := by
  obtain ⟨γ, hs, hb, ht, hrest⟩ := h
  exact ⟨γ, hs, hb.mono (fun _ hx => hCD hx), ht.mono (fun _ hx => hCD hx), hrest⟩

/-- Reflect the trajectory, its two tails and both sheet variations together. -/
theorem PhysicalConnection.reflect {m E : ℝ} {N C : Set Phase}
    (h : PhysicalConnection m E N C) : PhysicalConnection (1-m) E (flipSet N) (flipSet C) := by
  obtain ⟨γ, hs, hp, hf, hd, hb, ht, u, v, hu, hv, hlin⟩ := h
  refine ⟨_, hs.reflect, hp.mono (fun _ hx => ⟨_, hx, rfl⟩),
    hf.mono (fun _ hx => ⟨_, hx, rfl⟩), ?_, ?_, ?_, -u, -v, hu.reflect, hv.reflect, ?_⟩
  · rw [range_comp' Neg.neg γ]
    exact disjoint_image_of_injective neg_injective hd
  · simpa only [infDist_flipSet] using hb
  · simpa only [infDist_flipSet] using ht
  · simpa only [field_reflect, Matrix.neg_cons, Matrix.neg_empty] using hlin.neg

/-! In the source axes the Sun has mass 1-m and horizontal position m.
The source data do not refer to a chosen problem, chamber or section. -/

/-- The local Sun half of the unstable sheet. The whole backward half-orbit
must remain near the source neck, excluding distant excursions that return
to this neighborhood. -/
def SunSeed.departure (d : SunSeed) (m ε : ℝ) : Set Phase :=
  {x | 0 < d.exit x ∧ x ∉ d.neck ∧ ∃ y : ℝ → Phase, y 0 = x ∧
    (∀ t ≤ 0, SolvesAt (1-m) d.energy y t ∧ Metric.infDist (y t) d.neck < ε) ∧
    Tendsto (fun t => Metric.infDist (y t) d.neck) atBot (𝓝 0)}

/-- Simultaneous labels expressed in the source axes. The a-side is in
the turned axes and the b-side is at the exchanged mass. -/
def SunSeed.labels (d : SunSeed) (P : Problem) (m : ℝ) : Set Phase :=
  {x | -x ∈ P.room (d.param m) .a ∧ x ∈ P.room (mirror (d.param m)) .b}

/-- Only the departing germ and its reversal need to carry these labels.
The neighborhood may depend on the example. -/
def SunSeed.Identification (d : SunSeed) (P : Problem) (m : ℝ) : Prop :=
  ∃ ε > 0, ∀ x ∈ d.departure m ε,
    x ∈ d.labels P m ∧ timeReversal x ∈ d.labels P m

/-- Separate the source examples from their local chamber identifications.
The latter are required only for the selected family at this one mass. -/
def SeedInput (P : Problem) : Prop :=
  ∃ m ∈ Ioo (0 : ℝ) (1/2), ∃ D : Set SunSeed,
    SymmetricSunExamples m D ∧ ∀ d ∈ D, d.Identification P m

namespace SunSeed

variable {d : SunSeed} {m : ℝ} {P : Problem}

theorem level (d : SunSeed) (m : ℝ) :
    lowerLevel (mirror (d.param m)).1 + (mirror (d.param m)).2 = d.energy := by
  simp [mirror, param]

/-- Sufficiently far back, every earlier point is in the same tube.
Translating time exhibits the required local negative half-orbit. -/
theorem eventually_departure {γ : ℝ → Phase} (hs : Solution (1-m) d.energy γ)
    (hd : Disjoint (range γ) d.neck)
    (hb : Tendsto (fun t => Metric.infDist (γ t) d.neck) atBot (𝓝 0))
    (hsign : ∀ᶠ t in atBot, 0 < d.exit (γ t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atBot, γ t ∈ d.departure m ε := by
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hb.eventually (gt_mem_nhds hε))
  filter_upwards [hsign, eventually_le_atBot T] with t hx ht
  refine ⟨hx, disjoint_left.mp hd (mem_range_self t), fun s => γ (t+s), by simp, ?_, ?_⟩
  · intro s hs'
    obtain ⟨hr, he, hv⟩ := hs (t+s)
    exact ⟨⟨hr, he, HasDerivAt.comp_const_add t s hv⟩,
      hT (t+s) ((add_le_of_nonpos_right hs').trans ht)⟩
  · exact hb.comp (tendsto_atBot_add_const_left _ t tendsto_id)

/-- The two labels hold simultaneously along both tails in source axes.
Symmetry recovers forward approach and the stable variation. -/
theorem Source.connection (h : d.Source m) (hi : d.Identification P m) :
    PhysicalConnection (1-m) d.energy d.neck (d.labels P m) := by
  obtain ⟨ho, hn, γ, hs, hd, hb, hsign, hsym, u, hu, hlin⟩ := h
  have hr := hn.isNeck.timeReversal_image (by rw [level]; exact ho)
  obtain ⟨ε, hε, hlabel⟩ := hi
  have hp := (eventually_departure hs hd hb hsign hε).mono (fun _ hx => hlabel _ hx)
  have h₀ : timeReversal (γ 0) = γ 0 := by simpa only [neg_zero] using (hsym 0).symm
  have hv := hu.timeReverse hr
  rw [h₀] at hv
  refine ⟨γ, hs, hp.mono (fun _ hx => hx.1), ?_, hd, hb, ?_, u, timeReversal u, hu, hv, hlin⟩
  · filter_upwards [tendsto_neg_atTop_atBot.eventually hp] with t ht
    simpa only [hsym, timeReversal_involutive _] using ht.2
  · simpa only [Function.comp_def, hsym, infDist_timeReversal hr] using
      hb.comp tendsto_neg_atTop_atBot

/-- Identify the two chosen periodic orbits by uniqueness in the source
axes, then use the same source trajectory for both physical examples. -/
theorem Source.pair (h : d.Source m) (hi : d.Identification P m)
    (hm : m ∈ Ioo (0 : ℝ) 1)
    (hna : IsNeck (d.param m) (P.neck (d.param m)))
    (hnb : IsNeck (mirror (d.param m)) (P.neck (mirror (d.param m))))
    (hoa : PeriodicOrbit m d.energy (P.neck (d.param m)))
    (hob : PeriodicOrbit (1-m) d.energy (P.neck (mirror (d.param m)))) :
    PhysicalConnection m d.energy (P.neck (d.param m)) (P.room (d.param m) .a) ∧
    PhysicalConnection (1-m) d.energy (P.neck (mirror (d.param m)))
      (P.room (mirror (d.param m)) .b) := by
  have identify {Q} (hn : IsNeck (mirror (d.param m)) Q)
      (ho : PeriodicOrbit (1-m) d.energy Q) : d.neck = Q :=
    h.2.1.isNeck.eq_of_periodic hn (by rw [level]; exact h.1) (by rw [level]; exact ho)
  have ha : flipSet d.neck = P.neck (d.param m) := by
    rw [identify (hna.reflect hm) hoa.reflect, flipSet_flipSet]
  have hb := identify hnb hob
  have hc := h.connection hi
  constructor
  · have ht := hc.reflect
    rw [sub_sub_cancel, ha] at ht
    apply ht.mono
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  · rw [← hb]
    exact hc.mono (fun _ hx => hx.2)

end SunSeed

/-- One choice of source energy works for the two mirror parameters.
In particular, neither example is at equal mass. -/
theorem SeedInput.pair {P : Problem} {U : Set Param} (h : SeedInput P)
    (hl : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m))
    (hu : Band P.gap U) (hm : MapsTo mirror U U)
    (hn : ∀ p ∈ U, IsNeck p (P.neck p)) (hg : ∀ p ∈ U, P.Geometry p) :
    ∃ p ∈ U, p.1 ∈ Ioo (0 : ℝ) (1/2) ∧ mirror p ∈ U ∧ P.energy p = P.energy (mirror p) ∧
      PhysicalConnection p.1 (P.energy p) (P.neck p) (P.room p .a) ∧
      PhysicalConnection (mirror p).1 (P.energy (mirror p)) (P.neck (mirror p))
        (P.room (mirror p) .b) := by
  obtain ⟨m, hsmall, D, ⟨hnear, hsource⟩, hlabels⟩ := h
  have hmass : m ∈ Ioo (0 : ℝ) 1 := ⟨hsmall.1, hsmall.2.trans (by norm_num)⟩
  obtain ⟨r, hr, _, hf⟩ := hu.2.2.2 m hmass
  obtain ⟨d, hd, hE⟩ := hnear r hr
  let p := d.param m
  have hp : p ∈ U := by
    change d.energy - lowerLevel (1-m) ∈ fiber U m
    rw [hf]
    exact ⟨sub_pos.mpr hE.1, by linarith only [hE.2]⟩
  have hq := hm hp
  have lower (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : P.lower x = lowerLevel x :=
    ((neckLevels_iff hx).mp (hl x hx)).1
  have ea : P.energy p = d.energy := by
    change P.lower m + (d.energy - lowerLevel (1-m)) = d.energy
    rw [lower m hmass, lower_reflection hmass]
    simp
  have eb : P.energy (mirror p) = d.energy := by
    rw [Problem.energy, lower _ (hu.2.2.1 _ hq)]
    exact d.level m
  refine ⟨p, hp, hsmall, hq, ea.trans eb.symm, ?_⟩
  rw [ea, eb]
  exact (hsource d hd).pair (hlabels d hd) hmass (hn p hp) (hn _ hq)
    (ea ▸ (hg p hp).1) (eb ▸ (hg _ hq).1)

/-- Each side admits a physical transverse connection inside the band. -/
theorem SeedInput.inside {P : Problem} {U : Set Param} (h : SeedInput P)
    (hl : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m))
    (hu : Band P.gap U) (hm : MapsTo mirror U U)
    (hn : ∀ p ∈ U, IsNeck p (P.neck p)) (hg : ∀ p ∈ U, P.Geometry p) :
    ∀ i : Side, ∃ p ∈ U, PhysicalConnection p.1 (P.energy p) (P.neck p) (P.room p i) := by
  obtain ⟨p, hp, _, hq, _, ha, hb⟩ := h.pair hl hu hm hn hg
  rintro (_ | _)
  · exact ⟨p, hp, ha⟩
  · exact ⟨mirror p, hq, hb⟩

end Neck
