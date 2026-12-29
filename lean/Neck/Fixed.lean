-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Chain
public import Neck.Projection
public import Neck.Rescale
public import Neck.Forms

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X] {s : Param → Sections X}
  {c : Clocks s} {p : Param} {x θ v u t : ℝ}

/-- Coordinates of the Hamiltonian trajectory at an arbitrary visit to
the incoming annulus. The last coordinate is transverse height. -/
structure ExtendedCoordinates (c : Clocks s) (p : Param) (x θ v u : ℝ) where
  coord : Param × ℝ × ℝ → HitVars
  analytic : AnalyticAt ℝ coord (p, x, u)
  chart_iff : ∀ᶠ z : (Param × ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((p, x, u), θ, v),
    c.ham z.1.1 z.1.2.2 ((s z.1.1).depart z.1.2.1) = (s z.1.1).chart false z.2 ↔
      coord z.1 = (z.2.1, z.2.2, 0)
  transverse : deriv (fun r => (coord (p, x, r)).2.2) u ≠ 0
  immersion : Function.Injective (fderiv ℝ (fun z : Param => coord (p, z)) (x, u))

def ExtendedCoordinates.toHitCoordinates (h : ExtendedCoordinates c p x θ 0 u) :
    HitCoordinates c p x θ u :=
  ⟨h.coord, h.analytic, h.chart_iff, h.transverse, h.immersion⟩

/-- Time on the family of departure trajectories, in source angle and
Hamiltonian time. Only its forward direction needs a smoothness hypothesis. -/
structure DepartureClock (c : Clocks s) (p : Param) where
  τ : Param → ℝ
  smooth : ContDiff ℝ 1 τ
  positive : ∀ x u, 0 < deriv (fun r => τ (x, r)) u
  bijective : ∀ x, Function.Bijective fun u => τ (x, u)
  orbit : ∀ x u, (s p).flow (τ (x, u)) ((s p).depart x) = c.ham p u ((s p).depart x)

namespace DepartureClock
variable (k : DepartureClock c p)

def times (x : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun u => k.τ (x, u))
    (strictMono_of_deriv_pos (k.positive x)) (k.bijective x).2

def inv (z : Param) : ℝ := (k.times z.1).symm z.2

theorem inv_apply (x u : ℝ) : k.inv (x, k.τ (x, u)) = u :=
  (k.times x).symm_apply_apply u

theorem apply_inv (x t : ℝ) : k.τ (x, k.inv (x, t)) = t :=
  (k.times x).apply_symm_apply t

theorem ham_inv (x t : ℝ) :
    c.ham p (k.inv (x, t)) ((s p).depart x) = (s p).flow t ((s p).depart x) := by
  rw [← k.orbit, k.apply_inv]

private theorem continuous_symm (T : ℝ → ℝ ≃o ℝ)
    (hc : Continuous fun z : Param => T z.1 z.2) :
    Continuous fun z : Param => (T z.1).symm z.2 :=
  (continuous_inverse_clock T hc).comp continuous_swap

theorem continuous_inv : Continuous k.inv := by
  unfold inv
  apply continuous_symm k.times
  exact k.smooth.continuous

/-- Rescale the oriented time interval to a fixed unit interval. This
gives joint C¹ regularity of elapsed time even at time zero. -/
theorem contDiff_elapsed {g : Param → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun z : Param => ∫ r in (0 : ℝ)..z.2, g (z.1, r)) := by
  let F : Param × ℝ → ℝ := fun w => g (w.1.1, w.1.2 * w.2)
  have hF : ContDiff ℝ 1 F :=
    hg.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi : ContDiff ℝ 1 (fun z : Param => ∫ r in (0 : ℝ)..1, F (z, r)) :=
    ContDiff.parametric_intervalIntegral (n := 1) hF
  have he : (fun z : Param => ∫ r in (0 : ℝ)..z.2, g (z.1, r)) =
      fun z : Param => z.2 • ∫ r in (0 : ℝ)..1, F (z, r) := by
    funext z
    simpa only [mul_zero, mul_one, F] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun r => g (z.1, r)) z.2).symm
  rw [he]
  exact contDiff_snd.smul hi

/-- Restrict the integral giving Reeb time to departures. Compactness and
positive speed give bijectivity, and the fundamental theorem of calculus
identifies the vertical derivative. -/
def ofSpeed [CompactSpace X] (f : X → ℝ) (hf : Continuous f) (hp : ∀ y, 0 < f y)
    (horbit : ∀ y t, (s p).flow (∫ r in (0 : ℝ)..t, f (c.ham p r y)) y = c.ham p t y)
    (hτ : ContDiff ℝ 1 (fun z : Param =>
      ∫ r in (0 : ℝ)..z.2, f (c.ham p r ((s p).depart z.1)))) :
    DepartureClock c p := by
  let τ : Param → ℝ := fun z => ∫ r in (0 : ℝ)..z.2, f (c.ham p r ((s p).depart z.1))
  have htime (x : ℝ) : Function.Bijective (fun u => τ (x, u)) ∧
      ∀ u, 0 < deriv (fun r => τ (x, r)) u := by
    obtain ⟨T, hT, hd, _, _⟩ := integrated_clock (c.ham p) hf hp
    have he : (fun u => τ (x, u)) = T ((s p).depart x) :=
      funext fun u => (hT _ u).symm
    rw [he]
    refine ⟨(T _).bijective, fun u => ?_⟩
    rw [(hd _ u).deriv]
    exact hp _
  exact ⟨τ, hτ, fun x => (htime x).2, fun x => (htime x).1,
    fun x => horbit ((s p).depart x)⟩

end DepartureClock

/-- The image of every neighborhood of a lift contains a relative
neighborhood in the arrival circle. The quotient map is open, and the
induced map from the compact circle is an embedding. -/
theorem arrival_lift_near {a : ℝ → X} (ha : Continuous a)
    (hper : Function.Periodic a (2 * π))
    (hinj : ∀ ⦃x y : ℝ⦄, a x = a y → (x : AddCircle (2 * π)) = y)
    {V : Set ℝ} (hV : V ∈ 𝓝 θ) :
    ∀ᶠ y in 𝓝 (a θ), y ∈ range a → ∃ b ∈ V, a b = y := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let e : AddCircle (2 * π) → X := hper.lift
  have he : Continuous e :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * π))).continuous_iff.mpr ha
  have hi : Function.Injective e := by
    intro b d
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective d
    exact fun h => hinj (x := x) (y := y) h
  have hm : (fun x : ℝ => (x : AddCircle (2 * π))) '' V ∈ 𝓝 (θ : AddCircle (2 * π)) :=
    QuotientAddGroup.isOpenMap_coe.image_mem_nhds hV
  rw [(he.isClosedEmbedding hi).isInducing.nhds_eq_comap] at hm
  obtain ⟨W, hW, hsub⟩ := mem_comap.mp hm
  filter_upwards [hW] with y hy hr
  obtain ⟨d, rfl⟩ := hr
  obtain ⟨b, hb, heq⟩ := hsub (a := (d : AddCircle (2 * π))) hy
  exact ⟨b, hb, congrArg e heq⟩

/-- An equation for nearby lifted hits also detects membership in the
whole arrival circle. For the reverse implication the angle coordinate
itself supplies the lift. -/
private theorem hit_iff_of_lift {a : ℝ → X} (ha : Continuous a)
    (hper : Function.Periodic a (2 * π))
    (hinj : ∀ ⦃x y : ℝ⦄, a x = a y → (x : AddCircle (2 * π)) = y)
    {F : Param → X} {A : Param → HitVars} {z : Param}
    (hF : ContinuousAt F z) (hA : ContinuousAt A z) (hit : F z = a θ)
    (hl : ∀ᶠ q : Param × ℝ in 𝓝 (z, θ), F q.1 = a q.2 ↔ A q.1 = (q.2, 0, 0)) :
    ∀ᶠ w in 𝓝 z, F w ∈ range a ↔ (A w).2.1 = 0 ∧ (A w).2.2 = 0 := by
  have hθ : (A z).1 = θ := congrArg Prod.fst (hl.self_of_nhds.mp hit)
  obtain ⟨U, V, hU, hz, hV, hθV, hUV⟩ := mem_nhds_prod_iff'.mp hl
  have hnear : Tendsto F (𝓝 z) (𝓝 (a θ)) := hit ▸ hF.tendsto
  have hang : Tendsto (fun w => (A w).1) (𝓝 z) (𝓝 θ) := hθ ▸ hA.fst.tendsto
  filter_upwards [hU.mem_nhds hz, hang.eventually (hV.mem_nhds hθV),
    hnear.eventually (arrival_lift_near ha hper hinj (hV.mem_nhds hθV))] with w hw hwV hlift
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := hlift h
    have hcoord := (hUV (a := (w, b)) ⟨hw, hb⟩).mp he.symm
    exact ⟨congrArg (fun a : HitVars => a.2.1) hcoord,
      congrArg (fun a : HitVars => a.2.2) hcoord⟩
  · rintro ⟨hv, hh⟩
    exact ⟨(A w).1, ((hUV (a := (w, (A w).1)) ⟨hw, hwV⟩).mpr
      (Prod.ext rfl (Prod.ext hv hh))).symm⟩

/-- Freeze the parameter and take the zero-radius slice of the joint box.
The three analytic coordinates still use Hamiltonian time. -/
theorem HitCoordinates.hitChart (h : HitCoordinates c p x θ u)
    (k : DepartureClock c p) (hout : Continuous (s p).depart)
    (ha : Continuous (s p).arrive) (hper : Function.Periodic (s p).arrive (2 * π))
    (hinj : ∀ ⦃x y : ℝ⦄, (s p).arrive x = (s p).arrive y → (x : AddCircle (2 * π)) = y)
    (hin : ∀ θ, (s p).chart false (θ, 0) = (s p).arrive θ)
    (ht : k.τ (x, u) = t) (hit : (s p).flow t ((s p).depart x) = (s p).arrive θ) :
    Nonempty ((s p).HitChart x t θ) := by
  let A : Param → HitVars := fun z => h.coord (p, z)
  let F : Param → X := fun z => (s p).flow (k.τ z) ((s p).depart z.1)
  have hA : AnalyticAt ℝ A (x, u) :=
    h.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hF : Continuous F := (s p).flow.continuous k.smooth.continuous (hout.comp continuous_fst)
  have hF₀ : F (x, u) = (s p).arrive θ := by unfold F; rw [ht, hit]
  have hl : ∀ᶠ q : Param × ℝ in 𝓝 ((x, u), θ),
      F q.1 = (s p).arrive q.2 ↔ A q.1 = (q.2, 0, 0) := by
    have hc : Tendsto (fun q : Param × ℝ => ((p, q.1), q.2, (0 : ℝ))) (𝓝 ((x, u), θ))
        (𝓝 ((p, x, u), θ, 0)) :=
      (continuous_const.prodMk continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const) |>.continuousAt
    filter_upwards [hc.eventually h.chart_iff] with q hq
    change (s p).flow (k.τ (q.1.1, q.1.2)) ((s p).depart q.1.1) = _ ↔ _
    rw [k.orbit, ← hin]
    exact hq
  exact ⟨{
    τ := u, reeb := k.τ, time_eq := ht, time_smooth := k.smooth.contDiffAt
    time_deriv := (k.positive x u).ne'
    u := fun z => (A z).1, v := fun z => (A z).2.1, w := fun z => (A z).2.2
    angle := analyticAt_fst.comp hA
    radial := analyticAt_fst.comp (analyticAt_snd.comp hA)
    height := analyticAt_snd.comp (analyticAt_snd.comp hA)
    transverse := h.transverse, rank := h.immersion
    hit_iff := hit_iff_of_lift ha hper hinj hF.continuousAt hA.continuousAt hF₀ hl
    lift := hl.mono fun _ hq he => congrArg Prod.fst (hq.mp he).symm }⟩

end Sections
end Neck
