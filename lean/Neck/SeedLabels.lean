-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Seed
public import Neck.Barrier
public import Neck.Axis

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

theorem Chambers.divider_eq {P : Problem} {p : Param}
    (h : Chambers p.1 (P.energy p) (P.neck p) (P.room p .a) (P.room p .b)) :
    ∃ f : SphereCoord → Phase,
      let D := Metric.sphere (0 : SphereCoord) 1
      ContinuousOn f D ∧ InjOn f D ∧ P.neck p = f '' {x ∈ D | x.1 = 0} ∧
        P.divider p = f '' D := by
  obtain ⟨_, _, _, _, _, f, hc, hi, hn, hs, he, _⟩ := h
  refine ⟨f, hc, hi, hn, ?_⟩
  rw [Problem.divider, ← he, sdiff_sdiff_cancel_left hs]

theorem Chambers.compact_divider {P : Problem} {p : Param}
    (h : Chambers p.1 (P.energy p) (P.neck p) (P.room p .a) (P.room p .b)) :
    IsCompact (P.divider p) := by
  obtain ⟨f,hf,_,_,hd⟩ := h.divider_eq
  rw [hd]
  exact (isCompact_sphere _ _).image_of_continuousOn hf

namespace Chambers

variable {m E : ℝ} {N A B R : Set Phase}

theorem rooms_subset (h : Chambers m E N A B) : A ∪ B ⊆ levelOverHill m E := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := h
  rw [← he]
  exact sdiff_subset

/-- The closed sets used to separate the rooms may meet on the sphere.
Their intersection cannot meet a connected piece of the complement. -/
theorem classify (h : Chambers m E N A B) (hc : IsPreconnected R)
    (hr : R ⊆ levelOverHill m E)
    (hoff : Disjoint R (levelOverHill m E \ (A ∪ B))) : R ⊆ A ∨ R ⊆ B := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hab, hba⟩ := h
  have hsub : R ⊆ A ∪ B := fun x hx =>
    by_contra fun hn => disjoint_left.mp hoff hx ⟨hr hx, hn⟩
  have hd : R ∩ (closure A ∩ closure B) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, ha, hb⟩
    exact (hsub hx).elim (fun h => disjoint_left.mp hba h hb)
      (fun h => disjoint_left.mp hab ha h)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _ isClosed_closure
      isClosed_closure (hsub.trans (union_subset_union subset_closure subset_closure)) hd with ha | hb
  · exact Or.inl fun _ hx => (hsub hx).resolve_right (disjoint_left.mp hab (ha hx))
  · exact Or.inr fun _ hx => (hsub hx).resolve_left (disjoint_right.mp hba (hb hx))

/-- On a connected piece of a regular energy surface, one point over
the bounded Hill component suffices. Its energy fixes the whole piece. -/
theorem level_of_sample {e : ℝ} (hc : IsPreconnected R)
    (he : ∀ x ∈ R, Regular m x ∧ H m x = e)
    (hs : (R ∩ levelOverHill m E).Nonempty) : R ⊆ levelOverHill m E := by
  obtain ⟨x, hx, _, hE, hq⟩ := hs
  have ee := (he x hx).2.symm.trans hE
  have hproj : Prod.fst '' R ⊆ hill m E := by
    unfold hill at hq ⊢
    rw [connectedComponentIn_eq hq]
    apply (hc.image Prod.fst continuous_fst.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hx)
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inl ⟨y.2, (he y hy).1, (he y hy).2.trans ee⟩
  exact fun y hy => ⟨(he y hy).1, (he y hy).2.trans ee, hproj (mem_image_of_mem _ hy)⟩

/-- Either room label propagates from a single sample. -/
theorem propagate {e : ℝ} (h : Chambers m E N A B) (hc : IsPreconnected R)
    (he : ∀ x ∈ R, Regular m x ∧ H m x = e)
    (hoff : Disjoint R (levelOverHill m E \ (A ∪ B))) :
    ((R ∩ A).Nonempty → R ⊆ A) ∧ ((R ∩ B).Nonempty → R ⊆ B) := by
  have one (x) (hx : x ∈ R) (hroom : x ∈ A ∪ B) : R ⊆ A ∨ R ⊆ B :=
    h.classify hc (level_of_sample hc he ⟨x, hx, h.rooms_subset hroom⟩) hoff
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ := h
  constructor
  · rintro ⟨x, hx, ha⟩
    exact (one x hx (.inl ha)).resolve_right fun hb => disjoint_left.mp hd ha (hb hx)
  · rintro ⟨x, hx, hb⟩
    exact (one x hx (.inr hb)).resolve_left fun ha => disjoint_left.mp hd (ha hx) hb

/-- A connected part of the regular level approaching either primary
projects to the bounded Hill component. Only the configuration sets are
enlarged by the pole. -/
theorem level_of_pole (h : Chambers m E N A B) (hc : IsPreconnected R)
    (he : ∀ x ∈ R, Regular m x ∧ H m x = E)
    {q : ℝ × ℝ} (hp : q ∈ ({positionA m, positionB m} : Set (ℝ × ℝ)))
    (hq : q ∈ closure (Prod.fst '' R)) : R ⊆ levelOverHill m E := by
  have hh : q ∈ closure (hill m E) := by
    have hm : MapsTo Prod.fst (A ∪ B) (hill m E) := fun _ hx => (h.rooms_subset hx).2.2
    apply closure_mono hm.image_subset
    rcases hp with rfl | hq'
    · exact closure_mono (image_mono subset_union_left) h.2.1
    · rw [mem_singleton_iff] at hq'
      rw [hq']
      exact closure_mono (image_mono subset_union_right) h.2.2.2.1
  have join {S : Set (ℝ × ℝ)} (hs : IsPreconnected S) (hsq : q ∈ closure S) :
      IsPreconnected (insert q S) :=
    hs.subset_closure (subset_insert _ _) (insert_subset hsq subset_closure)
  have hH : q ∈ hill m E := by
    have h₀ : IsPreconnected (hill m E) := isPreconnected_connectedComponentIn
    apply (join h₀ hh).subset_connectedComponentIn _ _ (mem_insert _ _)
    · exact mem_insert_of_mem _ (mem_connectedComponentIn (Or.inr (mem_insert _ _)))
    · exact insert_subset (Or.inr hp) (connectedComponentIn_subset _ _)
  have hproj : Prod.fst '' R ⊆ hill m E := by
    unfold hill at hH ⊢
    rw [connectedComponentIn_eq hH]
    refine (subset_insert q _).trans
      ((join (hc.image _ continuous_fst.continuousOn) hq).subset_connectedComponentIn
        (mem_insert _ _) (insert_subset (Or.inr hp) ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x.2, he x hx⟩
  exact fun x hx => ⟨(he x hx).1, (he x hx).2, hproj (mem_image_of_mem _ hx)⟩

end Chambers

namespace SunSeed

/-- A connected region in the source axes containing the departing germ
and its reversal. The two samples may differ. At mass parameter `1-m`
the Sun is primary b at `(m, 0)`. After the half-turn it is primary a
at `(-m, 0)`. No invariance of either dividing sphere is required. -/
def Orientation (d : SunSeed) (P : Problem) (m : ℝ) : Prop :=
  ∃ ε > 0, ∃ R : Set Phase, IsPreconnected R ∧
    d.departure m ε ⊆ R ∧ MapsTo timeReversal (d.departure m ε) R ∧
    (∀ x ∈ R, Regular (1-m) x ∧ H (1-m) x = d.energy) ∧
    Disjoint (flipSet R) (P.divider (d.param m)) ∧
    Disjoint R (P.divider (mirror (d.param m))) ∧
    (flipSet R ∩ P.room (d.param m) .a).Nonempty ∧
    (R ∩ P.room (mirror (d.param m)) .b).Nonempty

variable {d : SunSeed} {P : Problem} {m : ℝ}

theorem reflected_level {R : Set Phase}
    (he : ∀ x ∈ R, Regular (1-m) x ∧ H (1-m) x = d.energy) :
    ∀ x ∈ flipSet R, Regular m x ∧ H m x = d.energy := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hr, hE⟩ := he x hx
  simpa only [sub_sub_cancel] using
    And.intro ((Regular_reflect (1-m) x).mpr hr) ((H_reflect (1-m) x).trans hE)

theorem Orientation.identification (h : d.Orientation P m)
    (ha : Chambers m (P.energy (d.param m)) (P.neck (d.param m))
      (P.room (d.param m) .a) (P.room (d.param m) .b))
    (hb : Chambers (1-m) (P.energy (mirror (d.param m))) (P.neck (mirror (d.param m)))
      (P.room (mirror (d.param m)) .a) (P.room (mirror (d.param m)) .b)) :
    d.Identification P m := by
  obtain ⟨ε, hε, R, hc, hu, hs, he, hda, hdb, hsa, hsb⟩ := h
  have ht : ∀ x ∈ flipSet R, Regular m x ∧ H m x = d.energy := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hr, hE⟩ := he x hx
    simpa only [sub_sub_cancel] using
      And.intro ((Regular_reflect (1-m) x).mpr hr) ((H_reflect (1-m) x).trans hE)
  have ha' := (ha.propagate (hc.image _ continuous_neg.continuousOn) ht hda).1 hsa
  have hb' := (hb.propagate hc he hdb).2 hsb
  have both : R ⊆ d.labels P m := fun x hx => ⟨ha' ⟨x, hx, rfl⟩, hb' hx⟩
  exact ⟨ε, hε, fun _ hx => ⟨both (hu hx), both (hs hx)⟩⟩

/-- An identification of both labels from the location of the primary. A connected
piece of the regular level off both dividers need only meet the local
chart and approach the Sun in position. No trajectory is required. -/
theorem labels_of_pole {R : Set Phase} (hc : IsPreconnected R)
    (he : ∀ x ∈ R, Regular (1-m) x ∧ H (1-m) x = d.energy)
    (hp : (m, 0) ∈ closure (Prod.fst '' R))
    (hda : Disjoint (flipSet R) (P.divider (d.param m)))
    (hdb : Disjoint R (P.divider (mirror (d.param m))))
    (ea : P.energy (d.param m) = d.energy) (eb : P.energy (mirror (d.param m)) = d.energy)
    (ha : Chambers m (P.energy (d.param m)) (P.neck (d.param m))
      (P.room (d.param m) .a) (P.room (d.param m) .b))
    (hb : Chambers (1-m) (P.energy (mirror (d.param m))) (P.neck (mirror (d.param m)))
      (P.room (mirror (d.param m)) .a) (P.room (mirror (d.param m)) .b)) :
    R ⊆ d.labels P m := by
  have hpa : positionA m ∈ closure (Prod.fst '' flipSet R) := by
    have hm : MapsTo Neg.neg (Prod.fst '' R) (Prod.fst '' flipSet R) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [positionA, Prod.neg_mk, neg_zero] using hm.closure continuous_neg hp
  have hpb : positionB (1-m) ∈ closure (Prod.fst '' R) := by
    simpa only [positionB, sub_sub_cancel] using hp
  have hc' : IsPreconnected (flipSet R) := hc.image _ continuous_neg.continuousOn
  have ha' := ha.level_of_pole hc' (by rw [ea]; exact reflected_level he)
    (mem_insert _ _) hpa
  have hb' := hb.level_of_pole hc (by rw [eb]; exact he) (.inr rfl) hpb
  have sa := (ha.classify hc' ha' hda).resolve_right fun h =>
    ha.2.2.2.2.1 (closure_mono (image_mono h) hpa)
  have sb := (hb.classify hc hb' hdb).resolve_left fun h =>
    hb.2.2.1 (closure_mono (image_mono h) hpb)
  exact fun x hx => ⟨sa ⟨x, hx, rfl⟩, sb hx⟩

theorem convex_wedge (r : ℝ) : Convex ℝ (wedge r) := by
  have h : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1 + z.2) :=
    ⟨fun x y => add_add_add_comm x.1 y.1 x.2 y.2, fun _ _ => (smul_add _ _ _).symm⟩
  exact convex_univ.prod (((convex_Ico 0 r).prod (convex_Ico 0 r)).inter
    (convex_halfSpace_gt h 0))

variable {r ε : ℝ} {F : ℝ × ℝ × ℝ → Phase}

/-- On each compact divider the product is negative wherever the coordinate
pair is nonzero. The wedge has a nonzero pair with nonnegative product,
so the respective wedge images avoid the two dividers. -/
theorem WedgeChart.cut (h : d.WedgeChart P m r F)
    (hA : IsCompact (P.divider (d.param m))) (hB : IsCompact (P.divider (mirror (d.param m)))) :
    ∀ z ∈ wedge r, ¬ (-F z ∈ P.divider (d.param m) ∨
      F z ∈ P.divider (mirror (d.param m))) := by
  intro z hz
  have avoid {m' : ℝ} {D : Set Phase} {x : Phase} {q : Phase → Param}
      (hh : SaddleSurface m' D q) (hc : IsCompact D) (he : q x = z.2) : x ∉ D := by
    intro hx
    have hp := hz.2.2
    have hn : q x ≠ 0 := by
      rw [he]
      intro eq
      change 0 < z.2.1 + z.2.2 at hp
      rw [eq] at hp
      simp at hp
    have hneg := hh.negative hc hx hn
    rw [he] at hneg
    exact hneg.not_ge (mul_nonneg hz.2.1.1.1 hz.2.1.2.1)
  obtain ⟨_,ht,hft⟩ := h.turned
  obtain ⟨_,hl,hfl⟩ := h.direct
  exact not_or.mpr ⟨avoid ht hA (hft z hz),avoid hl hB (hfl z hz)⟩

variable {v : Phase → ℝ}

/-- Backward confinement and approach force the stable coordinate to
vanish. Compactness of the periodic orbit makes approach in distance
sufficient even when the phase has no limit. -/
theorem StableCoordinate.departure_zero (h : d.StableCoordinate m ε v)
    (ho : PeriodicOrbit (1-m) d.energy d.neck) {x : Phase} (hx : x ∈ d.departure m ε) :
    v x = 0 := by
  obtain ⟨_, _, y, rfl, hy, ht⟩ := hx
  have near : Tendsto y atBot (𝓝ˢ d.neck) := by
    obtain ⟨γ, hγ, hn, ⟨T, hT, hp⟩, _⟩ := ho
    have hc := hp.compact_of_continuous hT.ne'
      (continuous_iff_continuousAt.mpr fun t => (hγ t).2.2.continuousAt)
    have hne := range_nonempty γ
    rw [hn] at hc hne
    exact (Metric.tendsto_nhdsSet hc hne).mpr fun _ hδ => ht.eventually (gt_mem_nhds hδ)
  have hv : Tendsto v (𝓝ˢ d.neck) (𝓝 0) := by
    intro U hU
    refine mem_nhdsSet_iff_forall.mpr fun z hz => ?_
    exact (h.zero z hz).1 (by rw [(h.zero z hz).2]; exact hU)
  let g := fun t => (v (y t))^2
  have hg : Tendsto g atBot (𝓝 0) := by
    simpa only [g, Function.comp_apply, zero_pow two_ne_zero] using (hv.comp near).pow 2
  have hd (t : ℝ) (hₜ : t ≤ 0) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    obtain ⟨⟨hr, he, hy'⟩, hε⟩ := hy t hₜ
    obtain ⟨L, hL, hl⟩ := h.decay _ hr he hε
    have dg := (hL.comp_hasDerivAt t hy').pow 2
    refine ⟨dg.differentiableAt, dg.deriv.le.trans ?_⟩
    simpa only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc]
      using mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) hl
  have ha : AntitoneOn g (Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t hₜ => (hd t hₜ).1.continuousAt.continuousWithinAt)
      (fun t hₜ => (hd t (interior_subset hₜ)).1.differentiableWithinAt)
      (fun t hₜ => (hd t (interior_subset hₜ)).2)
  have hle : g 0 ≤ 0 := ge_of_tendsto hg
    ((eventually_le_atBot 0).mono fun _ hₜ => ha hₜ le_rfl hₜ)
  exact sq_eq_zero_iff.mp (hle.antisymm (sq_nonneg _))

/-- Ordinary chart coverage of a tube and the exit sign on its unstable
axis suffice for the germ hypothesis in `WedgeChart.orientation`. -/
theorem StableCoordinate.departure_axis (h : d.StableCoordinate m ε v)
    (ho : PeriodicOrbit (1-m) d.energy d.neck)
    (cover : ∀ x, Regular (1-m) x → H (1-m) x = d.energy → Metric.infDist x d.neck < ε →
      ∃ θ u, |u| < r ∧ F (θ,u,v x) = x)
    (sign : ∀ θ u, |u| < r → F (θ,u,0) ∉ d.neck → 0 < d.exit (F (θ,u,0)) → 0 < u) :
    ∀ x ∈ d.departure m ε, ∃ θ, ∃ u ∈ Ioo 0 r, F (θ,u,0) = x := by
  intro x hx
  have hz := h.departure_zero ho hx
  obtain ⟨hpos, hn, y, rfl, hy, _⟩ := hx
  obtain ⟨⟨hr, he, _⟩, hε⟩ := hy 0 le_rfl
  obtain ⟨θ, u, hu, hf⟩ := cover _ hr he hε
  rw [hz] at hf
  exact ⟨θ, u, ⟨sign θ u hu (hf ▸ hn) (hf ▸ hpos), (le_abs_self u).trans_lt hu⟩, hf⟩

/-- A single chart connects the two half-annuli. It suffices to locate
the outgoing germ on the first axis and sample each label once, possibly
at different angles or different amplitudes. -/
theorem WedgeChart.orientation (h : d.WedgeChart P m r F) (hε : 0 < ε)
    (hA : IsCompact (P.divider (d.param m))) (hB : IsCompact (P.divider (mirror (d.param m))))
    (axis : ∀ x ∈ d.departure m ε, ∃ θ, ∃ u ∈ Ioo 0 r, F (θ,u,0) = x)
    (ha : ∃ z ∈ wedge r, -F z ∈ P.room (d.param m) .a)
    (hb : ∃ z ∈ wedge r, F z ∈ P.room (mirror (d.param m)) .b) :
    d.Orientation P m := by
  have off := h.cut hA hB
  obtain ⟨a, hza, ha⟩ := ha
  obtain ⟨b, hzb, hb⟩ := hb
  refine ⟨ε, hε, F '' wedge r, (convex_wedge r).isPreconnected.image _ h.cont,
    ?_, ?_, ?_, ?_, ?_, ⟨_, ⟨_, ⟨a, hza, rfl⟩, rfl⟩, ha⟩, ⟨_, ⟨b, hzb, rfl⟩, hb⟩⟩
  · intro x hx
    obtain ⟨θ, u, hu, rfl⟩ := axis x hx
    exact ⟨(θ,u,0), ⟨mem_univ _, ⟨⟨hu.1.le, hu.2⟩, le_rfl, hu.1.trans hu.2⟩,
      by simpa using hu.1⟩, rfl⟩
  · intro x hx
    obtain ⟨θ, u, hu, rfl⟩ := axis x hx
    exact ⟨(-θ,0,u), ⟨mem_univ _, ⟨⟨le_rfl, hu.1.trans hu.2⟩, hu.1.le, hu.2⟩,
      by simpa using hu.1⟩, (h.reverse θ u hu).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h.level z hz
  · apply disjoint_left.mpr
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hs
    exact off z hz (.inl hs)
  · apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hs
    exact off z hz (.inr hs)

/-- In the source axes the Sun is at the right. A point between
the two primaries lies farther to the right than both dividing spheres
when each sphere is expressed in these axes. No chamber label enters. -/
def Sunward (d : SunSeed) (P : Problem) (m : ℝ) (x : Phase) : Prop :=
  x.1.2 = 0 ∧ x.1.1 ∈ Ioo (-(1-m)) m ∧
    (∀ z ∈ P.divider (d.param m), -z.1.1 < x.1.1) ∧
    (∀ z ∈ P.divider (mirror (d.param m)), z.1.1 < x.1.1)

/-- Local chart of the exit axis and a geometric reference point on the
regular level. Its position is specified in the original axes. -/
def ExitChart (d : SunSeed) (P : Problem) (m : ℝ) : Prop :=
  ∃ (r ε : ℝ) (v : Phase → ℝ) (F : ℝ × ℝ × ℝ → Phase), 0 < ε ∧
    d.WedgeChart P m r F ∧ d.StableCoordinate m ε v ∧
    (∀ x, Regular (1-m) x → H (1-m) x = d.energy → Metric.infDist x d.neck < ε →
      ∃ θ u, |u| < r ∧ F (θ,u,v x) = x) ∧
    (∀ θ u, |u| < r → F (θ,u,0) ∉ d.neck → 0 < d.exit (F (θ,u,0)) → 0 < u) ∧
    ∃ z ∈ wedge r, d.Sunward P m (F z)

theorem ExitChart.orientation (h : d.ExitChart P m) (hs : d.Source m)
    (hm : m ∈ Ioo (0 : ℝ) 1) (he : lowerLevel (1-m) < d.energy)
    (ea : P.energy (d.param m) = d.energy) (eb : P.energy (mirror (d.param m)) = d.energy)
    (ha : Chambers m (P.energy (d.param m)) (P.neck (d.param m))
      (P.room (d.param m) .a) (P.room (d.param m) .b))
    (hb : Chambers (1-m) (P.energy (mirror (d.param m))) (P.neck (mirror (d.param m)))
      (P.room (mirror (d.param m)) .a) (P.room (mirror (d.param m)) .b)) :
    d.Orientation P m := by
  obtain ⟨r, _, _, F, hε, hchart, hcoord, cover, sign, z, hz, hy, hx, hA, hB⟩ := h
  have hx' : (F z).1.1 ∈ Ioo (-(1-m)) (1-(1-m)) := by rwa [sub_sub_cancel]
  obtain ⟨R, hzR, hc, hl, hp⟩ :=
    axial_arc (Ioo.one_sub_mem hm) he (hchart.level z hz).2 hy hx'
  rw [sub_sub_cancel] at hp
  have ha' : Disjoint (flipSet R) (P.divider (d.param m)) := by
    apply disjoint_left.mpr
    rintro _ ⟨y, hY, rfl⟩ ht
    have ht' := hA _ ht
    change - -y.1.1 < (F z).1.1 at ht'
    rw [neg_neg] at ht'
    exact ht'.not_ge (hl _ hY).2.2
  have hb' : Disjoint R (P.divider (mirror (d.param m))) :=
    disjoint_left.mpr fun _ hY ht => (hB _ ht).not_ge (hl _ hY).2.2
  have both := labels_of_pole hc (fun x h => ⟨(hl x h).1,(hl x h).2.1⟩)
    hp ha' hb' ea eb ha hb hzR
  exact hchart.orientation hε
    (Chambers.compact_divider (P := P) (p := d.param m) ha)
    (Chambers.compact_divider (P := P) (p := mirror (d.param m)) hb)
    (hcoord.departure_axis hs.1 cover sign)
    ⟨z,hz,both.1⟩ ⟨z,hz,both.2⟩

end SunSeed

/-- Restrict the source examples to a symmetric band on which the
chambers are available. Examples outside that band need no labels. -/
theorem SeedInput.of_orientation {P : Problem} {U : Set Param} {m : ℝ} {D : Set SunSeed}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hs : SymmetricSunExamples m D)
    (hu : Band P.gap U) (hr : MapsTo mirror U U)
    (hc : ∀ p ∈ U, Chambers p.1 (P.energy p) (P.neck p) (P.room p .a) (P.room p .b))
    (ho : ∀ d ∈ D, d.param m ∈ U → d.Orientation P m) : SeedInput P := by
  refine ⟨m, hm, {d ∈ D | d.param m ∈ U}, ⟨?_, fun d hd => hs.2 d hd.1⟩, ?_⟩
  · obtain ⟨r, hr', _, hf⟩ := hu.2.2.2 m ⟨hm.1, hm.2.trans (by norm_num)⟩
    intro δ hδ
    obtain ⟨d, hd, h₁, h₂⟩ := hs.1 (min δ r) (lt_min hδ hr')
    have hlt : d.energy - lowerLevel (1-m) < min δ r := by linarith only [h₂]
    refine ⟨d, ⟨hd, ?_⟩, h₁, h₂.trans_le (add_le_add_right (min_le_left _ _) _)⟩
    change d.energy - lowerLevel (1-m) ∈ fiber U m
    rw [hf]
    exact ⟨sub_pos.mpr h₁, hlt.trans_le (min_le_right _ _)⟩
  · rintro d ⟨hd, hp⟩
    exact (ho d hd hp).identification (hc (d.param m) hp)
      (hc (mirror (d.param m)) (hr hp))

end Neck
