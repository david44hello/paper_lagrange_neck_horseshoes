-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Inputs

@[expose] public section
noncomputable section
namespace Neck

open Set

variable {Y : Type*} [MetricSpace Y]

namespace ReturnHorseshoe

variable {φ : Flow ℝ Y} (h : ReturnHorseshoe φ)

theorem mem_S {y : Y} :
    y ∈ h.S ↔ ∃ j < h.k, ∃ x ∈ h.Λ, h.F^[j] x = y := by
  simp only [S, mem_iUnion, mem_image, exists_prop]

theorem subset_S : h.Λ ⊆ h.S :=
  fun x hx => h.mem_S.mpr ⟨0, h.stride_pos, x, hx, rfl⟩

theorem S_subset : h.S ⊆ h.D := by
  intro y hy
  obtain ⟨j, hj, x, hx, rfl⟩ := h.mem_S.mp hy
  exact h.interim j hj hx

theorem continuousOn_F : ContinuousOn h.F h.D :=
  φ.cont'.comp_continuousOn (h.continuous.prodMk continuousOn_id)

theorem compact_S : IsCompact h.S := by
  apply (finite_lt_nat h.k).isCompact_biUnion
  intro j hj
  change j < h.k at hj
  apply h.compact.image_of_continuousOn
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact h.continuousOn_F.comp (ih (by omega)) (h.interim j (by omega))

theorem mapsTo_S : MapsTo h.F h.S h.S := by
  intro y hy
  obtain ⟨j, hj, x, hx, rfl⟩ := h.mem_S.mp hy
  rw [← Function.iterate_succ_apply' h.F]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with he | hl
  · rw [he]
    exact h.subset_S (mapsTo_iff_image_subset.mpr h.onto.le hx)
  · exact h.mem_S.mpr ⟨j + 1, hl, x, hx, rfl⟩

/-- At the start of a block, lift through the entire block to find
the preceding section point. No inverse return map is assumed. -/
theorem surjOn_S : SurjOn h.F h.S h.S := by
  intro y hy
  obtain ⟨j, hj, x, hx, rfl⟩ := h.mem_S.mp hy
  cases j with
  | zero =>
    obtain ⟨z, hz, he⟩ := h.onto.ge hx
    have hk := h.stride_pos
    refine ⟨h.F^[h.k - 1] z, h.mem_S.mpr ⟨h.k - 1, by omega, z, hz, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' h.F, show (h.k - 1).succ = h.k by omega]
    exact he
  | succ j =>
    exact ⟨h.F^[j] x, h.mem_S.mpr ⟨j, by omega, x, hx, rfl⟩,
      (Function.iterate_succ_apply' h.F j x).symm⟩

theorem image_S : h.F '' h.S = h.S :=
  Subset.antisymm h.mapsTo_S.image_subset h.surjOn_S

theorem S_subset_K : h.S ⊆ h.K := fun x hx =>
  ⟨x, hx, 0, ⟨le_rfl, (h.positive x (h.S_subset hx)).le⟩, φ.map_zero_apply x⟩

/-- The sweep meets the original section exactly at the intermediate returns. -/
theorem K_inter_B : h.K ∩ h.B = h.S := by
  refine Subset.antisymm ?_ (subset_inter h.S_subset_K (h.S_subset.trans h.domain_subset))
  rintro _ ⟨⟨x, hx, t, ⟨hl, hu⟩, rfl⟩, hb⟩
  rcases hl.eq_or_lt with rfl | hp
  · rwa [φ.map_zero_apply]
  rcases hu.eq_or_lt with rfl | ht
  · exact h.mapsTo_S hx
  exact (h.first x (h.S_subset hx) t ⟨hp, ht⟩ hb).elim

theorem first_S (x : Y) (hx : x ∈ h.S) (t : ℝ) (ht : t ∈ Ioo 0 (h.ρ x)) :
    φ t x ∉ h.S :=
  fun hy => h.first x (h.S_subset hx) t ht (h.domain_subset (h.S_subset hy))

/-- Parametrizing each arc by the unit interval keeps the source compact
even when the original return domain is noncompact. -/
theorem compact_K : IsCompact h.K := by
  let f : Y × ℝ → Y := fun p => φ (p.2 * h.ρ p.1) p.1
  have hf : ContinuousOn f (h.S ×ˢ Icc (0 : ℝ) 1) := by
    have hr : ContinuousOn (fun p : Y × ℝ => h.ρ p.1) (h.S ×ˢ Icc (0 : ℝ) 1) :=
      h.continuous.comp continuous_fst.continuousOn (fun _ hp => h.S_subset hp.1)
    exact φ.cont'.comp_continuousOn
      ((continuous_snd.continuousOn.mul hr).prodMk continuous_fst.continuousOn)
  have he : h.K = f '' (h.S ×ˢ Icc (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      have hp := h.positive x (h.S_subset hx)
      refine ⟨(x, t / h.ρ x), ⟨hx, div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩, ?_⟩
      exact congrArg (fun s => φ s x) (div_mul_cancel₀ t hp.ne')
    · rintro ⟨⟨x, u⟩, hx, rfl⟩
      have hp := (h.positive x (h.S_subset hx.1)).le
      exact ⟨x, hx.1, u * h.ρ x, ⟨mul_nonneg hx.2.1 hp,
        mul_le_of_le_one_left hp hx.2.2⟩, rfl⟩
  rw [he]
  exact (h.compact_S.prod isCompact_Icc).image_of_continuousOn hf

theorem roof_bounds :
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ h.S, h.ρ x ∈ Icc a b := by
  have hr := h.continuous.mono h.S_subset
  obtain ⟨a, ha, hl⟩ := h.compact_S.exists_forall_le' hr
    (fun x hx => h.positive x (h.S_subset hx))
  obtain ⟨b, hu⟩ := h.compact_S.bddAbove_image hr
  exact ⟨a, b, ha, fun x hx => ⟨hl x hx, hu (mem_image_of_mem _ hx)⟩⟩

/-- In a time step of size at most the minimum roof, one can only need
the current arc, its successor, or one preceding arc. -/
theorem mapsTo_K_of_abs_le {a : ℝ} (hl : ∀ x ∈ h.S, a ≤ h.ρ x)
    {s : ℝ} (hs : |s| ≤ a) : MapsTo (φ s) h.K h.K := by
  rintro _ ⟨x, hx, t, ⟨ht, ht'⟩, rfl⟩
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  rw [← φ.map_add]
  by_cases hn : s + t < 0
  · obtain ⟨y, hy, he⟩ := h.surjOn_S hx
    refine ⟨y, hy, s + t + h.ρ y, ⟨by linarith [hl y hy], by linarith⟩, ?_⟩
    rw [φ.map_add, show φ (h.ρ y) y = x from he]
  by_cases hp : h.ρ x < s + t
  · have hy := h.mapsTo_S hx
    refine ⟨h.F x, hy, s + t - h.ρ x, ⟨by linarith, by linarith [hl _ hy]⟩, ?_⟩
    change φ _ (φ (h.ρ x) x) = _
    rw [← φ.map_add, sub_add_cancel]
  exact ⟨x, hx, s + t, ⟨le_of_not_gt hn, le_of_not_gt hp⟩, rfl⟩

/-- Divide an arbitrary signed time into equal short steps. -/
theorem invariant_K : IsInvariant φ h.K := by
  obtain ⟨a, _, ha, hb⟩ := h.roof_bounds
  intro t
  obtain ⟨n, hn⟩ := exists_lt_nsmul ha |t|
  rw [nsmul_eq_mul] at hn
  have hn' : (0 : ℝ) < n := pos_of_mul_pos_left ((abs_nonneg _).trans_lt hn) ha.le
  have hs : |t / n| ≤ a := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm]
    exact hn.le
  have hstep := h.mapsTo_K_of_abs_le (fun x hx => (hb x hx).1) hs
  have steps (i : ℕ) : MapsTo (φ (i • (t / n))) h.K h.K := by
    induction i with
    | zero => rw [zero_smul, φ.map_zero]; exact mapsTo_id _
    | succ i ih =>
      intro y hy
      rw [succ_nsmul, φ.map_add]
      exact ih (hstep hy)
  simpa only [nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne'] using steps n

/-- Extend the symbolic code off the horseshoe for the ambient-function
convention in `FullShiftRoof`. No continuity is claimed off `Λ`. -/
theorem exists_code :
    ∃ c : Y → ℤ → Bool, ContinuousOn c h.Λ ∧ SurjOn c h.Λ univ ∧
      ∀ x ∈ h.Λ, ∀ j : ℤ, c (h.F^[h.k] x) j = c x (j + 1) := by
  let c := Function.extend (Subtype.val : h.Λ → Y) h.code (fun _ _ => false)
  have hc (x : h.Λ) : c x.val = h.code x :=
    Subtype.val_injective.extend_apply h.code _ x
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, show h.Λ.domRestrict c = h.code from funext hc]
    exact h.code_continuous
  · intro w _
    obtain ⟨x, hx⟩ := h.code_surjective w
    exact ⟨x.val, x.property, (hc x).trans hx⟩
  · intro x hx j
    have hy : h.F^[h.k] x ∈ h.Λ := mapsTo_iff_image_subset.mpr h.onto.le hx
    rw [show c (h.F^[h.k] x) = _ from hc ⟨_, hy⟩, show c x = _ from hc ⟨_, hx⟩]
    exact h.shift ⟨x, hx⟩ j

/-- Pull the section, return time and code through any identification of
the swept flow with another flow, including one in physical coordinates. -/
theorem fullShiftRoof_of_conjugacy {X : Type*} [MetricSpace X]
    (ψ : Flow ℝ X) (e : h.K ≃ₜ X)
    (he : ∀ t x, ψ t (e x) = e (φ.restrict h.invariant_K t x)) :
    FullShiftRoof ψ := by
  let : CompactSpace h.K := isCompact_iff_compactSpace.mp h.compact_K
  let : CompactSpace X := e.compactSpace
  let i : X → Y := fun x => (e.symm x).val
  have hi : Continuous i := continuous_subtypeVal.comp e.symm.continuous
  have inj : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have lift (x : Y) (hx : x ∈ h.K) : ∃ z : X, i z = x := by
    refine ⟨e ⟨x, hx⟩, ?_⟩
    simp only [i, e.symm_apply_apply]
  have orbit (t : ℝ) (x : X) : i (ψ t x) = φ t (i x) := by
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [he, i, e.symm_apply_apply, Flow.coe_restrict_apply]
  let G : X → X := fun x => ψ (h.ρ (i x)) x
  have hG : Function.Semiconj i G h.F := fun x => orbit _ x
  have hk := hG.iterate_right h.k
  obtain ⟨c, hc, honto, hshift⟩ := h.exists_code
  refine ⟨i ⁻¹' h.S, i ⁻¹' h.Λ, h.ρ ∘ i, c ∘ i, h.k,
    (h.compact_S.isClosed.preimage hi).isCompact,
    (h.compact.isClosed.preimage hi).isCompact, preimage_mono h.subset_S, h.stride_pos,
    (h.continuous.mono h.S_subset).comp hi.continuousOn (mapsTo_preimage _ _),
    fun x hx => h.positive (i x) (h.S_subset hx), ?_, ?_, ?_, ?_,
    hc.comp hi.continuousOn (mapsTo_preimage _ _), ?_, ?_⟩
  · intro x hx
    change i (G x) ∈ h.S
    rw [hG x]
    exact h.mapsTo_S hx
  · intro x hx t ht ht'
    apply h.first_S (i x) hx t ht
    rw [← orbit]
    exact ht'
  · intro y
    have hy : i y ∈ h.K := (e.symm y).property
    obtain ⟨x, hx, t, ht, ht'⟩ := hy
    obtain ⟨z, rfl⟩ := lift x (h.S_subset_K hx)
    exact ⟨z, hx, t, ht, inj ((orbit t z).trans ht')⟩
  · intro x hx
    change i (G^[h.k] x) ∈ h.Λ
    rw [hk x]
    exact mapsTo_iff_image_subset.mpr h.onto.le hx
  · intro w hw
    obtain ⟨x, hx, heq⟩ := honto hw
    obtain ⟨z, rfl⟩ := lift x (h.S_subset_K (h.subset_S hx))
    exact ⟨z, hx, heq⟩
  · intro x hx j
    change c (i (G^[h.k] x)) j = c (i x) (j + 1)
    rw [hk x]
    exact hshift _ hx j

theorem fullShiftRoof : FullShiftRoof (φ.restrict h.invariant_K) :=
  h.fullShiftRoof_of_conjugacy _ (Homeomorph.refl h.K) (fun _ _ => rfl)

/-- Physical information on the return arcs. Only a derivative at time
zero is needed at each point, including the section points. -/
structure Projects (m E : ℝ) (P C : Set Phase) (π : Y → Phase) (v : Y → ℝ) : Prop where
  continuous : ContinuousOn π h.K
  injective : InjOn π h.K
  chamber : MapsTo π h.K (C ∪ P)
  energy : ∀ y ∈ h.K, Regular m (π y) ∧ H m (π y) = E
  speed : ContinuousOn v h.K
  positive : ∀ y ∈ h.K, 0 < v y
  deriv_zero : ∀ y ∈ h.K,
    HasDerivAt (fun u => π (φ u y)) (v y • field m (π y)) 0

variable {m E : ℝ} {P C : Set Phase} {π : Y → Phase} {v : Y → ℝ}

theorem Projects.deriv {h : ReturnHorseshoe φ} (hp : h.Projects m E P C π v)
    {y : Y} (hy : y ∈ h.K) (t : ℝ) :
    HasDerivAt (fun u => π (φ u y)) (v (φ t y) • field m (π (φ t y))) t := by
  have hd := hp.deriv_zero _ (h.invariant_K t hy)
  rw [← sub_self t] at hd
  simpa only [← φ.map_add, sub_add_cancel] using hd.comp_sub_const t t

/-- Compactness makes the projection a homeomorphism onto its image.
Conjugate the restricted flow by this homeomorphism and keep its time
variable, so the positive factor in the equation of motion is retained. -/
theorem tube (hp : h.Projects m E P C π v) : Tube m E P C := by
  let : CompactSpace h.K := isCompact_iff_compactSpace.mp h.compact_K
  let L := range (h.K.domRestrict π)
  have hinj : Function.Injective (h.K.domRestrict π) :=
    fun x y he => Subtype.ext (hp.injective x.property y.property he)
  let e : h.K ≃ₜ L :=
    (hp.continuous.domRestrict.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have eval (x : h.K) : (e x).val = π x.val := rfl
  let g := φ.restrict h.invariant_K
  let ψ : Flow ℝ L := {
    toFun := fun t x => e (g t (e.symm x))
    cont' := e.continuous.comp
      (g.continuous continuous_fst (e.symm.continuous.comp continuous_snd))
    map_add' := by
      intro s t x
      rw [e.symm_apply_apply, g.map_add]
    map_zero' := by
      intro x
      rw [g.map_zero_apply, e.apply_symm_apply]
  }
  have he (t : ℝ) (x : h.K) : ψ t (e x) = e (g t x) := by
    change e (g t (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨L, ψ, isCompact_range hp.continuous.domRestrict, ?_, ?_,
    h.fullShiftRoof_of_conjugacy ψ e he, fun x => v (e.symm x).val,
    hp.speed.domRestrict.comp e.symm.continuous, fun x => hp.positive _ (e.symm x).property, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hp.chamber x.property
  · rintro _ ⟨x, rfl⟩
    exact hp.energy x.val x.property
  · intro y t
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [he, e.symm_apply_apply, eval]
    exact hp.deriv x.property t

end ReturnHorseshoe

end Neck
