-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Travel
public import Neck.Section

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- Choose angles in a closed turn centered at the visit over `a`.
The two endpoints may represent the same angle, but the central angle
has a unique representative. Hence every cluster point of the chosen
parameters over `a` is the central visit. -/
private theorem lift_bounded_visit {s : Sections X} {b : ℝ → X}
    (hb : Continuous b) (hp : Function.Periodic b (2 * π))
    (hi : ∀ ⦃x y : ℝ⦄, b x = b y → (x : AddCircle (2 * π)) = y)
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (b x) = b y → t = 0)
    {g : ℝ → X} {a R : ℝ} (hc : ContinuousAt g a)
    (ho : ∀ᶠ u in 𝓝 a, ∃ x t : ℝ, |t| ≤ R ∧ g u = s.flow t (b x)) :
    ∃ z : ℝ → Param, ContinuousAt z a ∧
      ∀ᶠ u in 𝓝 a, g u = s.flow (z u).2 (b (z u).1) := by
  obtain ⟨x₀, t₀, _, h₀⟩ := ho.self_of_nhds
  let K := Icc (x₀ - π) (x₀ + π) ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let F : Param → X := fun q => s.flow q.2 (b q.1)
  have hF : Continuous F :=
    s.flow.cont'.comp (continuous_snd.prodMk (hb.comp continuous_fst))
  have hnear : ∀ᶠ u in 𝓝 a, ∃ q ∈ K, g u = F q := by
    filter_upwards [ho] with u hu
    obtain ⟨x, t, ht, hx⟩ := hu
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos x (x₀ - π)
    rw [show x₀ - π + 2 * π = x₀ + π by ring] at hn
    refine ⟨(x + n • (2 * π), t), ⟨Ico_subset_Icc_self hn, abs_le.mp ht⟩, ?_⟩
    simp only [F, hp.zsmul n x, hx]
  have unique : ∀ q ∈ K, F q = g a → q = (x₀, t₀) := by
    rintro ⟨x, t⟩ ⟨hx, _⟩ he
    change s.flow t (b x) = g a at he
    have hr : s.flow (t - t₀) (b x) = b x₀ := by
      rw [sub_eq_add_neg, add_comm, s.flow.map_add, he, h₀, ← s.flow.map_add,
        neg_add_cancel, s.flow.map_zero']
    have ht := once hr
    rw [ht, s.flow.map_zero'] at hr
    have hd : |x - x₀| ≤ |2 * π| / 2 := by
      change x ∈ Icc (x₀ - π) (x₀ + π) at hx
      rw [abs_of_pos two_pi_pos, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hn := (AddCircle.norm_coe_eq_abs_iff (2 * π) two_pi_pos.ne').mpr hd
    rw [AddCircle.coe_sub, hi hr, sub_self, norm_zero] at hn
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hn.symm)) (sub_eq_zero.mp ht)
  obtain ⟨U, hU, hvis⟩ := hnear.exists_mem
  choose! z hz he using hvis
  have hm : ∀ᶠ u in 𝓝 a, z u ∈ K := eventually_of_mem hU hz
  have heq : g =ᶠ[𝓝 a] F ∘ z := eventually_of_mem hU he
  refine ⟨z, ?_, heq⟩
  unfold ContinuousAt
  rw [unique _ hm.self_of_nhds heq.self_of_nhds.symm]
  refine hK.tendsto_nhds_of_unique_mapClusterPt hm fun q hq hcl => unique q hq ?_
  have hlim := (hcl.continuousAt_comp hF.continuousAt).clusterPt
  exact eq_of_nhds_neBot (hlim.mono (hc.tendsto.congr' heq)).neBot

theorem TravelData.out_of_bounded {s : Sections X} (ht : s.TravelData) {j : Bool}
    {f : ℝ → Param} {a : ℝ} (hc : ContinuousAt (fun u => s.chart j (f u)) a)
    (ho : ∃ R : ℝ, ∀ᶠ u in 𝓝 a, |(f u).2| < s.width ∧
      ∃ x t : ℝ, |t| ≤ R ∧ s.chart j (f u) = s.flow t (s.depart x))
    (once : ∀ ⦃x y t : ℝ⦄, s.flow t (s.depart x) = s.depart y → t = 0) :
    s.OutTrace j f a := by
  obtain ⟨R, hR⟩ := ho
  obtain ⟨hw, hv⟩ := eventually_and.mp hR
  have hi : ∀ ⦃x y : ℝ⦄, s.depart x = s.depart y → (x : AddCircle (2 * π)) = y := by
    intro x y h
    exact ht.depart_orbit (t := 0) ((s.flow.map_zero' _).trans h)
  obtain ⟨z, hz, he⟩ :=
    lift_bounded_visit ht.depart_cont ht.depart_periodic hi once hc hv
  exact ⟨fun u => (z u).1, fun u => (z u).2, hz.fst, hz.snd, hw.and he⟩

theorem TravelData.in_of_bounded {s : Sections X} (ht : s.TravelData) {j : Bool}
    {f : ℝ → Param} {a : ℝ} (hc : ContinuousAt (fun u => s.chart j (f u)) a)
    (ho : ∃ R : ℝ, ∀ᶠ u in 𝓝 a, |(f u).2| < s.width ∧
      ∃ x t : ℝ, |t| ≤ R ∧ s.chart j (f u) = s.flow t (s.arrive x)) :
    s.InTrace j f a := by
  obtain ⟨R, hR⟩ := ho
  obtain ⟨hw, hv⟩ := eventually_and.mp hR
  obtain ⟨z, hz, he⟩ :=
    lift_bounded_visit ht.arrive_cont ht.arrive_periodic ht.arrive_inj ht.arrive_once hc hv
  refine ⟨fun u => s.arrive (z u).1, fun u => (z u).2,
    ht.arrive_cont.continuousAt.comp hz.fst, hz.snd, ?_⟩
  filter_upwards [hw, he] with u hu heq
  exact ⟨hu, ⟨(z u).1, rfl⟩, heq⟩

end Sections
end Neck
