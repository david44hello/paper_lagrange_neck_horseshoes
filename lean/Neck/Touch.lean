-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Forms

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X]

/-- The transported graph detects coincidence of the two flow saturations.
At a zero of the discrepancy, the graph and the full arrival lift pass
through the same visit, so the local clock identifies their times nearby. -/
theorem transport_test {s : Sections X} {d : ℝ → ℝ} (c : s.Transport d)
    (ht : s.TravelData) (hl : s.LocalClock)
    (hi : ∀ θ, s.chart false (θ,0) = s.arrive θ)
    (hstrip : ∀ θ v, |v| < s.width → s.chart false (θ,v) ∈ Set.range s.arrive → v = 0)
    (ha : s.ContactArea) {D : C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (he : ∀ θ, D θ = d θ) : s.Coincide ↔ discrepancyB D = 0 := by
  constructor
  · intro hc
    by_contra hB
    obtain ⟨b, hb, hn, E, _, _, _, a, _⟩ := ha d c
    obtain ⟨⟨x, _, hx⟩, y, _, hy⟩ := discrepancy_both_signs_of_B_pos he hb hn a.area_vanishes
      (lt_of_le_of_ne (discrepancyB_nonneg D) (Ne.symm hB))
    obtain ⟨θ₀, hz⟩ := intermediate_value_univ y x c.analytic.continuous
      (show (0 : ℝ) ∈ Icc (d y) (d x) from ⟨hy.le, hx.le⟩)
    obtain ⟨_, T, hT⟩ := ht.global_time_of_coincide hc
    obtain ⟨A, hA, hhit⟩ := ht.lift_full hT.continuous hT.hit
    have hit := c.graph θ₀
    rw [hz, hi] at hit
    have htime : T (c.source θ₀) = c.time θ₀ :=
      ht.hit_unique (hT.hit _) ⟨θ₀, hit.symm⟩
    have heq : s.arrive θ₀ = s.arrive (A (c.source θ₀)) := by
      rw [← hit, ← htime, hhit]
    obtain ⟨n, hθ⟩ := angle_shift (ht.arrive_inj heq)
    let B : ℝ → ℝ := fun θ => A (c.source θ) + n • (2 * π)
    have hBcont : Continuous B := (hA.comp c.source_cont).add continuous_const
    have hvisit (θ : ℝ) :
        s.flow (T (c.source θ)) (s.depart (c.source θ)) = s.chart false (B θ, 0) := by
      rw [hi, hhit, show B θ = A (c.source θ) + n • (2 * π) from rfl,
        ht.arrive_periodic.zsmul n]
    let visit : ℝ → Param × Param := fun θ => ((c.source θ, T (c.source θ)), (B θ, 0))
    have hv : Continuous visit :=
      (c.source_cont.prodMk (hT.continuous.comp c.source_cont)).prodMk
        (hBcont.prodMk continuous_const)
    have hcenter : visit θ₀ = ((c.source θ₀, c.time θ₀), (θ₀, d θ₀)) := by
      simp only [visit, htime, show B θ₀ = θ₀ from hθ.symm, hz]
    obtain ⟨f, _, hf⟩ := hl _ _ _ _ (c.in_strip θ₀) (c.graph θ₀)
    have hgraph := ((c.source_cont.prodMk c.time_cont).prodMk
      (continuous_id.prodMk c.analytic.continuous)).tendsto θ₀
    have hnear := hgraph.eventually hf
    rw [← hcenter] at hf
    have hzero : d =ᶠ[𝓝 θ₀] fun _ => (0 : ℝ) := by
      filter_upwards [hnear, (hv.tendsto θ₀).eventually hf] with θ h₁ h₂
      have heTime : c.time θ = T (c.source θ) :=
        (h₁ (c.graph θ)).trans (h₂ (hvisit θ)).symm
      apply hstrip θ _ (c.in_strip θ)
      rw [← c.graph, heTime]
      exact hT.hit _
    have hall := c.analytic.eq_of_eventuallyEq analyticOnNhd_const hzero
    exact hx.ne' (congrFun hall x)
  · intro hB
    have hz := (discrepancyB_eq_zero_iff_of_agree he).mp hB
    have hit (θ : ℝ) : s.flow (c.time θ) (s.depart (c.source θ)) = s.arrive θ := by
      obtain ⟨u, hu, heq⟩ := c.periodic.exists_mem_Ico two_pi_pos θ 0
      have hzero : d θ = 0 := heq.trans (hz u (Ico_subset_Icc_self (by simpa using hu)))
      rw [c.graph, hzero, hi]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, t, rfl⟩
      refine ⟨c.inv x, t - c.time (c.inv x), ?_⟩
      rw [← hit, c.right_inv x, ← s.flow.map_add, sub_add_cancel]
    · rintro _ ⟨θ, t, rfl⟩
      exact ⟨c.source θ, t + c.time θ, by rw [s.flow.map_add, hit]⟩

end Sections
end Neck
