-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-- Approach a boundary point of the positive component containing `p` from inside it. -/
private theorem exists_spiral_side {D : ℝ → ℝ} (hD : Continuous D)
    {p q : ℝ} (hp : 0 < D p) (hq : D q < 0) :
    ∃ (a : ℝ) (θ : ℝ → ℝ), D a = 0 ∧ Continuous θ ∧
      Tendsto θ (𝓝[>] 0) (𝓝 a) ∧ ∀ᶠ x in 𝓝[>] 0, 0 < D (θ x) := by
  have hc : IsClosed {t | D t ≤ 0} := isClosed_le hD continuous_const
  obtain ⟨a, ha, heq⟩ := hc.exists_infDist_eq_dist ⟨q, hq.le⟩ p
  change D a ≤ 0 at ha
  have hpa : p ≠ a := fun e ↦ hp.not_ge (e.symm ▸ ha)
  have hside : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = a ∧
      ∀ᶠ x in 𝓝[>] 0, dist p (θ x) < dist p a := by
    rcases lt_or_gt_of_ne hpa with hlt | hlt
    · refine ⟨fun x ↦ a - x, by fun_prop, sub_zero a, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with x hx
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hx.2]),
        abs_of_neg (sub_neg.mpr hlt)]
      linarith [hx.1]
    · refine ⟨fun x ↦ a + x, by fun_prop, add_zero a, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with x hx
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hx.2]),
        abs_of_pos (sub_pos.mpr hlt)]
      linarith [hx.1]
  obtain ⟨θ, hθ, hθ0, hdist⟩ := hside
  have ht : Tendsto θ (𝓝[>] 0) (𝓝 a) := by
    rw [← hθ0]
    exact hθ.continuousWithinAt
  have hpos : ∀ᶠ x in 𝓝[>] 0, 0 < D (θ x) := by
    filter_upwards [hdist] with x hx
    by_contra! hn
    rw [← heq] at hx
    exact hx.not_ge (Metric.infDist_le_dist_of_mem hn)
  exact ⟨a, θ, le_antisymm ha (ge_of_tendsto (hD.continuousAt.tendsto.comp ht)
    (hpos.mono fun _ h ↦ h.le)), hθ, ht, hpos⟩

/-- The order of a nontrivial analytic zero is the limit of the scaled logarithmic
derivative, even when the zero is multiple. -/
private theorem exists_spiral_order {D : ℝ → ℝ} {a : ℝ} (hD : AnalyticAt ℝ D a)
    (ha : D a = 0) (hne : ¬∀ᶠ t in 𝓝 a, D t = 0) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun t ↦ (t - a) * logDeriv D t) (𝓝[≠] a) (𝓝 (k : ℝ)) := by
  obtain ⟨k, u, hu, hu0, hfac⟩ := hD.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have heq : D =ᶠ[𝓝 a] fun t ↦ (t - a) ^ k * u t := hfac
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro e
    exact hu0 (by simpa [e, ha] using heq.eq_of_nhds.symm)
  refine ⟨k, hk, ?_⟩
  have hlog : ContinuousAt (logDeriv u) a :=
    hu.deriv.continuousAt.div hu.continuousAt hu0
  have hcont : ContinuousAt (fun t ↦ (k : ℝ) + (t - a) * logDeriv u t) a :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
  have hlim : Tendsto (fun t ↦ (k : ℝ) + (t - a) * logDeriv u t) (𝓝 a) (𝓝 (k : ℝ)) := by
    simpa using hcont.tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [logDeriv_congr_nhds heq, hu.eventually_analyticAt,
    hu.continuousAt.eventually_ne hu0] with t ht hut hne' hta
  have hsub : t - a ≠ 0 := sub_ne_zero.mpr hta
  have hdiff : DifferentiableAt ℝ (fun z ↦ z - a) t := by fun_prop
  have hs : logDeriv (fun z ↦ z - a) t = 1 / (t - a) := by simp [logDeriv_apply]
  rw [ht, logDeriv_fun_mul (f := fun z ↦ (z - a) ^ k) (g := u) t (pow_ne_zero k hsub)
    hne' (hdiff.pow k) hut.differentiableAt, logDeriv_fun_pow hdiff, hs]
  field_simp

/-- Group the singular terms into the logarithmic derivative of `D`.
The factor multiplying it extends continuously to a zero of `D`. -/
private theorem spiralPhase_deriv {A D g h : ℝ → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hD : DifferentiableAt ℝ D t)
    (hg : DifferentiableAt ℝ g (D t)) (hh : DifferentiableAt ℝ h (D t)) (hn : D t ≠ 0) :
    deriv (spiralPhase A D g h) t = 2 * deriv A t + logDeriv D t *
      (deriv g (D t) * D t - deriv h (D t) * (D t * Real.log (D t)) - h (D t)) := by
  have hd := hD.hasDerivAt
  have hlinear := hA.hasDerivAt.const_mul (2 : ℝ)
  have hsum := hlinear.add (hg.hasDerivAt.comp t hd)
  have hprod := (hh.hasDerivAt.comp t hd).mul (hd.log hn)
  calc
    deriv (spiralPhase A D g h) t = _ := (hsum.sub hprod).deriv
    _ = _ := by
      simp only [Function.comp_apply, logDeriv_apply]
      field_simp
      ring

/-- Multiplying the angle derivative by the signed displacement gives limit
`-k * h 0`. Thus both derivatives are nonzero throughout a punctured neighborhood. -/
private theorem spiral_regular_near {A D g h : ℝ → ℝ} {a : ℝ}
    (hA : AnalyticAt ℝ A a) (hD : AnalyticAt ℝ D a)
    (ha : D a = 0) (hne : ¬∀ᶠ t in 𝓝 a, D t = 0)
    (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) (hpos : 0 < h 0) :
    ∀ᶠ t in 𝓝[≠] a, deriv (spiralPhase A D g h) t ≠ 0 ∧ deriv D t ≠ 0 := by
  obtain ⟨k, hk, hL⟩ := exists_spiral_order hD ha hne
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hLn := hL.eventually_ne hk'
  have hD0 : Tendsto D (𝓝[≠] a) (𝓝 0) := by
    rw [← ha]
    exact hD.continuousAt.continuousWithinAt
  let C : ℝ → ℝ := fun y ↦ deriv g y * y - deriv h y * (y * Real.log y) - h y
  have hC : ContinuousAt C 0 :=
    ((hg.deriv.continuousAt.mul continuousAt_id).sub
      (hh.deriv.continuousAt.mul Real.continuous_mul_log.continuousAt)).sub hh.continuousAt
  have hCl : Tendsto (fun t ↦ C (D t)) (𝓝[≠] a) (𝓝 (-h 0)) := by
    simpa [C, Function.comp_def] using hC.tendsto.comp hD0
  have hlin : Tendsto (fun t ↦ (t - a) * (2 * deriv A t)) (𝓝[≠] a) (𝓝 0) := by
    have hc : ContinuousAt (fun t ↦ (t - a) * (2 * deriv A t)) a :=
      (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul hA.deriv.continuousAt)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hF : Tendsto (fun t ↦ (t - a) * deriv (spiralPhase A D g h) t)
      (𝓝[≠] a) (𝓝 ((k : ℝ) * -h 0)) := by
    have hlim := hlin.add (hL.mul hCl)
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hLn, hD.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hD0.eventually hg.eventually_analyticAt, hD0.eventually hh.eventually_analyticAt,
      hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with t hn ht hgt hht hat
    have hnt : D t ≠ 0 := fun e ↦ hn (by simp [logDeriv_apply, e])
    rw [spiralPhase_deriv hat.differentiableAt ht.differentiableAt hgt.differentiableAt hht.differentiableAt hnt,
      mul_add, mul_assoc (t - a) (logDeriv D t)]
  filter_upwards [hF.eventually_ne (mul_ne_zero hk' (neg_ne_zero.mpr hpos.ne')), hLn]
    with t ht hn
  exact ⟨fun e ↦ ht (by rw [e, mul_zero]), fun e ↦ hn (by simp [logDeriv_apply, e])⟩

/-- Near a zero approached through positive values of `D`, the phase tends to infinity. -/
private theorem tendsto_spiralPhase {A D g h θ : ℝ → ℝ} {a : ℝ}
    (hA : ContinuousAt A a)
    (ht : Tendsto θ (𝓝[>] 0) (𝓝 a)) (hd : Tendsto (D ∘ θ) (𝓝[>] 0) (𝓝[>] 0))
    (hg : ContinuousAt g 0) (hh : ContinuousAt h 0) (hh0 : 0 < h 0) :
    Tendsto (spiralPhase A D g h ∘ θ) (𝓝[>] 0) atTop := by
  have hd0 := hd.mono_right nhdsWithin_le_nhds
  have hfinite := ((hA.tendsto.comp ht).const_mul 2).add (hg.tendsto.comp hd0)
  have hsing := (hh.tendsto.comp hd0).pos_mul_atBot hh0 (Real.tendsto_log_nhdsGT_zero.comp hd)
  simpa only [Function.comp_def, spiralPhase, sub_eq_add_neg] using
    hfinite.add_atTop (tendsto_neg_atBot_atTop.comp hsing)

/-- For arbitrarily small positive values of `D`, the logarithmic phase crosses
an integral multiple of `2π` with both angle derivatives nonzero. -/
theorem exists_spiral_crossing {A D g h : ℝ → ℝ}
    (hA : AnalyticOnNhd ℝ A univ)
    (hD : AnalyticOnNhd ℝ D univ) (hpos : ∃ t, 0 < D t) (hneg : ∃ t, D t < 0)
    (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) (hh0 : 0 < h 0) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < D t ∧ D t < ε ∧
      (∃ n : ℤ, spiralPhase A D g h t = 2 * Real.pi * n) ∧
      deriv (spiralPhase A D g h) t ≠ 0 ∧ deriv D t ≠ 0 := by
  obtain ⟨p, hp⟩ := hpos
  obtain ⟨q, hq⟩ := hneg
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t ↦
    (hD t (mem_univ t)).continuousAt
  obtain ⟨a, θ, ha, hc, ht, hside⟩ := exists_spiral_side hDc hp hq
  have hne : ¬∀ᶠ t in 𝓝 a, D t = 0 := by
    intro he
    obtain ⟨x, hx, heq⟩ := (hside.and (ht.eventually he)).exists
    exact hx.ne' heq
  have ht' : Tendsto θ (𝓝[>] 0) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [hside] with x hx
    exact fun e : θ x = a ↦ hx.ne' (by rw [e, ha])
  have hd0 : Tendsto (D ∘ θ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ha] using hDc.continuousAt.tendsto.comp ht
  have hd : Tendsto (D ∘ θ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd0, hside⟩
  let F := spiralPhase A D g h
  have htop := tendsto_spiralPhase (hA a (mem_univ _)).continuousAt ht hd hg.continuousAt hh.continuousAt hh0
  have hreg := spiral_regular_near (hA a (mem_univ _)) (hD a (mem_univ a)) ha hne hg hh hh0
  intro ε hε
  have hsmall : ∀ᶠ x in 𝓝[>] 0, 0 < D (θ x) ∧ D (θ x) < ε ∧
      deriv F (θ x) ≠ 0 ∧ deriv D (θ x) ≠ 0 :=
    hside.and ((hd0.eventually (gt_mem_nhds hε)).and (ht'.eventually hreg))
  obtain ⟨b, hb, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  have hcont : ContinuousOn (F ∘ θ) (Ioc 0 b) := by
    intro x hx
    have hdF := differentiableAt_of_deriv_ne_zero (hgood hx).2.2.1
    exact (hdF.continuousAt.comp hc.continuousAt).continuousWithinAt
  have hrange : Ici (F (θ b)) ⊆ (F ∘ θ) '' Ioc 0 b :=
    isPreconnected_Ioc.intermediate_value_Ici (right_mem_Ioc.mpr hb)
      (le_principal_iff.mpr (Ioc_mem_nhdsGT hb)) hcont htop
  obtain ⟨n, hn⟩ := exists_int_gt (F (θ b) / (2 * Real.pi))
  have hn' : F (θ b) ≤ 2 * Real.pi * n := ((div_lt_iff₀' (by positivity)).mp hn).le
  obtain ⟨x, hx, hFx⟩ := hrange hn'
  exact ⟨θ x, (hgood hx).1, (hgood hx).2.1, ⟨n, hFx⟩, (hgood hx).2.2⟩

end Neck
