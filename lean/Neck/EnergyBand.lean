-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Levels

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Neck

/-- Pull the one-sided energy neighborhood at each critical point back to
a half-rectangle in mass and energy excess. -/
theorem energy_near {P : Problem} {G : Set Param}
    (hl : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m))
    (h : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ᶠ p : Param in 𝓝 (m, P.lower m),
      p.1 ∈ Ioo (0 : ℝ) 1 → P.lower p.1 < p.2 → p ∈ G) :
    ∀ m ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ m' r : ℝ,
      |m' - m| < δ → 0 < r → r < δ → (m', P.lower m' + r) ∈ G := by
  intro m hm
  have hc : ContinuousAt (fun p : Param => (p.1, P.lower p.1 + p.2)) (m, 0) :=
    continuousAt_fst.prodMk
      ((((lower_analytic hl) m hm).continuousAt.comp continuousAt_fst).add continuousAt_snd)
  have ht : Tendsto (fun p : Param => (p.1, P.lower p.1 + p.2)) (𝓝 (m, 0))
      (𝓝 (m, P.lower m)) := by simpa only [add_zero] using hc.tendsto
  have he : ∀ᶠ p : Param in 𝓝 (m, 0), 0 < p.2 → (p.1, P.lower p.1 + p.2) ∈ G := by
    filter_upwards [ht.eventually (h m hm),
      continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hm)] with p hp hpm hr
    exact hp hpm (lt_add_of_pos_right _ hr)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun m' r hm' hr hr' => hd (y := (m', r)) ?_ hr⟩
  simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr, max_lt_iff] using
    And.intro hm' hr'

/-- At positive mass tending to zero, the Jacobi deficit scale is
of smaller order than the linear term of the critical gap. -/
theorem mass_rpow_four_thirds_isLittleO :
    (fun μ : ℝ => μ ^ (4 / 3 : ℝ)) =o[𝓝[>] 0] fun μ => μ := by
  refine (isLittleO_iff_tendsto (by rintro _ rfl; exact Real.zero_rpow (by norm_num))).mpr ?_
  have ht : Tendsto (fun μ : ℝ => μ ^ ((4 / 3 : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (q := 4 / 3 - 1) (by norm_num)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact Real.rpow_sub_one (ne_of_gt hμ) _

/-- The stated expansion gives any linear lower bound of slope below 2/3. -/
theorem gap_lower_of_asymptotic {gap : ℝ → ℝ} {c : ℝ} (hc : c < 2 / 3)
    (hg : (fun μ => gap μ - 2 / 3 * μ) =O[𝓝[>] 0] fun μ => μ ^ (4 / 3 : ℝ)) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), c * μ ≤ gap μ := by
  have he := hg.trans_isLittleO mass_rpow_four_thirds_isLittleO
  filter_upwards [self_mem_nhdsWithin, he.def (sub_pos.mpr hc)] with μ hμ h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < μ from hμ)] at h
  linarith only [(abs_le.mp h).1]

/-- Every fixed positive scaled deficit eventually gives an excess in
the full small-mass gap. This requires no estimate on the local band. -/
theorem scaled_energy_overlap {gap : ℝ → ℝ} {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hg : ∀ᶠ μ in 𝓝[>] (0 : ℝ), c * μ ≤ gap μ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), β / 2 * μ ^ (4 / 3 : ℝ) ∈ Ioo 0 (gap μ) := by
  have he := mass_rpow_four_thirds_isLittleO.const_mul_left (β / 2)
  filter_upwards [self_mem_nhdsWithin, hg, he.def (half_pos hc)] with μ hμ hgap h
  have hm : 0 < μ := hμ
  have hs : 0 < β / 2 * μ ^ (4 / 3 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hs, Real.norm_eq_abs, abs_of_pos hm] at h
  exact ⟨hs, h.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self hc) hm).trans_le hgap)⟩

theorem scaled_energy_overlap_of_asymptotic {gap : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg : (fun μ => gap μ - 2 / 3 * μ) =O[𝓝[>] 0] fun μ => μ ^ (4 / 3 : ℝ)) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), β / 2 * μ ^ (4 / 3 : ℝ) ∈ Ioo 0 (gap μ) :=
  scaled_energy_overlap hβ (by norm_num : (0 : ℝ) < 1 / 3)
    (gap_lower_of_asymptotic (by norm_num) hg)

namespace Collinear

/-- The inner force equation bounds the mass by a multiple of the
cube of the distance from the right primary. -/
theorem mass_le_eight_mul_inner_cube {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    m ≤ 8 * distance (-1) m ^ 3 := by
  obtain ⟨hr, hf⟩ := distance_spec (Or.inl rfl) hm
  set r := distance (-1) m
  rcases le_total (1 / 2) r with hr' | hr'
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr' 3
    linarith only [hm.2, h]
  have ha := sub_pos.mpr hr.2
  have he : m = r^3 * (1 + (1 - m) / (1 - r) + (1 - m) / (1 - r)^2) := by
    simp only [force, neg_one_mul, ← sub_eq_add_neg, neg_div, sub_neg_eq_add] at hf
    refine ((div_eq_iff (pow_ne_zero 2 hr.1.ne')).mp (sub_eq_zero.mp hf).symm).trans ?_
    field_simp
    ring
  have h₁ : (1 - m) / (1 - r) ≤ 2 :=
    (div_le_iff₀ ha).mpr (by linarith only [hm.1, hr'])
  have h₂ : (1 - m) / (1 - r)^2 ≤ 4 := by
    rw [pow_two, ← div_div]
    exact (div_le_iff₀ ha).mpr (by linarith only [h₁, hr'])
  rw [mul_comm]
  exact he.trans_le (mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂])
    (pow_nonneg hr.1.le 3))

/-- Compare the two rays at the inner equilibrium distance, then take
the maximum on the exterior ray. -/
theorem right_gap_lower {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    m * (1 - m) / 4 ≤ level 1 m - level (-1) m := by
  let r := distance (-1) m
  have hr : r ∈ Ioo (0 : ℝ) 1 := (distance_spec (Or.inl rfl) hm).1
  have ha := sub_pos.mpr hm.2
  have hb := sub_pos.mpr hr.2
  have hc := hr.1
  have hd : m ≤ 8 * r^3 := mass_le_eight_mul_inner_cube hm
  calc
    m * (1 - m) / 4 ≤ 2 * (1 - m) * r^3 := by
      linarith only [mul_le_mul_of_nonneg_right hd ha.le]
    _ ≤ 2 * (1 - m) * r^3 / ((1 - r) * (1 + r)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact mul_le_of_le_one_right (by positivity) (by linarith only [sq_nonneg r])
    _ = potential 1 m r - potential (-1) m r := by
      simp only [potential, one_mul, neg_one_mul, ← sub_eq_add_neg]
      field_simp
      ring
    _ ≤ level 1 m - level (-1) m := sub_le_sub (right_max hm hr.1) le_rfl

end Collinear

/-- An explicit symmetric estimate for the actual Hamiltonian gap,
valid also when the two exterior critical values coincide. -/
theorem NeckLevels.gap_lower {m a b : ℝ} (h : NeckLevels m a b) (hm : m ∈ Ioo (0 : ℝ) 1) :
    m * (1 - m) / 4 ≤ b - a := by
  obtain ⟨rfl, rfl⟩ := (neckLevels_iff hm).mp h
  rw [lowerLevel, upperLevel, le_sub_iff_add_le]
  refine le_min (le_sub_iff_add_le.mp (Collinear.right_gap_lower hm)) ?_
  have he := Collinear.right_gap_lower (Ioo.one_sub_mem hm)
  rw [sub_sub_cancel, Collinear.inner_reflect hm, mul_comm (1 - m) m] at he
  exact le_sub_iff_add_le.mp he

theorem gap_eventually_linear_of_levels {P : Problem}
    (hl : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    ∀ᶠ m in 𝓝[>] (0 : ℝ), 1 / 8 * m ≤ P.gap m := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with m h₀ h₁
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨h₀, lt_trans h₁ (by norm_num)⟩
  apply le_trans _ ((hl m hm).gap_lower hm)
  linarith only [mul_le_mul_of_nonneg_left (le_of_lt h₁) hm.1.le]

theorem scaled_energy_overlap_of_levels {P : Problem} {β : ℝ} (hβ : 0 < β)
    (hl : ∀ m ∈ Ioo (0 : ℝ) 1, NeckLevels m (P.lower m) (P.upper m)) :
    ∀ᶠ m in 𝓝[>] (0 : ℝ), β / 2 * m ^ (4 / 3 : ℝ) ∈ Ioo 0 (P.gap m) :=
  scaled_energy_overlap hβ (by norm_num) (gap_eventually_linear_of_levels hl)

/-- Along a positive null sequence, the scaled points eventually lie
in every enlargement containing the small-mass gap. -/
theorem scaled_energy_overlap_sequence {gap : ℝ → ℝ} {β c star : ℝ}
    {μ : ℕ → ℝ} {V : Set Param} (hβ : 0 < β) (hc : 0 < c)
    (hg : ∀ᶠ m in 𝓝[>] (0 : ℝ), c * m ≤ gap m)
    (hμ : Tendsto μ atTop (𝓝 0)) (hpos : ∀ᶠ k in atTop, 0 < μ k) (hstar : 0 < star)
    (hfill : ∀ m ∈ Ioo (0 : ℝ) 1, m < star → ∀ s ∈ Ioo 0 (gap m), (m, s) ∈ V) :
    ∀ᶠ k in atTop, μ k ∈ Ioo (0 : ℝ) 1 ∧ μ k < star ∧
      β / 2 * μ k ^ (4 / 3 : ℝ) ∈ Ioo 0 (gap (μ k)) ∧
      (μ k, β / 2 * μ k ^ (4 / 3 : ℝ)) ∈ V := by
  have ht : Tendsto μ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hμ, hpos⟩
  filter_upwards [hpos, hμ.eventually (gt_mem_nhds zero_lt_one), hμ.eventually (gt_mem_nhds hstar),
    ht.eventually (scaled_energy_overlap hβ hc hg)] with k hk hk' hs hr
  exact ⟨⟨hk, hk'⟩, hs, hr, hfill _ ⟨hk, hk'⟩ hs _ hr⟩

/-- A scaled transverse witness gives the Sun-side seed in the enlarged band. -/
theorem find_scaled_seed {P : Problem} {β c star : ℝ} {μ : ℕ → ℝ} {V : Set Param}
    {X : Type*} [MetricSpace X] {S : Side → Param → Sections X}
    (hβ : 0 < β) (hc : 0 < c) (hg : ∀ᶠ m in 𝓝[>] (0 : ℝ), c * m ≤ P.gap m)
    (hμ : Tendsto μ atTop (𝓝 0))
    (hs : ∀ᶠ k in atTop, 0 < μ k ∧ (S .a (μ k, β / 2 * μ k ^ (4 / 3 : ℝ))).Crossing)
    (hstar : 0 < star)
    (hfill : ∀ m ∈ Ioo (0 : ℝ) 1, m < star → ∀ s ∈ Ioo 0 (P.gap m), (m, s) ∈ V) :
    ∃ p ∈ V, (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (P.gap p.1)) ∧
      p.1 < star ∧ (S .a p).Crossing := by
  have he := scaled_energy_overlap_sequence hβ hc hg hμ (hs.mono fun _ h => h.1) hstar hfill
  obtain ⟨k, ⟨hm, hk, hr, hv⟩, _, hx⟩ := (he.and hs).exists
  exact ⟨_, hv, ⟨hm, hr⟩, hk, hx⟩

/-- A change in the additive normalization of the Jacobi integral cancels. -/
theorem jacobi_deficit (offset E₁ s : ℝ) :
    (offset - 2 * E₁) - (offset - 2 * (E₁ + s)) = 2 * s := by
  ring

theorem scaled_jacobi_deficit_iff (offset E₁ E β μ : ℝ) :
    (offset - 2 * E₁) - (offset - 2 * E) = β * μ ^ (4 / 3 : ℝ) ↔
      E - E₁ = β / 2 * μ ^ (4 / 3 : ℝ) := by
  constructor <;> intro h <;> linarith only [h]

/-- The Jacobi integral in rotating position and velocity coordinates. -/
def jacobiIntegral (offset m : ℝ) (x : Phase) : ℝ :=
  offset + x.1.1^2 + x.1.2^2 + 2 * ((1 - m) / radius (-m) x.1 + m / radius (1 - m) x.1) -
    ((field m x).1.1^2 + (field m x).1.2^2)

theorem jacobiIntegral_eq (offset m : ℝ) (x : Phase) :
    jacobiIntegral offset m x = offset - 2 * H m x := by
  simp only [jacobiIntegral, field, H]
  ring

theorem jacobi_deficit_on_level {P : Problem} {p : Param} {x y : Phase}
    (offset : ℝ) (hx : H p.1 x = P.lower p.1) (hy : H p.1 y = P.energy p) :
    jacobiIntegral offset p.1 x - jacobiIntegral offset p.1 y = 2 * p.2 := by
  rw [jacobiIntegral_eq, jacobiIntegral_eq, hx, hy]
  exact jacobi_deficit _ _ _

/-- Hamiltonian with Coriolis term `q₁ p₂ - q₂ p₁`. -/
def oppositeH (m : ℝ) (x : Phase) : ℝ :=
  (x.2.1^2 + x.2.2^2) / 2 + x.1.1 * x.2.2 - x.1.2 * x.2.1 -
    (1 - m) / radius (-m) x.1 - m / radius (1 - m) x.1

/-- Hamilton's equations for the opposite Coriolis convention. -/
def oppositeField (m : ℝ) (x : Phase) : Phase :=
  let a := (1 - m) / (radius (-m) x.1)^3
  let b := m / (radius (1 - m) x.1)^3
  ((x.2.1 - x.1.2, x.2.2 + x.1.1),
   (-x.2.2 - a * (x.1.1 + m) - b * (x.1.1 - (1 - m)), x.2.1 - (a + b) * x.1.2))

/-- The canonical symplectic form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂` on tangent vectors. -/
def phaseSymplectic (u v : Phase) : ℝ :=
  u.1.1 * v.2.1 - u.2.1 * v.1.1 + (u.1.2 * v.2.2 - u.2.2 * v.1.2)

/-- Reflect both position and momentum across the line of the primaries. -/
def coriolisReflection : Phase →L[ℝ] Phase where
  toFun x := ((x.1.1, -x.1.2), (x.2.1, -x.2.2))
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp
  cont := by fun_prop

theorem coriolisReflection_apply (x : Phase) :
    coriolisReflection x = ((x.1.1, -x.1.2), (x.2.1, -x.2.2)) := rfl

theorem coriolisReflection_involutive : Function.Involutive coriolisReflection := by
  intro x
  simp [coriolisReflection_apply]

theorem coriolisReflection_symplectic (u v : Phase) :
    phaseSymplectic (coriolisReflection u) (coriolisReflection v) = phaseSymplectic u v := by
  simp [phaseSymplectic, coriolisReflection_apply]

theorem radius_coriolisReflection (a : ℝ) (x : Phase) :
    radius a (coriolisReflection x).1 = radius a x.1 := by
  simp [radius, coriolisReflection_apply]

theorem Regular_coriolisReflection (m : ℝ) (x : Phase) :
    Regular m (coriolisReflection x) ↔ Regular m x := by
  simp only [Regular, radius_coriolisReflection]

theorem oppositeH_coriolisReflection (m : ℝ) (x : Phase) :
    oppositeH m (coriolisReflection x) = H m x := by
  rw [oppositeH, H, radius_coriolisReflection, radius_coriolisReflection, coriolisReflection_apply]
  ring

theorem oppositeField_coriolisReflection (m : ℝ) (x : Phase) :
    oppositeField m (coriolisReflection x) = coriolisReflection (field m x) := by
  ext <;> simp only [oppositeField, field, coriolisReflection_apply, radius, neg_sq] <;> ring

/-- The change of Coriolis convention preserves the direction of physical time. -/
theorem SolvesAt.coriolis {m E t : ℝ} {γ : ℝ → Phase} (h : SolvesAt m E γ t) :
    Regular m (coriolisReflection (γ t)) ∧ oppositeH m (coriolisReflection (γ t)) = E ∧
      HasDerivAt (coriolisReflection ∘ γ) (oppositeField m (coriolisReflection (γ t))) t := by
  rw [Regular_coriolisReflection, oppositeH_coriolisReflection, oppositeField_coriolisReflection]
  exact ⟨h.1, h.2.1, coriolisReflection.hasFDerivAt.comp_hasDerivAt t h.2.2⟩

theorem timeReversal_apply (x : Phase) :
    timeReversal x = ((x.1.1, -x.1.2), (-x.2.1, x.2.2)) := rfl

theorem timeReversal_involutive : Function.Involutive timeReversal := by
  intro x
  simp [timeReversal_apply]

theorem timeReversal_antisymplectic (u v : Phase) :
    phaseSymplectic (timeReversal u) (timeReversal v) = -phaseSymplectic u v := by
  simp only [phaseSymplectic, timeReversal_apply]
  ring

theorem Regular_timeReversal (m : ℝ) (x : Phase) :
    Regular m (timeReversal x) ↔ Regular m x :=
  Regular_coriolisReflection m x

theorem H_timeReversal (m : ℝ) (x : Phase) : H m (timeReversal x) = H m x := by
  simp [H, timeReversal_apply, radius]

theorem field_timeReversal (m : ℝ) (x : Phase) :
    field m (timeReversal x) = -timeReversal (field m x) := by
  ext <;> simp only [field, timeReversal_apply, Prod.fst_neg, Prod.snd_neg, radius, neg_sq] <;> ring

theorem SolvesAt.timeReverse {m E t : ℝ} {γ : ℝ → Phase} (h : SolvesAt m E γ (-t)) :
    SolvesAt m E (fun u => timeReversal (γ (-u))) t := by
  have hd := h.2.2.scomp t (hasDerivAt_id' t).neg
  have hr := timeReversal.hasFDerivAt.comp_hasDerivAt t hd
  refine ⟨(Regular_timeReversal _ _).mpr h.1, (H_timeReversal _ _).trans h.2.1, ?_⟩
  rw [field_timeReversal]
  rw [neg_one_smul, map_neg] at hr
  exact hr

theorem Solution.timeReverse {m E : ℝ} {γ : ℝ → Phase} (h : Solution m E γ) :
    Solution m E (fun t => timeReversal (γ (-t))) :=
  fun t => (h (-t)).timeReverse

end Neck
