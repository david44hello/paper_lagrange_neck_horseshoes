-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Implicit

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck

/-! # Analytic stable graphs

We impose the stable recurrence forwards and the unstable recurrence backwards
on the Banach space of bounded sequences. At the base point the linear part of
this fixed point problem has norm strictly less than one. The analytic implicit
function theorem therefore solves for the entire orbit in the supremum norm.
-/

section Sequences

open BoundedContinuousFunction

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def atIndex (n : ℕ) : P × (ℕ →ᵇ E) →L[ℝ] P × E :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((evalCLM ℝ n) ∘L (ContinuousLinearMap.snd ℝ _ _))

private theorem norm_atIndex_le (n : ℕ) (z : P × (ℕ →ᵇ E)) :
    ‖atIndex n z‖ ≤ ‖z‖ :=
  max_le (norm_fst_le z) ((z.2.norm_coe_le_norm n).trans (norm_snd_le z))

private theorem atIndex_bound {k : ℕ} (A : (P × E) [×k]→L[ℝ] F)
    (v : Fin k → P × (ℕ →ᵇ E)) (n : ℕ) :
    ‖A (fun i => atIndex n (v i))‖ ≤ ‖A‖ * ∏ i, ‖v i‖ := by
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_atIndex_le n (v i))

private def sequenceCoeff {k : ℕ} (A : (P × E) [×k]→L[ℝ] F) :
    (P × (ℕ →ᵇ E)) [×k]→L[ℝ] (ℕ →ᵇ F) :=
  let B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => P × (ℕ →ᵇ E)) (ℕ →ᵇ F) :=
    { toFun := fun v => ofNormedAddCommGroupDiscrete (fun n => A (fun i => atIndex n (v i)))
        _ (atIndex_bound A v)
      map_update_add' := by
        intro _ v i x y
        exact BoundedContinuousFunction.ext fun n =>
          (A.compContinuousLinearMap (fun _ => atIndex n)).map_update_add v i x y
      map_update_smul' := by
        intro _ v i c x
        exact BoundedContinuousFunction.ext fun n =>
          (A.compContinuousLinearMap (fun _ => atIndex n)).map_update_smul v i c x }
  B.mkContinuous ‖A‖ fun v => norm_le_of_nonempty.mpr (atIndex_bound A v)

private theorem norm_sequenceCoeff_le {k : ℕ} (A : (P × E) [×k]→L[ℝ] F) :
    ‖sequenceCoeff A‖ ≤ ‖A‖ :=
  (sequenceCoeff A).opNorm_le_bound (norm_nonneg _) fun v =>
    norm_le_of_nonempty.mpr (atIndex_bound A v)

/-- An analytic germ in a parameter and a point lifts to an analytic germ in
the parameter and a bounded sequence of points. The same neighborhood works
at every index, even if the original function has no global bounds. -/
theorem exists_analyticAt_boundedSeq [CompleteSpace F] {f : P × E → F} {p : P}
    (hf : AnalyticAt ℝ f (p, 0)) :
    ∃ D : P × (ℕ →ᵇ E) → (ℕ →ᵇ F), AnalyticAt ℝ D (p, 0) ∧
      ∀ᶠ q in 𝓝 (p, (0 : ℕ →ᵇ E)), ∀ n, D q n = f (q.1, q.2 n) := by
  obtain ⟨s, r, hs⟩ := hf
  let t : FormalMultilinearSeries ℝ (P × (ℕ →ᵇ E)) (ℕ →ᵇ F) :=
    fun k => sequenceCoeff (s k)
  have hrad : r ≤ t.radius := hs.r_le.trans
    (FormalMultilinearSeries.radius_le_of_le fun k => norm_sequenceCoeff_le (s k))
  let c : P × (ℕ →ᵇ E) := (p, 0)
  have ht := (t.hasFPowerSeriesOnBall (hs.r_pos.trans_le hrad)).analyticAt
  have hu : AnalyticAt ℝ (fun q => q - c) c := analyticAt_id.sub analyticAt_const
  refine ⟨fun q => t.sum (q - c), ht.comp_of_eq hu (sub_self c), ?_⟩
  filter_upwards [Metric.eball_mem_nhds c hs.r_pos] with q hq n
  have h : q - c ∈ Metric.eball 0 r := by
    simpa only [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hq
  have h' : atIndex n (q - c) ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] at h ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖atIndex n (q - c)‖₊ ≤ ‖q - c‖₊
      from norm_atIndex_le n _)) h
  have e := ((evalCLM ℝ n).hasSum (t.hasSum (Metric.eball_subset_eball hrad h))).unique
    (hs.hasSum h')
  change t.sum (q - c) n = f ((p, 0) + atIndex n (q - c)) at e
  rw [map_sub, show atIndex n c = (p, (0 : E)) from rfl, add_sub_cancel] at e
  exact e

private theorem hasFDerivAt_boundedSeq_zero {f : P × E → F} {p : P}
    {D : P × (ℕ →ᵇ E) → (ℕ →ᵇ F)} (ha : AnalyticAt ℝ D (p, 0))
    (he : ∀ᶠ q in 𝓝 (p, (0 : ℕ →ᵇ E)), ∀ n, D q n = f (q.1, q.2 n))
    (hf : HasFDerivAt (fun y => f (p, y)) (0 : E →L[ℝ] F) 0) :
    HasFDerivAt (fun z => D (p, z)) (0 : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ F)) 0 := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) p (0 : ℕ →ᵇ E)
  have hd := ha.differentiableAt.hasFDerivAt.comp _ hi
  have hz : (fderiv ℝ D (p, 0) ∘L ContinuousLinearMap.inr ℝ P (ℕ →ᵇ E)) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply BoundedContinuousFunction.ext
    intro n
    let e : (ℕ →ᵇ E) →L[ℝ] E := evalCLM ℝ n
    let e' : (ℕ →ᵇ F) →L[ℝ] F := evalCLM ℝ n
    have h₁ := e'.hasFDerivAt.comp _ hd
    have h₂ : HasFDerivAt (fun z => e' (D (p, z))) ((0 : E →L[ℝ] F) ∘L e) 0 := by
      have hfe : HasFDerivAt (fun y => f (p, y)) (0 : E →L[ℝ] F) (e 0) := by
        rwa [map_zero]
      refine (hfe.comp _ e.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hi.continuousAt.tendsto.eventually he] with z h
      exact h n
    exact DFunLike.congr_fun (h₁.unique h₂) v
  rw [hz] at hd
  exact hd

end Sequences

section FixedPoint

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A fixed point with contractive partial derivative continues analytically.
Only the derivative at the base point needs a norm estimate. -/
theorem exists_analyticAt_fixedPoint {Φ : X × Y → Y} {x : X} {L : Y →L[ℝ] Y}
    (ha : AnalyticAt ℝ Φ (x, 0)) (h0 : Φ (x, 0) = 0)
    (hd : HasFDerivAt (fun y => Φ (x, y)) L 0) (hL : ‖L‖ < 1) :
    ∃ u : X → Y, AnalyticAt ℝ u x ∧ u x = 0 ∧
      ∀ᶠ q in 𝓝 (x, (0 : Y)), Φ q = q.2 ↔ u q.1 = q.2 := by
  let H (q : X × Y) := q.2 - Φ q
  have hH : AnalyticAt ℝ H (x, 0) := analyticAt_snd.sub ha
  have hdH := hH.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)
  have he : (fderiv ℝ H (x, 0) ∘L ContinuousLinearMap.inr ℝ X Y) = 1 - L :=
    hdH.unique ((hasFDerivAt_id _).sub hd)
  have hi : (fderiv ℝ H (x, 0) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible := by
    rw [he]
    obtain ⟨v, hv⟩ := IsUnit.one_sub_of_norm_lt_one hL
    exact ⟨ContinuousLinearEquiv.ofUnit v, hv⟩
  obtain ⟨u, hu, hu0, _, huq⟩ := exists_analyticAt_implicit hH hi
  refine ⟨u, hu, hu0, ?_⟩
  filter_upwards [huq] with q hq
  simpa only [H, h0, sub_zero, sub_eq_zero, eq_comm (a := q.2) (b := Φ q)] using hq

private theorem attracting_branch {Φ : X × Y → Y} {x : X} {L : Y →L[ℝ] Y}
    (ha : AnalyticAt ℝ Φ (x, 0)) (h0 : Φ (x, 0) = 0)
    (hd : HasFDerivAt (fun y => Φ (x, y)) L 0) (hL : ‖L‖ < 1) :
    ∃ v : X → Y, AnalyticAt ℝ v x ∧ v x = 0 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in 𝓝 x, Φ (t, v t) = v t ∧
        ∀ z : ℕ → Y, (∀ n, ‖z n‖ < δ) → (∀ n, z (n+1) = Φ (t, z n)) →
          Tendsto z atTop (𝓝 (v t)) := by
  obtain ⟨v, hv, hv0, he⟩ := exists_analyticAt_fixedPoint ha h0 hd hL
  have ht : Tendsto v (𝓝 x) (𝓝 0) := hv0 ▸ hv.continuousAt
  have hv' : Tendsto (fun t => (t, v t)) (𝓝 x) (𝓝 (x, 0)) :=
    tendsto_id.prodMk_nhds ht
  obtain ⟨c, hc, hc'⟩ := exists_between (sub_pos.mpr hL)
  let K := c + ‖L‖
  have hk : 0 ≤ K := add_nonneg hc.le (norm_nonneg _)
  have hk' : K < 1 := lt_sub_iff_add_lt.mp hc'
  have hpos : 0 < (⟨c, hc.le⟩ : NNReal) := hc
  obtain ⟨S, hS, hA⟩ := ha.hasStrictFDerivAt.approximates_deriv_on_nhds (.inr hpos)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hS
  rw [← ball_prod_same] at hs
  refine ⟨v, hv, hv0, δ, hδ, ?_⟩
  filter_upwards [hv'.eventually he, hv'.eventually hS, Metric.ball_mem_nhds x hδ]
    with t heq hvt htδ
  have hfix : Φ (t, v t) = v t := heq.mpr rfl
  refine ⟨hfix, fun z hz hstep => ?_⟩
  have hlin : fderiv ℝ Φ (x, 0) ∘L ContinuousLinearMap.inr ℝ X Y = L :=
    (ha.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x 0)).unique hd
  have hbound (n : ℕ) : ‖z (n+1) - v t‖ ≤ K * ‖z n - v t‖ := by
    have hzn : (t, z n) ∈ S := hs ⟨htδ, by simpa only [Metric.mem_ball, dist_zero_right] using hz n⟩
    have h := hA (t, z n) hzn (t, v t) hvt
    rw [hfix, ← hstep, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)] at h
    have hmap : fderiv ℝ Φ (x, 0) (0, z n - v t) = L (z n - v t) :=
      DFunLike.congr_fun hlin _
    rw [hmap] at h
    rw [show K = c + ‖L‖ from rfl, add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h (L.le_opNorm _))
  have hgeom (n : ℕ) : ‖z n - v t‖ ≤ K ^ n * ‖z 0 - v t‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hbound n).trans (mul_le_mul_of_nonneg_left ih hk)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk').mul_const ‖z 0 - v t‖
  rw [zero_mul] at hp
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => norm_nonneg _) hgeom)

end FixedPoint

section Recurrence

open BoundedContinuousFunction

private abbrev OrbitSpace := ℕ →ᵇ (ℝ × ℝ)

private def seqLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℕ → ℝ × ℝ) (C : ℝ) (h : ∀ z n, ‖f z n‖ ≤ C * ‖z‖)
    (ha : ∀ u v n, f (u + v) n = f u n + f v n)
    (hs : ∀ (c : ℝ) u n, f (c • u) n = c • f u n) : E →L[ℝ] OrbitSpace :=
  let L : E →ₗ[ℝ] OrbitSpace :=
    { toFun := fun z => ofNormedAddCommGroupDiscrete (f z) _ (h z)
      map_add' := fun u v => BoundedContinuousFunction.ext (ha u v)
      map_smul' := fun c u => BoundedContinuousFunction.ext (hs c u) }
  L.mkContinuous C fun z => norm_le_of_nonempty.mpr (h z)

private def transport (a b : ℝ) (z : OrbitSpace) (n : ℕ) : ℝ × ℝ :=
  (Nat.casesOn n 0 (fun k => a * (z k).1), b * (z (n+1)).2)

private theorem transport_bound (a b : ℝ) (z : OrbitSpace) (n : ℕ) :
    ‖transport a b z n‖ ≤ max |a| |b| * ‖z‖ := by
  have hp : 0 ≤ max |a| |b| := (abs_nonneg _).trans (le_max_left _ _)
  apply max_le
  · cases n with
    | zero =>
      change ‖(0 : ℝ)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hp (norm_nonneg _)
    | succ k =>
      change ‖a * (z k).1‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs a]
      exact mul_le_mul (le_max_left _ _) ((norm_fst_le _).trans (z.norm_coe_le_norm k))
        (norm_nonneg _) hp
  · change ‖b * (z (n+1)).2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs b]
    exact mul_le_mul (le_max_right _ _) ((norm_snd_le _).trans (z.norm_coe_le_norm _))
      (norm_nonneg _) hp

private def transportL (a b : ℝ) : OrbitSpace →L[ℝ] OrbitSpace :=
  seqLinear (transport a b) (max |a| |b|) (transport_bound a b)
    (by
      intro u v n
      cases n <;> ext <;> simp [transport, mul_add])
    (by
      intro c u n
      cases n <;> ext <;> simp [transport, mul_left_comm])

private theorem norm_transportL_lt_one {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    ‖transportL a b‖ < 1 := by
  refine lt_of_le_of_lt ?_ (max_lt ha hb)
  exact (transportL a b).opNorm_le_bound ((abs_nonneg _).trans (le_max_left _ _))
    fun z => norm_le_of_nonempty.mpr (transport_bound a b z)

private def forcing (b : ℝ) (w : ℝ × OrbitSpace) (n : ℕ) : ℝ × ℝ :=
  (Nat.casesOn n w.1 (fun k => (w.2 k).1), -(b * (w.2 n).2))

private theorem forcing_bound (b : ℝ) (w : ℝ × OrbitSpace) (n : ℕ) :
    ‖forcing b w n‖ ≤ max 1 |b| * ‖w‖ := by
  have hp : 1 ≤ max 1 |b| := le_max_left _ _
  apply max_le
  · refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg w) hp)
    cases n with
    | zero => exact norm_fst_le w
    | succ k =>
      exact (norm_fst_le (w.2 k)).trans ((w.2.norm_coe_le_norm k).trans (norm_snd_le w))
  · change ‖-(b * (w.2 n).2)‖ ≤ _
    rw [norm_neg, norm_mul, Real.norm_eq_abs b]
    exact mul_le_mul (le_max_right _ _)
      ((norm_snd_le _).trans ((w.2.norm_coe_le_norm n).trans (norm_snd_le w)))
      (norm_nonneg _) (zero_le_one.trans hp)

private def forcingL (b : ℝ) : ℝ × OrbitSpace →L[ℝ] OrbitSpace :=
  seqLinear (forcing b) (max 1 |b|) (forcing_bound b)
    (by
      intro u v n
      cases n <;> ext <;> simp [forcing, mul_add, add_comm])
    (by
      intro c u n
      cases n <;> ext <;> simp [forcing, mul_left_comm])

private theorem fixed_iff {a ν : ℝ} (hν : ν ≠ 0) (x : ℝ) (z w : OrbitSpace) :
    transportL a ν⁻¹ z + forcingL ν⁻¹ (x, w) = z ↔
      (z 0).1 = x ∧ ∀ n, z (n+1) = (a * (z n).1 + (w n).1, ν * (z n).2 + (w n).2) := by
  let u := transportL a ν⁻¹ z + forcingL ν⁻¹ (x, w)
  have hx : (u 0).1 = x := zero_add _
  have hs (n : ℕ) : (u (n+1)).1 = a * (z n).1 + (w n).1 := rfl
  have ht (n : ℕ) : (u n).2 = (z n).2 ↔ (z (n+1)).2 = ν * (z n).2 + (w n).2 := by
    change ν⁻¹ * (z (n+1)).2 + -(ν⁻¹ * (w n).2) = (z n).2 ↔ _
    rw [← sub_eq_add_neg, ← mul_sub, ← div_eq_inv_mul, div_eq_iff hν, mul_comm _ ν,
      sub_eq_iff_eq_add]
  change u = z ↔ _
  constructor
  · intro h
    refine ⟨h ▸ hx, fun n => Prod.ext ?_ ((ht n).mp (by rw [h]))⟩
    exact (congrArg (fun v : OrbitSpace => (v (n+1)).1) h).symm.trans (hs n)
  · rintro ⟨h, he⟩
    apply BoundedContinuousFunction.ext
    intro n
    refine Prod.ext ?_ ((ht n).mpr (congrArg Prod.snd (he n)))
    cases n with
    | zero => exact hx.trans h.symm
    | succ k => exact (hs k).trans (congrArg Prod.fst (he k)).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def orbitOp (a b : ℝ) (D : P × OrbitSpace → OrbitSpace)
    (q : (P × ℝ) × OrbitSpace) : OrbitSpace :=
  transportL a b q.2 + forcingL b (q.1.2, D (q.1.1, q.2))

private theorem analyticAt_orbitOp {D : P × OrbitSpace → OrbitSpace} {p : P}
    (ha : AnalyticAt ℝ D (p, 0)) (a b : ℝ) :
    AnalyticAt ℝ (orbitOp a b D) ((p, 0), 0) := by
  have hd : AnalyticAt ℝ (fun q : (P × ℝ) × OrbitSpace => D (q.1.1, q.2)) ((p, 0), 0) :=
    ha.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  exact ((transportL a b).analyticAt _ |>.comp analyticAt_snd).add
    ((forcingL b).analyticAt _ |>.comp ((analyticAt_snd.comp analyticAt_fst).prod hd))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem hasFDerivAt_orbitOp {D : P × OrbitSpace → OrbitSpace} {p : P}
    (hd : HasFDerivAt (fun z => D (p, z)) (0 : OrbitSpace →L[ℝ] OrbitSpace) 0) (a b : ℝ) :
    HasFDerivAt (fun z => orbitOp a b D ((p, 0), z)) (transportL a b) 0 := by
  have h := (transportL a b).hasFDerivAt.add ((forcingL b).hasFDerivAt.comp _
    ((hasFDerivAt_const (0 : ℝ) (0 : OrbitSpace)).prodMk hd))
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp
    exact (forcingL b).map_zero

/-- An analytic planar map in coordinates adapted to the stable and unstable axes.
The parameter may affect both multipliers through the remainder `N`. -/
def saddleMap (a ν : ℝ) (N : P × (ℝ × ℝ) → ℝ × ℝ) (p : P) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a * z.1 + (N (p, z)).1, ν * z.2 + (N (p, z)).2)

variable [CompleteSpace P] {p : P} {a ν : ℝ} {N : P × (ℝ × ℝ) → ℝ × ℝ}

/-- The whole orbit depends analytically on the parameter and the initial
stable coordinate, in the supremum norm. Near the zero sequence, the recurrence
and the prescribed first coordinate characterize it uniquely. -/
theorem exists_analyticAt_stableOrbit (ha : |a| < 1) (hν : 1 < |ν|)
    (hN : AnalyticAt ℝ N (p, 0)) (h0 : N (p, 0) = 0)
    (hd : HasFDerivAt (fun z => N (p, z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) 0) :
    ∃ u : P × ℝ → (ℕ →ᵇ (ℝ × ℝ)), AnalyticAt ℝ u (p, 0) ∧ u (p, 0) = 0 ∧
      ∀ᶠ q in 𝓝 ((p, (0 : ℝ)), (0 : ℕ →ᵇ (ℝ × ℝ))),
        ((q.2 0).1 = q.1.2 ∧ ∀ n, q.2 (n+1) = saddleMap a ν N q.1.1 (q.2 n)) ↔
          u q.1 = q.2 := by
  obtain ⟨D, hD, he⟩ := exists_analyticAt_boundedSeq hN
  have hdD := hasFDerivAt_boundedSeq_zero hD he hd
  have hD0 : D (p, 0) = 0 :=
    BoundedContinuousFunction.ext fun n => (he.self_of_nhds n).trans h0
  have hb : |ν⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hν
  have hν0 : ν ≠ 0 := abs_pos.mp (zero_lt_one.trans hν)
  have hz : orbitOp a ν⁻¹ D ((p, 0), 0) = 0 := by
    change transportL a ν⁻¹ 0 + forcingL ν⁻¹ (0, D (p, 0)) = 0
    rw [hD0, show ((0 : ℝ), (0 : OrbitSpace)) = 0 from rfl, map_zero, map_zero, add_zero]
  obtain ⟨u, hu, hu0, huq⟩ := exists_analyticAt_fixedPoint (analyticAt_orbitOp hD a ν⁻¹)
    hz (hasFDerivAt_orbitOp hdD a ν⁻¹) (norm_transportL_lt_one ha hb)
  have ht : Tendsto (fun q : (P × ℝ) × OrbitSpace => (q.1.1, q.2))
      (𝓝 ((p, 0), 0)) (𝓝 (p, 0)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine ⟨u, hu, hu0, ?_⟩
  filter_upwards [huq, ht.eventually he] with q hq hqD
  rw [← hq, orbitOp, fixed_iff hν0]
  exact and_congr_right fun _ => forall_congr' fun n => by
    dsimp only [saddleMap]
    rw [show D (q.1.1, q.2) n = N (q.1.1, q.2 n) from hqD n]

end Recurrence

section Graph

open Metric BoundedContinuousFunction

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {T : P → (ℝ × ℝ) → ℝ × ℝ} {ψ : P × ℝ → ℝ}

/-- The graph describes precisely the small forward orbits near `(p, 0)`.
The bound in `small` is uniform in time. In `unique`, one fixed closed ball
suffices to test membership in the graph. -/
structure IsAnalyticStableGraph (T : P → (ℝ × ℝ) → ℝ × ℝ) (p : P) (ψ : P × ℝ → ℝ) : Prop where
  analyticAt : AnalyticAt ℝ ψ (p, 0)
  zero : ψ (p, 0) = 0
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (p, (0 : ℝ)), ∀ n : ℕ,
    ‖(T q.1)^[n] (q.2, ψ q)‖ < ε
  unique : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 (p, (0 : ℝ)), ∀ y : ℝ,
    (∀ n : ℕ, ‖(T q.1)^[n] (q.2, y)‖ ≤ r) → y = ψ q

/-- Any sufficiently small orbit radius works, with one product neighborhood
for joint analyticity and the orbit test. The graph orbits stay strictly inside
the ball, and uniqueness holds even for the closed ball. -/
theorem IsAnalyticStableGraph.on_ball (h : IsAnalyticStableGraph T p ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ : ℝ, 0 < δ ∧
      AnalyticOnNhd ℝ ψ (ball p δ ×ˢ ball 0 δ) ∧
      ∀ t ∈ ball p δ, ∀ x ∈ ball (0 : ℝ) δ,
        (∀ n : ℕ, ‖(T t)^[n] (x, ψ (t, x))‖ < ε) ∧
        ∀ y : ℝ, (∀ n : ℕ, ‖(T t)^[n] (x, y)‖ ≤ ε) ↔ y = ψ (t, x) := by
  obtain ⟨r, hr, hu⟩ := h.unique
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (h.analyticAt.eventually_analyticAt.and ((h.small ε hε.1).and hu))
  rw [← ball_prod_same] at hd
  refine ⟨δ, hδ, fun _ hq => (hd hq).1, fun t ht x hx => ?_⟩
  obtain ⟨hs, hy⟩ := (hd (a := (t, x)) ⟨ht, hx⟩).2
  refine ⟨hs, fun y => ⟨fun h => hy y fun n => (h n).trans hε.2, ?_⟩⟩
  rintro rfl n
  exact (hs n).le

/-- The stable graph is unique as a germ. -/
theorem IsAnalyticStableGraph.eventuallyEq (h : IsAnalyticStableGraph T p ψ)
    {φ : P × ℝ → ℝ} (hφ : IsAnalyticStableGraph T p φ) :
    ψ =ᶠ[𝓝 (p, 0)] φ := by
  obtain ⟨r, hr, hu⟩ := hφ.unique
  filter_upwards [h.small r hr, hu] with q hs hq
  exact hq _ fun n => (hs n).le

/-- All iterates of nearby graph points lie on the same parameter slice of
the graph. The starting neighborhood is independent of the iterate. -/
theorem IsAnalyticStableGraph.iterate (h : IsAnalyticStableGraph T p ψ) :
    ∀ᶠ q in 𝓝 (p, (0 : ℝ)), ∀ n : ℕ,
      ((T q.1)^[n] (q.2, ψ q)).2 = ψ (q.1, ((T q.1)^[n] (q.2, ψ q)).1) := by
  obtain ⟨r, hr, hu⟩ := h.unique
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hu
  rw [← ball_prod_same] at hd
  filter_upwards [h.small r hr, h.small δ hδ, prod_mem_nhds (ball_mem_nhds p hδ)
    (ball_mem_nhds (0 : ℝ) hδ)] with q hs ht hq n
  let z := (T q.1)^[n] (q.2, ψ q)
  have hz : z.1 ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, dist_zero_right]
    exact (norm_fst_le z).trans_lt (ht n)
  apply hd (a := (q.1, z.1)) ⟨hq.1, hz⟩ z.2
  intro k
  simpa only [Function.iterate_add_apply] using (hs (k+n)).le

/-- At the base fixed point the graph is tangent to the stable axis. -/
theorem IsAnalyticStableGraph.tangent (h : IsAnalyticStableGraph T p ψ)
    {a ν : ℝ} (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : DifferentiableAt ℝ (T p) 0) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    HasDerivAt (fun x => ψ (p, x)) 0 0 := by
  let g (x : ℝ) := ψ (p, x)
  let d := deriv g 0
  let S (x : ℝ) := T p (x, g x)
  have hg : HasDerivAt g d 0 := h.analyticAt.curry_right.differentiableAt.hasDerivAt
  have hS : HasDerivAt S (a, ν * d) 0 := by
    have h' := hT.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' 0).prodMk hg)
      (Prod.ext rfl h.zero.symm)
    rw [hd, mul_one] at h'
    exact h'
  have hx : HasDerivAt (fun x => (S x).1) a 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hS
  have hy : HasDerivAt (fun x => (S x).2) (ν * d) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hS
  have hx0 : (S 0).1 = 0 := by
    change (T p (0, ψ (p, 0))).1 = 0
    rw [h.zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, h0]
    rfl
  have hxy : (fun x => (S x).2) =ᶠ[𝓝 0] fun x => g (S x).1 := by
    have ht : Tendsto (fun x : ℝ => (p, x)) (𝓝 0) (𝓝 (p, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually h.iterate] with x hx'
    exact hx' 1
  have he : ν * d = d * a := hy.unique ((hg.comp_of_eq _ hx hx0.symm).congr_of_eventuallyEq hxy)
  have hz : d = 0 := by
    by_contra hne
    rw [mul_comm d a] at he
    exact (ha.trans hν).ne (congrArg abs (mul_right_cancel₀ hne he).symm)
  rw [hz] at hg
  exact hg

private theorem graph_of_sequence {u : P × ℝ → OrbitSpace}
    (hu : AnalyticAt ℝ u (p, 0)) (hu0 : u (p, 0) = 0)
    (he : ∀ᶠ q in 𝓝 ((p, (0 : ℝ)), (0 : OrbitSpace)),
      ((q.2 0).1 = q.1.2 ∧ ∀ n, q.2 (n+1) = T q.1.1 (q.2 n)) ↔ u q.1 = q.2) :
    IsAnalyticStableGraph T p (fun q => (u q 0).2) := by
  let ψ (q : P × ℝ) := (u q 0).2
  have ht : Tendsto u (𝓝 (p, 0)) (𝓝 0) := hu0 ▸ hu.continuousAt
  have ht' : Tendsto (fun q => (q, u q)) (𝓝 (p, 0)) (𝓝 ((p, 0), 0)) :=
    tendsto_id.prodMk_nhds ht
  have horb : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), ∀ n : ℕ,
      (T q.1)^[n] (q.2, ψ q) = u q n := by
    filter_upwards [ht'.eventually he] with q hq n
    obtain ⟨hx, hs⟩ := hq.mpr rfl
    induction n with
    | zero => exact Prod.ext hx.symm rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact (hs n).symm
  let ev : OrbitSpace →L[ℝ] (ℝ × ℝ) := evalCLM ℝ 0
  refine ⟨analyticAt_snd.comp ((ev.analyticAt _).comp hu), ?_, ?_, ?_⟩
  · rw [hu0]
    rfl
  · intro ε hε
    filter_upwards [horb, ht.eventually (ball_mem_nhds 0 hε)] with q hq hεq n
    change ‖(T q.1)^[n] (q.2, ψ q)‖ < ε
    rw [hq n]
    exact (norm_coe_le_norm _ _).trans_lt (by simpa only [mem_ball, dist_zero_right] using hεq)
  · obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hV
    refine ⟨r, hr, ?_⟩
    filter_upwards [hU] with q hq y hy
    let z := ofNormedAddCommGroupDiscrete (fun n : ℕ => (T q.1)^[n] (q.2, y)) r hy
    have hz : z ∈ V := hball (by
      rw [mem_closedBall, dist_zero_right]
      exact norm_le_of_nonempty.mpr hy)
    have heq : u q = z := (huv (a := (q, z)) ⟨hq, hz⟩).mp
      ⟨rfl, fun n => Function.iterate_succ_apply' _ n _⟩
    rw [heq]
    rfl

variable [CompleteSpace P] {a ν : ℝ}

/-- Stable graph theorem with the two nonlinear terms bundled into `N`.
Only the spatial derivative at the base parameter is prescribed. -/
theorem exists_analytic_stableGraph_of_remainder {N : P × (ℝ × ℝ) → ℝ × ℝ}
    (ha : |a| < 1) (hν : 1 < |ν|) (hN : AnalyticAt ℝ N (p, 0)) (h0 : N (p, 0) = 0)
    (hd : HasFDerivAt (fun z => N (p, z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) 0) :
    ∃ ψ : P × ℝ → ℝ, IsAnalyticStableGraph (saddleMap a ν N) p ψ := by
  obtain ⟨u, hu, hu0, he⟩ := exists_analyticAt_stableOrbit ha hν hN h0 hd
  exact ⟨_, graph_of_sequence hu hu0 he⟩

/-- The scalar-coordinate form of the analytic stable graph theorem. -/
theorem exists_analytic_stableGraph_of_components {f g : P × (ℝ × ℝ) → ℝ}
    (ha : |a| < 1) (hν : 1 < |ν|)
    (hf : AnalyticAt ℝ f (p, 0)) (hg : AnalyticAt ℝ g (p, 0))
    (hf0 : f (p, 0) = 0) (hg0 : g (p, 0) = 0)
    (hdf : HasFDerivAt (fun z => f (p, z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0)
    (hdg : HasFDerivAt (fun z => g (p, z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0) :
    ∃ ψ : P × ℝ → ℝ, IsAnalyticStableGraph
      (fun t z => (a * z.1 + f (t, z), ν * z.2 + g (t, z))) p ψ := by
  refine exists_analytic_stableGraph_of_remainder ha hν (hf.prod hg)
    (Prod.ext hf0 hg0) ?_
  convert hdf.prodMk hdg using 1
  ext <;> rfl

/-- Local analytic stable graph of an analytic return map with diagonal
hyperbolic spatial derivative at the base fixed point. -/
theorem exists_analytic_stableGraph (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ ψ : P × ℝ → ℝ, IsAnalyticStableGraph T p ψ := by
  let L := fderiv ℝ (T p) 0
  let N (q : P × (ℝ × ℝ)) := T q.1 q.2 - L q.2
  have hN : AnalyticAt ℝ N (p, 0) := hT.sub ((L.analyticAt _).comp analyticAt_snd)
  have hz : N (p, 0) = 0 := by simp [N, h0]
  have hTp : HasFDerivAt (T p) L 0 := hT.curry_right.differentiableAt.hasFDerivAt
  have hdN : HasFDerivAt (fun z => N (p, z)) (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) 0 := by
    have h := hTp.sub L.hasFDerivAt
    rw [sub_self] at h
    exact h
  have he : saddleMap a ν N = T := by
    funext t z
    change (a * z.1 + (T t z - L z).1, ν * z.2 + (T t z - L z).2) = T t z
    rw [show L z = _ from hd z]
    simp
  rw [← he]
  exact exists_analytic_stableGraph_of_remainder ha hν hN hz hdN

/-- Nearby graph points converge to the analytically continued fixed point.
Fixing the origin for all nearby parameters is unnecessary. -/
theorem IsAnalyticStableGraph.attracts (h : IsAnalyticStableGraph T p ψ)
    (ha : |a| < 1) (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, (fderiv ℝ (T p) 0 z).1 = a * z.1) :
    ∃ w : P → ℝ × ℝ, AnalyticAt ℝ w p ∧ w p = 0 ∧ (∀ᶠ t in 𝓝 p, T t (w t) = w t) ∧
      ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
        Tendsto (fun n : ℕ => (T q.1)^[n] (q.2, ψ q)) atTop (𝓝 (w q.1)) := by
  let G (q : P × ℝ) := (q.2, ψ q)
  let H (q : P × ℝ) := (T q.1 (G q)).1
  have hG : AnalyticAt ℝ G (p, 0) := analyticAt_snd.prod h.analyticAt
  have hG0 : G (p, 0) = 0 := Prod.ext rfl h.zero
  have hH : AnalyticAt ℝ H (p, 0) :=
    analyticAt_fst.comp (hT.comp_of_eq (analyticAt_fst.prod hG) (Prod.ext rfl hG0))
  have hH0 : H (p, 0) = 0 := by simp [H, hG0, h0]
  have hD : HasDerivAt (fun x => H (p, x)) a 0 := by
    have ht : HasFDerivAt (T p) (fderiv ℝ (T p) 0) 0 :=
      hT.curry_right.differentiableAt.hasFDerivAt
    have hs := ht.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' 0).prodMk h.analyticAt.curry_right.differentiableAt.hasDerivAt) hG0.symm
    have h' : HasDerivAt (fun x => H (p, x))
        (fderiv ℝ (T p) 0 (1, deriv (fun x => ψ (p, x)) 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hs
    rw [hd, mul_one] at h'
    exact h'
  have hnorm : ‖fderiv ℝ (fun x => H (p, x)) 0‖ < 1 := by
    rw [← norm_deriv_eq_norm_fderiv, hD.deriv, Real.norm_eq_abs]
    exact ha
  obtain ⟨v, hv, hv0, δ, hδ, hv'⟩ :=
    attracting_branch hH hH0 hD.differentiableAt.hasFDerivAt hnorm
  have hi : AnalyticAt ℝ (fun t => (t, v t)) p := analyticAt_id.prod hv
  have hi0 : (p, v p) = (p, (0 : ℝ)) := Prod.ext rfl hv0
  have hit : Tendsto (fun t => (t, v t)) (𝓝 p) (𝓝 (p, 0)) := hi0 ▸ hi.continuousAt
  refine ⟨fun t => G (t, v t), hG.comp_of_eq hi hi0, (congrArg G hi0).trans hG0, ?_, ?_⟩
  · filter_upwards [hv', hit.eventually h.iterate] with t hvt he
    have hfst : (T t (G (t, v t))).1 = v t := hvt.1
    refine Prod.ext hfst ?_
    have hsnd : (T t (G (t, v t))).2 = ψ (t, (T t (G (t, v t))).1) := he 1
    rwa [hfst] at hsnd
  · have ht : Tendsto Prod.fst (𝓝 (p, (0 : ℝ))) (𝓝 p) := continuous_fst.continuousAt
    filter_upwards [ht.eventually hv', ht.eventually (hit.eventually hG.eventually_analyticAt),
      h.iterate, h.small δ hδ] with q hq hc he hs
    let z (n : ℕ) := (T q.1)^[n] (q.2, ψ q)
    have heq (n : ℕ) : G (q.1, (z n).1) = z n := Prod.ext rfl (he n).symm
    have hx : Tendsto (fun n => (z n).1) atTop (𝓝 (v q.1)) := by
      apply hq.2 _ (fun n => (norm_fst_le _).trans_lt (hs n))
      intro n
      change ((T q.1)^[n+1] (q.2, ψ q)).1 = (T q.1 (G (q.1, (z n).1))).1
      rw [Function.iterate_succ_apply', heq]
    have htt : Tendsto (fun n => (q.1, (z n).1)) atTop (𝓝 (q.1, v q.1)) :=
      tendsto_const_nhds.prodMk_nhds hx
    exact (hc.continuousAt.tendsto.comp htt).congr' (Eventually.of_forall heq)

end Graph

end Neck
