-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Neck.Defs
public import Neck.Levels

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Neck
namespace Elliptic

/-! Simultaneous regularization at the two primaries. The angle is lifted to the
real line. The phase coordinates are `((u,v),(y₁,y₂))`, with the momenta given
by the cotangent change of coordinates. -/

/-- Physical momentum, used only off the branch locus. -/
def p (z : Phase) : Param :=
  ((a z.1 * z.2.1 - b z.1 * z.2.2) / D z.1, (b z.1 * z.2.1 + a z.1 * z.2.2) / D z.1)

def toPhysical (m : ℝ) (z : Phase) : Phase := (q m z.1, p z)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- Joint analyticity in mass, absolute energy and all four phase coordinates. -/
theorem analyticAt_K (x : Param × Phase) :
    AnalyticAt ℝ (fun t : Param × Phase => K t.1.1 t.1.2 t.2) x := by
  simp only [K, q, D, a, b, rA, rB]
  fun_prop

theorem analyticAt_K_fixed (m E : ℝ) (z : Phase) : AnalyticAt ℝ (K m E) z :=
  (analyticAt_K ((m, E), z)).comp (analyticAt_const.prod analyticAt_id)

theorem analyticAt_dK (x : Param × Phase) (v : Phase) :
    AnalyticAt ℝ (fun t : Param × Phase => fderiv ℝ (K t.1.1 t.1.2) t.2 v) x := by
  let F := fun t : Param × Phase => K t.1.1 t.1.2 t.2
  have he (t : Param × Phase) : fderiv ℝ (K t.1.1 t.1.2) t.2 v =
      fderiv ℝ F t (0, v) := by
    have h := (analyticAt_K t).differentiableAt.hasFDerivAt.comp t.2
      (hasFDerivAt_prodMk_right t.1 t.2)
    exact congrArg (fun L : Phase →L[ℝ] ℝ => L v) h.fderiv
  simp_rw [he]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0, v) : Param × Phase)).analyticAt _).comp
    (analyticAt_K x).fderiv

theorem analyticAt_X (x : Param × Phase) :
    AnalyticAt ℝ (fun t : Param × Phase => X t.1.1 t.1.2 t.2) x :=
  ((analyticAt_dK x (0, (1, 0))).prod (analyticAt_dK x (0, (0, 1)))).prod
    ((analyticAt_dK x ((1, 0), 0)).neg.prod (analyticAt_dK x ((0, 1), 0)).neg)

/-- Analyticity with the energy measured from the lower neck level. No
restriction on the phase point or the energy excess is needed. -/
theorem analyticAt_ode {p : Param} {z : Phase} (hm : p.1 ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ ode (p,z) := by
  have h : AnalyticAt ℝ (fun t : Param × Phase =>
      ((t.1.1, lowerLevel t.1.1 + t.1.2), t.2)) (p,z) := by
    have hl := analyticOnNhd_lowerLevel p.1 hm
    have ha : AnalyticAt ℝ (fun t : Param × Phase => t.1.1) (p,z) := by fun_prop
    exact (ha.prod ((hl.comp_of_eq ha rfl).add (analyticAt_snd.comp analyticAt_fst))).prod
      analyticAt_snd
  exact analyticAt_const.prod ((analyticAt_X _).comp h)

/-! ### Physical distances and the rescaled Hamiltonian -/

theorem rA_nonneg (w : Param) : 0 ≤ rA w := by
  unfold rA
  linarith only [Real.one_le_cosh w.1, Real.neg_one_le_cos w.2]

theorem rB_nonneg (w : Param) : 0 ≤ rB w := by
  unfold rB
  linarith only [Real.one_le_cosh w.1, Real.cos_le_one w.2]

theorem radius_A (m : ℝ) (w : Param) : radius (-m) (q m w) = rA w := by
  rw [radius, ← Real.sqrt_sq (rA_nonneg w)]
  congr 1
  simp only [q, rA]
  linear_combination
    (Real.cos w.2 ^ 2 - 1) / 4 * Real.cosh_sq_sub_sinh_sq w.1 +
    Real.sinh w.1 ^ 2 / 4 * Real.sin_sq_add_cos_sq w.2

theorem radius_B (m : ℝ) (w : Param) : radius (1 - m) (q m w) = rB w := by
  rw [radius, ← Real.sqrt_sq (rB_nonneg w)]
  congr 1
  simp only [q, rB]
  linear_combination
    (Real.cos w.2 ^ 2 - 1) / 4 * Real.cosh_sq_sub_sinh_sq w.1 +
    Real.sinh w.1 ^ 2 / 4 * Real.sin_sq_add_cos_sq w.2

theorem D_eq (w : Param) : D w = rA w * rB w := by
  unfold D a b rA rB
  linear_combination
    -(Real.cos w.2 ^ 2) / 4 * Real.cosh_sq_sub_sinh_sq w.1 +
    Real.cosh w.1 ^ 2 / 4 * Real.sin_sq_add_cos_sq w.2

theorem D_eq_radii (m : ℝ) (w : Param) :
    D w = radius (-m) (q m w) * radius (1 - m) (q m w) := by
  rw [radius_A, radius_B, D_eq]

theorem D_nonneg (w : Param) : 0 ≤ D w := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem regular_iff (m : ℝ) (z : Phase) : Regular m (toPhysical m z) ↔ D z.1 ≠ 0 := by
  simp only [Regular, toPhysical, radius_A, radius_B, D_eq, mul_ne_zero_iff,
    (rA_nonneg z.1).lt_iff_ne', (rB_nonneg z.1).lt_iff_ne']

theorem analyticAt_toPhysical {m : ℝ} {z : Phase} (hd : D z.1 ≠ 0) :
    AnalyticAt ℝ (fun t : ℝ × Phase => toPhysical t.1 t.2) (m,z) := by
  unfold toPhysical q p a b
  have hD : AnalyticAt ℝ (fun t : ℝ × Phase => D t.2.1) (m,z) := by
    unfold D a b
    fun_prop
  refine AnalyticAt.prod (AnalyticAt.prod ?_ ?_)
    (AnalyticAt.prod (AnalyticAt.div ?_ hD hd) (AnalyticAt.div ?_ hD hd)) <;> fun_prop

theorem K_eq (m E : ℝ) {z : Phase} (hd : D z.1 ≠ 0) :
    K m E z = D z.1 * (H m (toPhysical m z) - E) := by
  have hkin : D z.1 * (((p z).1 ^ 2 + (p z).2 ^ 2) / 2) =
      (z.2.1 ^ 2 + z.2.2 ^ 2) / 2 := by
    simp only [p]
    field_simp
    unfold D
    ring
  have hA : rA z.1 ≠ 0 := left_ne_zero_of_mul (D_eq z.1 ▸ hd : rA z.1 * rB z.1 ≠ 0)
  have hB : rB z.1 ≠ 0 := right_ne_zero_of_mul (D_eq z.1 ▸ hd : rA z.1 * rB z.1 ≠ 0)
  simp only [H, toPhysical, radius_A, radius_B, mul_sub, mul_add, hkin]
  unfold K
  rw [mul_left_comm (D z.1) (q m z.1).2, mul_left_comm (D z.1) (q m z.1).1]
  simp only [p, mul_div_cancel₀ _ hd]
  rw [D_eq]
  field_simp

theorem K_zero_iff (m E : ℝ) {z : Phase} (hd : D z.1 ≠ 0) :
    K m E z = 0 ↔ H m (toPhysical m z) = E := by
  rw [K_eq m E hd, mul_eq_zero, or_iff_right hd, sub_eq_zero]

/-! ### Collision fibers -/

/-- The velocity in the two covering coordinates. -/
theorem X_fst (m E : ℝ) (z : Phase) :
    (X m E z).1 =
      (z.2.1 + (q m z.1).2 * a z.1 - (q m z.1).1 * b z.1,
       z.2.2 - (q m z.1).2 * b z.1 - (q m z.1).1 * a z.1) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z.2)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)
  have ht := ((hx.pow 2).add (hy.pow 2)).mul_const (2 : ℝ)⁻¹
  have h₁ := ((hx.const_mul (a z.1)).sub (hy.const_mul (b z.1))).const_mul (q m z.1).2
  have h₂ := ((hx.const_mul (b z.1)).add (hy.const_mul (a z.1))).const_mul (q m z.1).1
  have h := (((((ht.add h₁).sub h₂).sub_const ((1 - m) * rB z.1)).sub_const
    (m * rA z.1)).sub_const (E * D z.1))
  have hK := (analyticAt_K_fixed m E z).differentiableAt.hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right z.1 z.2)
  have he := hK.unique (by
    simpa only [Function.comp_def, K, div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using h :
      HasFDerivAt (K m E ∘ fun y => (z.1, y)) _ z.2)
  have hv (v : Param) := congrArg (fun L : Param →L[ℝ] ℝ => L v) he
  ext
  · refine (hv (1, 0)).trans ?_
    simp
  · refine (hv (0, 1)).trans ?_
    simp
    ring

theorem D_zero_iff (w : Param) : D w = 0 ↔ a w = 0 ∧ b w = 0 := sq_add_sq_eq_zero

theorem D_eq_squares (w : Param) : D w = (Real.sinh w.1 ^ 2 + Real.sin w.2 ^ 2) / 4 := by
  rw [D_eq]
  unfold rA rB
  linear_combination
    Real.cosh_sq_sub_sinh_sq w.1 / 4 - Real.sin_sq_add_cos_sq w.2 / 4

theorem collision_locus (w : Param) :
    D w = 0 ↔ w.1 = 0 ∧ ∃ n : ℤ, (n : ℝ) * Real.pi = w.2 := by
  rw [D_eq_squares, div_eq_zero_iff, or_iff_left (by norm_num : (4 : ℝ) ≠ 0),
    sq_add_sq_eq_zero, Real.sinh_eq_zero, Real.sin_eq_zero_iff]

theorem collision_cases {w : Param} (hd : D w = 0) :
    rA w = 0 ∧ rB w = 1 ∨ rA w = 1 ∧ rB w = 0 := by
  rw [D_eq, mul_eq_zero] at hd
  rcases hd with ha | hb
  · refine Or.inl ⟨ha, ?_⟩
    unfold rA at ha
    unfold rB
    linarith only [ha, Real.one_le_cosh w.1, Real.neg_one_le_cos w.2]
  · refine Or.inr ⟨?_, hb⟩
    unfold rB at hb
    unfold rA
    linarith only [hb, Real.one_le_cosh w.1, Real.cos_le_one w.2]

/-- On either collision fiber the momentum has squared length twice the
corresponding primary mass. -/
theorem collision_level {m E : ℝ} {z : Phase} (hd : D z.1 = 0) :
    K m E z = 0 ↔ z.2.1 ^ 2 + z.2.2 ^ 2 = 2 * ((1 - m) * rB z.1 + m * rA z.1) := by
  obtain ⟨ha, hb⟩ := (D_zero_iff _).mp hd
  simp only [K, hd, ha, hb, zero_mul, sub_zero, add_zero, mul_zero]
  constructor <;> intro h <;> linarith only [h]

theorem momentum_ne_zero {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hd : D z.1 = 0) (hk : K m E z = 0) : z.2 ≠ 0 := by
  intro h
  have he := (collision_level hd).mp hk
  rcases collision_cases hd with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [h, Prod.fst_zero, Prod.snd_zero, ha, hb] at he <;> linarith only [he, hm.1, hm.2]

theorem X_fst_collision (m E : ℝ) {z : Phase} (hd : D z.1 = 0) : (X m E z).1 = z.2 := by
  obtain ⟨ha, hb⟩ := (D_zero_iff _).mp hd
  simp [X_fst, ha, hb]

theorem X_ne_zero_collision {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hd : D z.1 = 0) (hk : K m E z = 0) : X m E z ≠ 0 := by
  intro h
  exact momentum_ne_zero hm hd hk ((X_fst_collision m E hd).symm.trans (congrArg Prod.fst h))

theorem regular_collision {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hd : D z.1 = 0) (hk : K m E z = 0) : fderiv ℝ (K m E) z ≠ 0 := by
  intro h
  exact X_ne_zero_collision hm hd hk (by simp [X, h])

/-! ### Lifts and the canonical coordinate change -/

private theorem cosh_coord (m : ℝ) (w : Param) :
    Complex.cosh ⟨w.1, w.2⟩ = ⟨2 * ((q m w).1 - (1 / 2 - m)), 2 * (q m w).2⟩ := by
  rw [← Complex.re_add_im (⟨w.1, w.2⟩ : ℂ), Complex.cosh_add, Complex.cosh_mul_I,
    Complex.sinh_mul_I]
  apply Complex.ext <;>
    simp [Complex.sinh_ofReal_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, q] <;> ring

/-- The lifted configuration map covers the entire plane, including both
branch values. Solve the quadratic for the complex exponential of `u + iv`. -/
theorem q_surjective (m : ℝ) : Function.Surjective (q m) := by
  intro x
  let c : ℂ := ⟨2 * (x.1 - (1 / 2 - m)), 2 * x.2⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 1) zero_lt_two
  have h : (c + t) * (c - t) = 1 := by linear_combination -ht
  have hn : c + t ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  let s := Complex.log (c + t)
  have he : Complex.cosh s = c := by
    rw [Complex.cosh, Complex.exp_neg, show Complex.exp s = c + t from Complex.exp_log hn,
      inv_eq_of_mul_eq_one_right h]
    ring
  have hw := (cosh_coord m (s.re, s.im)).symm.trans he
  refine ⟨(s.re, s.im), Prod.ext ?_ ?_⟩
  · have hr := congrArg Complex.re hw
    simp only [c] at hr
    linarith only [hr]
  · have hi := congrArg Complex.im hw
    simp only [c] at hi
    linarith only [hi]

/-- Each regular physical point lifts by the transpose of the configuration
Jacobian on momenta. -/
theorem exists_lift {m : ℝ} {x : Phase} (hr : Regular m x) :
    ∃ z : Phase, D z.1 ≠ 0 ∧ toPhysical m z = x := by
  obtain ⟨w, hw⟩ := q_surjective m x.1
  have hd : D w ≠ 0 := by
    rw [D_eq_radii m, hw]
    exact (mul_pos hr.1 hr.2).ne'
  refine ⟨(w, (a w * x.2.1 + b w * x.2.2, -b w * x.2.1 + a w * x.2.2)), hd, Prod.ext hw ?_⟩
  ext <;> simp only [toPhysical, p] <;> field_simp <;> unfold D <;> ring

theorem q_neg (m : ℝ) (w : Param) : q m (-w) = q m w := by
  simp [q]

theorem q_periodic (m u : ℝ) : Function.Periodic (fun v => q m (u,v)) (2 * Real.pi) := by
  intro v
  simp [q]

theorem analyticAt_q (m : ℝ) (w : Param) : AnalyticAt ℝ (q m) w := by
  unfold q
  exact AnalyticAt.prod (by fun_prop) (by fun_prop)

theorem fderiv_q (m : ℝ) (w v : Param) :
    fderiv ℝ (q m) w v = (a w * v.1 - b w * v.2, b w * v.1 + a w * v.2) := by
  have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := w)
  have hv := hasFDerivAt_snd (𝕜 := ℝ) (p := w)
  have h₁ := ((hu.cosh.mul hv.cos).mul_const (2 : ℝ)⁻¹).const_add (1 / 2 - m)
  have h₂ := (hu.sinh.mul hv.sin).mul_const (2 : ℝ)⁻¹
  have he := (analyticAt_q m w).differentiableAt.hasFDerivAt.unique (by
    simpa only [q, div_eq_mul_inv, Pi.mul_apply] using h₁.prodMk h₂ :
      HasFDerivAt (fun t => q m t) _ w)
  rw [he]
  ext <;> simp [a, b] <;> ring

theorem analyticAt_toPhysical_fixed (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) :
    AnalyticAt ℝ (toPhysical m) z :=
  (analyticAt_toPhysical (m := m) hd).comp (analyticAt_const.prod analyticAt_id)

theorem fderiv_toPhysical_fst (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) (v : Phase) :
    (fderiv ℝ (toPhysical m) z v).1 = fderiv ℝ (q m) z.1 v.1 := by
  have h := (analyticAt_toPhysical_fixed m hd).differentiableAt.hasFDerivAt.fst
  have hq := (analyticAt_q m z.1).differentiableAt.hasFDerivAt.comp z hasFDerivAt_fst
  exact congrArg (fun L : Phase →L[ℝ] Param => L v) (h.unique hq)

/-- Tautological one-form in canonical coordinates. -/
def liouville (z v : Phase) : ℝ := z.2.1 * v.1.1 + z.2.2 * v.1.2

/-- The canonical symplectic form `∑ dqᵢ ∧ dpᵢ`. -/
def omega (v w : Phase) : ℝ := liouville w v - liouville v w

theorem pullback_liouville (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) (v : Phase) :
    liouville (toPhysical m z) (fderiv ℝ (toPhysical m) z v) = liouville z v := by
  unfold liouville
  rw [fderiv_toPhysical_fst m hd, fderiv_q]
  simp only [toPhysical, p]
  field_simp
  unfold D
  ring

/-- Differentiating preservation of the one-form and taking the alternating
part cancels the Hessian of the coordinate change. -/
theorem symplectic_of_liouville {F : Phase → Phase} {z : Phase} (hf : AnalyticAt ℝ F z)
    (h : ∀ᶠ x in 𝓝 z, ∀ v, liouville (F x) (fderiv ℝ F x v) = liouville x v)
    (v w : Phase) : omega (fderiv ℝ F z v) (fderiv ℝ F z w) = omega v w := by
  have hd := hf.differentiableAt.hasFDerivAt
  have hid := hasFDerivAt_id (𝕜 := ℝ) z
  have hp (u t : Phase) :
      liouville (fderiv ℝ F z u) (fderiv ℝ F z t) +
        liouville (F z) (fderiv ℝ (fderiv ℝ F) z u t) = liouville u t := by
    have ht := hf.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const t z)
    rw [ContinuousLinearMap.comp_zero, zero_add] at ht
    have hl := (hd.snd.fst.mul ht.fst.fst).add (hd.snd.snd.mul ht.fst.snd)
    have hr := (hid.snd.fst.mul_const t.1.1).add (hid.snd.snd.mul_const t.1.2)
    have he := (hl.congr_of_eventuallyEq
      (show (fun x => liouville x t) =ᶠ[𝓝 z] _ from h.mono fun x hx => (hx t).symm)).unique hr
    have he' := congrArg (fun L : Phase →L[ℝ] ℝ => L u) he
    simp [ContinuousLinearMap.flip_apply] at he'
    unfold liouville
    linarith only [he']
  have hs := (hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) w v
  have hw := hp w v
  rw [hs] at hw
  unfold omega
  linear_combination hw - hp v w

theorem symplectic (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) (v w : Phase) :
    omega (fderiv ℝ (toPhysical m) z v) (fderiv ℝ (toPhysical m) z w) = omega v w := by
  refine symplectic_of_liouville (analyticAt_toPhysical_fixed m hd) ?_ v w
  have hc : Continuous (fun x : Phase => D x.1) := by unfold D a b; fun_prop
  exact (hc.continuousAt.eventually_ne hd).mono fun _ hx => pullback_liouville m hx

theorem omega_ext {u v : Phase} (h : ∀ w, omega u w = omega v w) : u = v := by
  ext
  · simpa [omega, liouville] using h (0, (1, 0))
  · simpa [omega, liouville] using h (0, (0, 1))
  · simpa [omega, liouville] using h ((1, 0), 0)
  · simpa [omega, liouville] using h ((0, 1), 0)

theorem fderiv_toPhysical_bijective (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) :
    Function.Bijective (fderiv ℝ (toPhysical m) z) := by
  have hi : Function.Injective (fderiv ℝ (toPhysical m) z) := by
    intro u v huv
    apply omega_ext
    intro w
    rw [← symplectic m hd u w, ← symplectic m hd v w, huv]
  exact ⟨hi, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (toPhysical m) z).toLinearMap) hi⟩

/-- The cotangent change has an analytic local inverse at every regular lift. -/
theorem local_inverse (m : ℝ) {z : Phase} (hd : D z.1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph Phase Phase, (e : Phase → Phase) = toPhysical m ∧
      z ∈ e.source ∧ AnalyticAt ℝ e.symm (toPhysical m z) := by
  have ha := analyticAt_toPhysical_fixed m hd
  let L := (LinearEquiv.ofBijective (fderiv ℝ (toPhysical m) z).toLinearMap
    (fderiv_toPhysical_bijective m hd)).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt (toPhysical m) (L : Phase →L[ℝ] Phase) z := ha.hasStrictFDerivAt
  let e := hL.toOpenPartialHomeomorph (toPhysical m)
  have hz : z ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
  exact ⟨e, rfl, hz, e.analyticAt_symm' (i := L) hz ha rfl⟩

/-! ### Hamiltonian fields and the physical time factor -/

theorem omega_X (m E : ℝ) (z v : Phase) :
    omega (X m E z) v = fderiv ℝ (K m E) z v := by
  have he : v.1.1 • (((1, 0), 0) : Phase) + v.1.2 • (((0, 1), 0) : Phase) +
      v.2.1 • ((0, (1, 0)) : Phase) + v.2.2 • ((0, (0, 1)) : Phase) = v := by
    ext <;> simp
  refine Eq.trans ?_ (congrArg (fderiv ℝ (K m E) z) he)
  simp only [omega, liouville, X, map_add, map_smul, smul_eq_mul]
  ring

theorem dK_X (m E : ℝ) (z : Phase) : fderiv ℝ (K m E) z (X m E z) = 0 := by
  rw [← omega_X, omega, sub_self]

private theorem potential_deriv (μ c : ℝ) {x : Phase} (hr : 0 < radius c x.1) :
    ∃ L : Phase →L[ℝ] ℝ, HasFDerivAt (fun y : Phase => μ / radius c y.1) L x ∧
      ∀ v, L v = -(μ / radius c x.1 ^ 3) * ((x.1.1 - c) * v.1.1 + x.1.2 * v.1.2) := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ht := ((h.fst.sub_const c).pow 2).add (h.snd.pow 2)
  have hs := ht.sqrt (Real.sqrt_pos.mp hr).ne'
  have hi := ((hasDerivAt_inv hr.ne').comp_hasFDerivAt x hs).const_mul μ
  refine ⟨_, (by simpa only [div_eq_mul_inv] using! hi :
    HasFDerivAt (𝕜 := ℝ) (fun y : Phase => μ / radius c y.1) _ x), ?_⟩
  intro v
  simp [radius]
  unfold radius at hr
  field_simp
  ring

/-- The physical rotating field has the same symplectic sign as `X`. -/
theorem field_spec {m : ℝ} {x : Phase} (hr : Regular m x) :
    DifferentiableAt ℝ (H m) x ∧ ∀ v, omega (field m x) v = fderiv ℝ (H m) x v := by
  obtain ⟨A, ha, ea⟩ := potential_deriv (1 - m) (-m) hr.1
  obtain ⟨B, hb, eb⟩ := potential_deriv m (1 - m) hr.2
  have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hv := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have ht := ((hv.fst.pow 2).add (hv.snd.pow 2)).mul_const (2 : ℝ)⁻¹
  have h := ((((ht.add (hu.snd.mul hv.fst)).sub (hu.fst.mul hv.snd)).sub ha).sub hb)
  have hh := (by
    simpa only [H, div_eq_mul_inv] using! h :
      HasFDerivAt (𝕜 := ℝ) (fun y => H m y) _ x)
  refine ⟨hh.differentiableAt, fun v => ?_⟩
  rw [show fderiv ℝ (H m) x = _ from hh.fderiv]
  simp [omega, liouville, field, ea, eb]
  ring

/-- On the energy surface the term multiplying the derivative of `D` vanishes. -/
theorem dK_eq {m E : ℝ} {z : Phase} (hd : D z.1 ≠ 0) (hk : K m E z = 0) (v : Phase) :
    fderiv ℝ (K m E) z v = D z.1 * fderiv ℝ (H m) (toPhysical m z)
      (fderiv ℝ (toPhysical m) z v) := by
  have hD : DifferentiableAt ℝ (fun x : Phase => D x.1) z := by
    unfold D a b
    fun_prop
  have he : K m E =ᶠ[𝓝 z] fun x => D x.1 * (H m (toPhysical m x) - E) :=
    (hD.continuousAt.eventually_ne hd).mono fun _ hx => K_eq m E hx
  have hH := (field_spec ((regular_iff m z).mpr hd)).1
  have hf := hH.hasFDerivAt.comp z (analyticAt_toPhysical_fixed m hd).differentiableAt.hasFDerivAt
  have hh := (hD.hasFDerivAt.mul (hf.sub_const E)).congr_of_eventuallyEq he
  rw [hh.fderiv]
  simp [(K_zero_iff m E hd).mp hk]

/-- The physical time factor is positive off the primaries. The pushforward
of the regularized field on the zero level is exactly `D` times `Neck.field`. -/
theorem fderiv_toPhysical_X {m E : ℝ} {z : Phase} (hd : D z.1 ≠ 0) (hk : K m E z = 0) :
    fderiv ℝ (toPhysical m) z (X m E z) = D z.1 • field m (toPhysical m z) := by
  apply omega_ext
  intro w
  obtain ⟨v, rfl⟩ := (fderiv_toPhysical_bijective m hd).2 w
  rw [symplectic m hd, omega_X, dK_eq hd hk, ← (field_spec ((regular_iff m z).mpr hd)).2]
  simp [omega, liouville]
  ring

/-- Regularity on the entire zero level follows from absence of physical
equilibria at this energy, since the extra collision fibers are regular. -/
theorem X_ne_zero {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hc : ¬ Critical m E) (hk : K m E z = 0) : X m E z ≠ 0 := by
  by_cases hd : D z.1 = 0
  · exact X_ne_zero_collision hm hd hk
  intro hx
  have he := fderiv_toPhysical_X hd hk
  rw [hx, map_zero] at he
  exact hc ⟨toPhysical m z, (regular_iff m z).mpr hd, (smul_eq_zero.mp he.symm).resolve_left hd,
    (K_zero_iff m E hd).mp hk⟩

theorem regular_band {m E : ℝ} {z : Phase} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hE : E ∈ Ioo (lowerLevel m) (upperLevel m)) (hk : K m E z = 0) :
    X m E z ≠ 0 ∧ fderiv ℝ (K m E) z ≠ 0 := by
  have hc : ¬ Critical m E := fun h =>
    hE.2.not_ge ((neckLevels_canonical hm).2.2.2 E h hE.1)
  have hx := X_ne_zero hm hc hk
  exact ⟨hx, fun h => hx (by simp [X, h])⟩

/-! ### Sheets of the cover -/

/-- A full turn of the lifted angle and the central involution generate
the transformations between regular lifts. -/
def deck (i : Bool × ℤ) : Phase ≃ₜ Phase :=
  (if i.1 then Homeomorph.neg Phase else Homeomorph.refl Phase).trans
    (Homeomorph.addRight ((0, i.2 * (2 * Real.pi)), 0))

theorem deck_false (n : ℤ) (z : Phase) :
    deck (false,n) z = ((z.1.1, z.1.2 + n * (2 * Real.pi)), z.2) := by
  ext <;> simp [deck]

theorem deck_true (n : ℤ) (z : Phase) :
    deck (true,n) z = ((-z.1.1, -z.1.2 + n * (2 * Real.pi)), -z.2) := by
  ext <;> simp [deck]

theorem toPhysical_deck (m : ℝ) (i : Bool × ℤ) (z : Phase) :
    toPhysical m (deck i z) = toPhysical m z := by
  rcases i with ⟨_ | _, n⟩ <;>
    simp [deck_false, deck_true, toPhysical, q, p, D, a, b, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, neg_div]

theorem K_deck (m E : ℝ) (i : Bool × ℤ) (z : Phase) : K m E (deck i z) = K m E z := by
  rcases i with ⟨_ | _, n⟩ <;>
    simp [deck_false, deck_true, K, q, D, a, b, rA, rB, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, neg_div]

/-- The regularized dynamics respect both sheets, even above the primaries. -/
theorem X_deck (m E : ℝ) (i : Bool × ℤ) (z : Phase) :
    X m E (deck i z) = if i.1 then -X m E z else X m E z := by
  let L := ContinuousLinearMap.id ℝ Phase
  have hd : HasFDerivAt (deck i) (if i.1 then -L else L) z := by
    let t : Phase := ((0, i.2 * (2 * Real.pi)), 0)
    have h := hasFDerivAt_id (𝕜 := ℝ) z
    unfold deck
    split
    · exact h.neg.add_const t
    · exact h.add_const t
  have hk := (analyticAt_K_fixed m E (deck i z)).differentiableAt.hasFDerivAt.comp z hd
  rw [show K m E ∘ deck i = K m E from funext (K_deck m E i)] at hk
  cases hi : i.1 <;> ext <;> simp [X, hk.fderiv, hi, L]

theorem deck_injective {z : Phase} (hd : D z.1 ≠ 0) :
    Function.Injective (fun i => deck i z) := by
  have hs (n k : ℤ) : deck (false,n) z ≠ deck (true,k) z := by
    intro h
    have ha := congrArg (fun x : Phase => a x.1) h
    have hb := congrArg (fun x : Phase => b x.1) h
    simp only [deck_false, deck_true, a, b, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, Real.sinh_neg, Real.cosh_neg, Real.sin_neg, Real.cos_neg]
      at ha hb
    apply hd
    rw [D_zero_iff]
    unfold a b
    constructor <;> linarith only [ha, hb]
  have hn {n k : ℤ} {x : ℝ} (h : x + n * (2 * Real.pi) = x + k * (2 * Real.pi)) : n = k := by
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h)
  rintro ⟨_ | _, n⟩ ⟨_ | _, k⟩ h
  · simp only [deck_false, Prod.mk.injEq, true_and, and_true] at h
    rw [hn h]
  · exact (hs n k h).elim
  · exact (hs k n h.symm).elim
  · simp only [deck_true, Prod.mk.injEq, true_and, and_true] at h
    rw [hn h]

private theorem exp_coord_eq {w t : Param}
    (h : Complex.exp ⟨w.1, w.2⟩ = Complex.exp ⟨t.1, t.2⟩) :
    ∃ n : ℤ, w = (t.1, t.2 + n * (2 * Real.pi)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, Prod.ext ?_ ?_⟩
  · simpa using congrArg Complex.re hn
  · simpa using congrArg Complex.im hn

theorem q_fiber {m : ℝ} {w : Param} {z : Phase} (hq : q m w = q m z.1) :
    ∃ i, w = (deck i z).1 := by
  let x : ℂ := ⟨w.1, w.2⟩
  let y : ℂ := ⟨z.1.1, z.1.2⟩
  have hc : Complex.cosh x = Complex.cosh y := by
    rw [show Complex.cosh x = _ from cosh_coord m w,
      show Complex.cosh y = _ from cosh_coord m z.1, hq]
  have hs : Complex.sinh x ^ 2 = Complex.sinh y ^ 2 := by
    rw [Complex.sinh_sq, Complex.sinh_sq, hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · have he : Complex.exp x = Complex.exp y := by
      rw [← Complex.cosh_add_sinh, ← Complex.cosh_add_sinh, hc, h]
    obtain ⟨n, hn⟩ := exp_coord_eq (w := w) (t := z.1) he
    exact ⟨(false,n), by rw [deck_false]; exact hn⟩
  · have he : Complex.exp x = Complex.exp (-y) := by
      rw [← Complex.cosh_add_sinh, ← Complex.cosh_sub_sinh, hc, h, sub_eq_add_neg]
    obtain ⟨n, hn⟩ := exp_coord_eq (w := w) (t := -z.1) he
    exact ⟨(true,n), by rw [deck_true]; exact hn⟩

theorem momentum_pullback {z : Phase} (hd : D z.1 ≠ 0) :
    z.2 = (a z.1 * (p z).1 + b z.1 * (p z).2, -b z.1 * (p z).1 + a z.1 * (p z).2) := by
  ext <;> simp only [p] <;> field_simp <;> unfold D <;> ring

/-- The two signs and the integral turns enumerate each regular fiber without
repetition, including over the interior segment between the two primaries. -/
theorem toPhysical_fiber {m : ℝ} {w z : Phase} (hd : D z.1 ≠ 0)
    (h : toPhysical m w = toPhysical m z) : ∃! i, w = deck i z := by
  obtain ⟨i, hi⟩ := q_fiber (w := w.1) (z := z) (m := m) (congrArg Prod.fst h)
  have hw := (regular_iff m w).mp (h.symm ▸ (regular_iff m z).mpr hd)
  have hi' : D (deck i z).1 ≠ 0 := hi ▸ hw
  have hp : p w = p (deck i z) := congrArg Prod.snd (h.trans (toPhysical_deck m i z).symm)
  have he : w = deck i z := by
    refine Prod.ext hi ?_
    rw [momentum_pullback hw, momentum_pullback hi', hp, hi]
  exact ⟨i, he, fun j hj => deck_injective hd (hj.symm.trans he)⟩

/-- A single local inverse together with all its deck transforms gives
disjoint open sheets covering the full preimage of a regular neighborhood. -/
theorem evenlyCovered {m : ℝ} {x : Phase} (hx : Regular m x) :
    IsEvenlyCovered (toPhysical m) x (Bool × ℤ) := by
  obtain ⟨z, hd, hz⟩ := exists_lift hx
  obtain ⟨e, he, hze, _⟩ := local_inverse m hd
  let V := e.target ∩ {y | Regular m y}
  have hV : IsOpen V := by
    have ho (c : ℝ) : IsOpen {y : Phase | 0 < radius c y.1} := by
      apply isOpen_lt continuous_const
      unfold radius
      fun_prop
    exact e.open_target.inter ((ho (-m)).inter (ho (1 - m)))
  have hxV : x ∈ V := ⟨by rw [← hz, ← he]; exact e.map_source hze, hx⟩
  have hsec {y : Phase} (hy : y ∈ V) : toPhysical m (e.symm y) = y := by
    rw [← he, e.right_inv hy.1]
  have hreg {y : Phase} (hy : y ∈ V) : D (e.symm y).1 ≠ 0 := by
    rw [← regular_iff m, hsec hy]
    exact hy.2
  let s (i : Bool × ℤ) (y : Phase) := deck i (e.symm y)
  let U (i : Bool × ℤ) := s i '' V
  have hs (i : Bool × ℤ) {y : Phase} (hy : y ∈ V) : toPhysical m (s i y) = y :=
    (toPhysical_deck m i _).trans (hsec hy)
  have hopen (i : Bool × ℤ) {W : Set Phase} (hW : W ⊆ V) :
      IsOpen W ↔ IsOpen (toPhysical m ⁻¹' W ∩ U i) := by
    have heq : toPhysical m ⁻¹' W ∩ U i = s i '' W := by
      ext t
      constructor
      · rintro ⟨ht, y, hy, rfl⟩
        exact ⟨y, hs i hy ▸ (show toPhysical m (s i y) ∈ W from ht), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨show toPhysical m (s i y) ∈ W by rwa [hs i (hW hy)], y, hW hy, rfl⟩
    rw [heq, show s i = deck i ∘ e.symm from rfl, Set.image_comp, (deck i).isOpen_image,
      e.isOpen_symm_image_iff_of_subset_target (hW.trans inter_subset_left)]
  have hinj (i : Bool × ℤ) : InjOn (toPhysical m) (U i) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨t, ht, rfl⟩ h
    rw [hs i hy, hs i ht] at h
    rw [h]
  have hsurj (i : Bool × ℤ) : SurjOn (toPhysical m) (U i) V :=
    fun y hy => ⟨s i y, ⟨y, hy, rfl⟩, hs i hy⟩
  have hdisj : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨t, ht, h⟩
    have hty : t = y := (hs j ht).symm.trans ((congrArg (toPhysical m) h).trans (hs i hy))
    subst t
    exact hij (deck_injective (hreg hy) h.symm)
  have hall : toPhysical m ⁻¹' V ⊆ ⋃ i, U i := by
    intro t ht
    obtain ⟨i, hi, _⟩ := toPhysical_fiber (hreg ht) (hsec ht).symm
    exact mem_iUnion.mpr ⟨i, toPhysical m t, ht, hi.symm⟩
  exact IsEvenlyCovered.of_trivialization
    (t := hV.trivializationDiscrete U V hopen hinj hsurj hdisj hall) hxV

theorem isCoveringMapOn (m : ℝ) :
    IsCoveringMapOn (toPhysical m) {x | Regular m x} :=
  fun _ hx => (evenlyCovered hx).to_isEvenlyCovered_preimage

end Elliptic
end Neck
