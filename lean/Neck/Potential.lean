-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Forms

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Neck
namespace Sections

variable {X : Type*} [MetricSpace X] {s : Sections X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients of the incoming one-form in lifted coordinates.
The periodic C¹ extensions are global. Only the pullback identity,
chart differentiability and nonvanishing are required on the strip.
The area orientation is `dv ∧ dθ`. -/
structure SectionForm (r : ReebModel s E) where
  A₀ : Param → ℝ
  B₀ : Param → ℝ
  smoothA₀ : ContDiff ℝ 1 A₀
  smoothB₀ : ContDiff ℝ 1 B₀
  perA₀ : ∀ v, Function.Periodic (fun θ => A₀ (θ,v)) (2 * π)
  perB₀ : ∀ v, Function.Periodic (fun θ => B₀ (θ,v)) (2 * π)
  chart : ∀ p : Param, |p.2| < s.width → DifferentiableAt ℝ (r.e ∘ s.chart false) p
  pullback : ∀ p : Param, |p.2| < s.width → ∀ w : Param,
    r.α ((r.e ∘ s.chart false) p) (fderiv ℝ (r.e ∘ s.chart false) p w) =
      A₀ p * w.1 + B₀ p * w.2
  nonzero : ∀ p : Param, |p.2| < s.width →
    fderiv ℝ A₀ p (0, 1) - fderiv ℝ B₀ p (1, 0) ≠ 0

namespace SectionForm

variable {r : ReebModel s E} (a : SectionForm r)

/-- Radial primitive normalized to vanish at `v = 0`. -/
def F (p : Param) : ℝ := ∫ u in 0..p.2, a.B₀ (p.1,u)

/-- The angular component after subtracting the exact differential. -/
def A (θ v : ℝ) : ℝ := a.A₀ (θ,v) - fderiv ℝ a.F (θ,v) (1, 0)

/-- Signed coefficient of the exterior derivative in the order `(v,θ)`. -/
def b (θ v : ℝ) : ℝ :=
  fderiv ℝ a.A₀ (θ,v) (0, 1) - fderiv ℝ a.B₀ (θ,v) (1, 0)

theorem F_zero (θ : ℝ) : a.F (θ,0) = 0 := by simp [F]

theorem perF (v : ℝ) : Function.Periodic (fun θ => a.F (θ,v)) (2 * π) := by
  intro θ
  exact intervalIntegral.integral_congr fun u _ => a.perB₀ u θ

theorem fderiv_periodic {f : Param → ℝ}
    (hf : ∀ v, Function.Periodic (fun θ => f (θ,v)) (2 * π)) (θ v : ℝ) :
    fderiv ℝ f (θ + 2 * π,v) = fderiv ℝ f (θ,v) := by
  have he : (fun p : Param => f (p + (2 * π,0))) = f := by
    funext ⟨x,y⟩
    change f (x + 2 * π,y + 0) = f (x,y)
    rw [add_zero]
    exact hf y x
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (θ,v)) (2 * π,0)
  rw [he] at hd
  simpa only [Prod.mk_add_mk, add_zero] using hd.symm

theorem perA (v : ℝ) : Function.Periodic (fun θ => a.A θ v) (2 * π) := by
  intro θ
  dsimp only [A]
  rw [fderiv_periodic a.perF]
  exact congrArg (· - _) (a.perA₀ v θ)

theorem perb (v : ℝ) : Function.Periodic (fun θ => a.b θ v) (2 * π) := by
  intro θ
  dsimp only [b]
  rw [fderiv_periodic a.perA₀, fderiv_periodic a.perB₀]

/-- Rescaling to a fixed interval gives joint regularity, including at `v = 0`. -/
theorem smoothF : ContDiff ℝ 1 a.F := by
  let g : Param × ℝ → ℝ := fun z => a.B₀ (z.1.1, z.2 * z.1.2)
  have hs : ContDiff ℝ 1 (fun z : Param × ℝ => (z.1.1, z.2 * z.1.2)) := by fun_prop
  have hg : ContDiff ℝ 1 g := a.smoothB₀.comp hs
  have he : a.F = fun p : Param => p.2 * ∫ t in (0:ℝ)..1, g (p,t) := by
    funext p
    simpa only [smul_eq_mul, zero_mul, one_mul, F, g] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
        (fun u => a.B₀ (p.1,u)) p.2).symm
  rw [he]
  exact contDiff_snd.mul (hg.parametric_intervalIntegral (n := 1))

theorem contF : Continuous a.F := a.smoothF.continuous

theorem contA : Continuous (Function.uncurry a.A) :=
  a.smoothA₀.continuous.sub ((a.smoothF.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((1, 0) : Param))))

theorem contb : Continuous (Function.uncurry a.b) :=
  ((a.smoothA₀.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((0, 1) : Param)))).sub
    ((a.smoothB₀.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((1, 0) : Param))))

theorem radialF (θ v : ℝ) : HasDerivAt (fun u => a.F (θ,u)) (a.B₀ (θ,v)) v :=
  angularPrimitive_hasDerivAt
    (a.smoothB₀.continuous.comp (continuous_const.prodMk continuous_id)) v

theorem fderivF_radial (θ v : ℝ) : fderiv ℝ a.F (θ,v) (0, 1) = a.B₀ (θ,v) :=
  ((a.smoothF.differentiable_one (θ,v)).hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_const v θ).prodMk (hasDerivAt_id' v))).unique (a.radialF θ v)

/-- Differentiate under the integral with the upper endpoint held fixed. -/
theorem angularF (θ v : ℝ) : HasDerivAt (fun x => a.F (x,v))
    (∫ u in 0..v, fderiv ℝ a.B₀ (θ,u) (1, 0)) θ := by
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun x u => a.B₀ (x,u)) (x₀ := θ) (a := 0) (b := v) univ_mem
    a.smoothB₀.contDiffOn
  have he (u : ℝ) : fderiv ℝ (fun x => a.B₀ (x,u)) θ =
      (fderiv ℝ a.B₀ (θ,u)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((a.smoothB₀.differentiable_one (θ,u)).hasFDerivAt.comp θ
      (hasFDerivAt_prodMk_left θ u)).fderiv
  have hc : Continuous (fun u => fderiv ℝ (fun x => a.B₀ (x,u)) θ) := by
    simp_rw [he]
    exact ((a.smoothB₀.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have h := hd.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 v)] at h
  simp_rw [he] at h
  exact h

theorem fderivF_angular (θ v : ℝ) : fderiv ℝ a.F (θ,v) (1, 0) =
    ∫ u in 0..v, fderiv ℝ a.B₀ (θ,u) (1, 0) := by
  have hd := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,v)) (l := a.F) θ
    (a.smoothF.differentiable_one (θ,v)).hasFDerivAt
    ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ v))
  exact hd.unique (a.angularF θ v)

theorem A_zero (θ : ℝ) : a.A θ 0 = a.A₀ (θ,0) := by
  rw [A, a.fderivF_angular, intervalIntegral.integral_same, sub_zero]

theorem radial (θ v : ℝ) : HasDerivAt (a.A θ) (a.b θ v) v := by
  have hA : HasDerivAt (fun u => a.A₀ (θ,u)) (fderiv ℝ a.A₀ (θ,v) (0, 1)) v :=
    (a.smoothA₀.differentiable_one (θ,v)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v θ).prodMk (hasDerivAt_id' v))
  have hc : Continuous (fun u => fderiv ℝ a.B₀ (θ,u) (1, 0)) :=
    ((a.smoothB₀.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  unfold A b
  simp_rw [a.fderivF_angular]
  exact hA.sub (angularPrimitive_hasDerivAt hc v)

theorem b_ne_zero (θ v : ℝ) (hv : |v| < s.width) : a.b θ v ≠ 0 :=
  a.nonzero (θ,v) hv

theorem gaugeAt (p : Param) (hp : |p.2| < s.width) :
    RadialGaugeAt r.α (r.e ∘ s.chart false) a.A a.F p := by
  refine ⟨a.chart p hp, a.smoothF.differentiable_one p, ?_⟩
  rintro ⟨x, y⟩
  rw [a.pullback p hp]
  have hw : ((x,y) : Param) = x • ((1,0) : Param) + y • ((0,1) : Param) := by
    ext <;> simp
  have hf := a.fderivF_radial p.1 p.2
  change fderiv ℝ a.F p (0,1) = a.B₀ p at hf
  change a.A₀ p * x + a.B₀ p * y =
    (a.A₀ p - fderiv ℝ a.F p (1,0)) * x + fderiv ℝ a.F p (x,y)
  rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf]
  ring

/-- The radial gauge determined by the original section coefficients. -/
def gauge : Gauge r where
  F := a.F
  A := a.A
  b := a.b
  per := a.perF
  contF := a.contF
  contA := a.contA
  contb := a.contb
  radial := fun θ v _ => a.radial θ v
  nonzero := a.b_ne_zero
  gauge := a.gaugeAt

section Transversality

variable {α : E → E →L[ℝ] ℝ} {R : E} {χ : Param → E} {p : Param}
  {T : Submodule ℝ E}

theorem TransverseAt.independent (h : TransverseAt α R χ p T) {w : Param} {c : ℝ}
    (he : fderiv ℝ χ p w = c • R) : w = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hn
    exact h.transverse ⟨c⁻¹ • w, by rw [map_smul, he, inv_smul_smul₀ hn]⟩
  rw [hc, zero_smul] at he
  exact ⟨h.immersion (he.trans (map_zero _).symm), hc⟩

/-- Every energy tangent is the sum of a section tangent and a Reeb vector. -/
theorem TransverseAt.decompose (h : TransverseAt α R χ p T) (x : E) (hx : x ∈ T) :
    ∃ (w : Param) (c : ℝ), fderiv ℝ χ p w + c • R = x := by
  let i : Param × ℝ →ₗ[ℝ] E :=
    (fderiv ℝ χ p).toLinearMap.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight R)
  let j : Param × ℝ →ₗ[ℝ] T := i.codRestrict T fun z =>
    T.add_mem (h.tangent z.1) (T.smul_mem z.2 h.reeb)
  have hi : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, c⟩ hz
    have he : fderiv ℝ χ p w + c • R = 0 := congrArg Subtype.val hz
    have hw : fderiv ℝ χ p w = (-c) • R := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left he
    obtain ⟨hw₀, hc₀⟩ := h.independent hw
    exact Prod.ext hw₀ (neg_eq_zero.mp hc₀)
  have hd : Module.finrank ℝ (Param × ℝ) = Module.finrank ℝ T := by
    rw [h.dim, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  let _ : FiniteDimensional ℝ T := Module.finite_of_finrank_pos (by rw [h.dim]; norm_num)
  obtain ⟨⟨w,c⟩, he⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi ⟨x,hx⟩
  exact ⟨w, c, congrArg Subtype.val he⟩

/-- If the two coordinate tangents paired to zero, the radial tangent
would lie in the Reeb line. -/
theorem TransverseAt.pairing_ne (h : TransverseAt α R χ p T) :
    fderiv ℝ α (χ p) (fderiv ℝ χ p (0,1)) (fderiv ℝ χ p (1,0)) ≠
    fderiv ℝ α (χ p) (fderiv ℝ χ p (1,0)) (fderiv ℝ χ p (0,1)) := by
  intro he
  have hr := (h.kernel R h.reeb).mpr ⟨1, (one_smul ℝ R).symm⟩ _ (h.tangent (0,1))
  have hk : ∀ y ∈ T, fderiv ℝ α (χ p) (fderiv ℝ χ p (0,1)) y =
      fderiv ℝ α (χ p) y (fderiv ℝ χ p (0,1)) := by
    intro y hy
    obtain ⟨⟨u,v⟩, c, rfl⟩ := h.decompose y hy
    have hw : ((u,v) : Param) = u • ((1,0) : Param) + v • ((0,1) : Param) := by
      ext <;> simp
    rw [hw]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, he, hr]
  obtain ⟨c,hc⟩ := (h.kernel _ (h.tangent (0,1))).mp hk
  have hz := (h.independent hc).1
  simp at hz

/-- The signed coefficient on the strip is the evaluation of the ambient
exterior derivative on the radial and angular tangents, in that order. -/
theorem density_eq {A₀ B₀ : Param → ℝ} {δ : ℝ}
    (hχ : ContDiffAt ℝ 2 χ p) (hα : DifferentiableAt ℝ α (χ p)) (hp : |p.2| < δ)
    (hpull : ∀ q : Param, |q.2| < δ → ∀ w : Param,
      α (χ q) (fderiv ℝ χ q w) = A₀ q * w.1 + B₀ q * w.2) :
    fderiv ℝ A₀ p (0,1) - fderiv ℝ B₀ p (1,0) =
      fderiv ℝ α (χ p) (fderiv ℝ χ p (0,1)) (fderiv ℝ χ p (1,0)) -
      fderiv ℝ α (χ p) (fderiv ℝ χ p (1,0)) (fderiv ℝ χ p (0,1)) := by
  have hs : ∀ᶠ q : Param in 𝓝 p, |q.2| < δ :=
    (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp
  have hA : A₀ =ᶠ[𝓝 p] cylinderCoeff α χ (1,0) := by
    filter_upwards [hs] with q hq
    simpa [cylinderCoeff] using (hpull q hq (1,0)).symm
  have hB : B₀ =ᶠ[𝓝 p] cylinderCoeff α χ (0,1) := by
    filter_upwards [hs] with q hq
    simpa [cylinderCoeff] using (hpull q hq (0,1)).symm
  rw [hA.fderiv_eq, hB.fderiv_eq, cylinderCoeff_fderiv hχ hα, cylinderCoeff_fderiv hχ hα,
    hχ.isSymmSndFDerivAt (by simp) (0,1) (1,0), add_sub_add_left_eq_sub]

/-- A transverse chart supplies nonvanishing from the tangent-space
kernel condition. The chart needs two derivatives only on the strip. -/
def ofTransverse (r : ReebModel s E) (A₀ B₀ : Param → ℝ)
    (hA : ContDiff ℝ 1 A₀) (hB : ContDiff ℝ 1 B₀)
    (hperA : ∀ v, Function.Periodic (fun θ => A₀ (θ,v)) (2 * π))
    (hperB : ∀ v, Function.Periodic (fun θ => B₀ (θ,v)) (2 * π))
    (hχ : ∀ p : Param, |p.2| < s.width → ContDiffAt ℝ 2 (r.e ∘ s.chart false) p)
    (hpull : ∀ p : Param, |p.2| < s.width → ∀ w : Param,
      r.α ((r.e ∘ s.chart false) p) (fderiv ℝ (r.e ∘ s.chart false) p w) =
        A₀ p * w.1 + B₀ p * w.2)
    (ht : ∀ p : Param, |p.2| < s.width → ∃ T : Submodule ℝ E,
      TransverseAt r.α (r.R ((r.e ∘ s.chart false) p)) (r.e ∘ s.chart false) p T) :
    SectionForm r where
  A₀ := A₀
  B₀ := B₀
  smoothA₀ := hA
  smoothB₀ := hB
  perA₀ := hperA
  perB₀ := hperB
  chart := fun p hp => (hχ p hp).differentiableAt (by norm_num)
  pullback := hpull
  nonzero := by
    intro p hp
    obtain ⟨T,hT⟩ := ht p hp
    rw [density_eq (hχ p hp) (r.smooth _) hp hpull]
    exact sub_ne_zero.mpr hT.pairing_ne

end Transversality
end SectionForm
end Sections
end Neck
