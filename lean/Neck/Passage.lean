-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Wedge
public import Neck.Spiral
public import Neck.Action

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X] {s : Sections X}

/-- Parametrization of a transported circle in the incoming annulus.
The horizontal coordinate labels the endpoint, not the departure point. -/
structure Transport (s : Sections X) (d : ℝ → ℝ) where
  source : ℝ → ℝ
  time : ℝ → ℝ
  source_cont : Continuous source
  time_cont : Continuous time
  inv : ℝ → ℝ
  inv_cont : Continuous inv
  right_inv : Function.RightInverse inv source
  analytic : AnalyticOnNhd ℝ d univ
  periodic : Function.Periodic d (2 * π)
  graph : ∀ θ, s.flow (time θ) (s.depart (source θ)) = s.chart false (θ, d θ)
  in_strip : ∀ θ, |d θ| < s.width
  degree : ∀ θ, source (θ + 2 * π) = source θ + 2 * π
  time_period : Function.Periodic time (2 * π)
  source_analytic : AnalyticOnNhd ℝ source univ

variable {d : ℝ → ℝ}

theorem full_of_zero (m : Passage s) (c : Transport s d)
    (hz : ∀ θ ∈ Icc 0 (2 * π), d θ = 0) : s.Full := by
  refine ⟨c.time ∘ c.inv, c.time_cont.comp c.inv_cont, fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := c.periodic.exists_mem_Ico two_pi_pos (c.inv x) 0
  have hzero : d (c.inv x) = 0 := by
    rw [he]
    exact hz _ (Ico_subset_Icc_self (by simpa using hy))
  have h := c.graph (c.inv x)
  rw [c.right_inv x, hzero, m.incoming] at h
  exact ⟨c.inv x, h.symm⟩

def turn (d : ℝ → ℝ) (t : ℝ) : Param := (t,d t)

def Passage.angle (m : Passage s) (d : ℝ → ℝ) (t : ℝ) := (m.normal (turn d t)).1
def Passage.rad (m : Passage s) (d : ℝ → ℝ) (t : ℝ) := (m.normal (turn d t)).2

theorem analytic_turn (c : s.Transport d) (t : ℝ) : AnalyticAt ℝ (turn d) t :=
  analyticAt_id.prod (c.analytic t (mem_univ t))

theorem normal_turn (m : Passage s) (c : s.Transport d) (t : ℝ) :
    AnalyticAt ℝ (m.normal ∘ turn d) t :=
  (m.normal_an _ (c.in_strip t)).comp (analytic_turn c t)

/-- The angular lift of the returning image, translated by an integer turn. -/
def twistArc (m : Passage s) (d : ℝ → ℝ) (n : ℤ) (t : ℝ) : Param :=
  (spiralPhase (m.angle d) (m.rad d) m.g m.h t - m.angle d t - 2 * π * n, m.rad d t)

def reversedArc (m : Passage s) (d : ℝ → ℝ) (t : ℝ) : Param := (-m.angle d t, m.rad d t)

theorem traces_of_return (m : Passage s) (c : Transport s d) (hd : Continuous s.depart)
    {a : ℝ} (ha : m.rad d a ∈ Ioo 0 m.cut) (n : ℤ) :
    s.OutTrace true (m.out ∘ twistArc m d n) a ∧ s.InTrace true (m.out ∘ reversedArc m d) a := by
  have hc := (analytic_turn c a).continuousAt
  have hr : ContinuousAt (m.rad d) a := (normal_turn m c a).continuousAt.snd
  have he := hr.eventually (isOpen_Ioo.mem_nhds ha)
  have hu := hd.comp c.source_cont
  constructor
  · refine ⟨c.source, fun t => m.delay (turn d t) + c.time t, c.source_cont.continuousAt,
      ((m.delay_cont _ (c.in_strip a) ha).comp hc).add c.time_cont.continuousAt, ?_⟩
    filter_upwards [he] with t ht
    refine ⟨m.image (twistArc m d n t) ht, ?_⟩
    rw [s.flow.map_add, c.graph]
    erw [m.twist (turn d t) (c.in_strip t) ht]
    have eq : spiralPhase (m.angle d) (m.rad d) m.g m.h t - m.angle d t - 2 * π * n =
        m.angle d t + m.g (m.rad d t) - m.h (m.rad d t) * log (m.rad d t) + (-n) • (2 * π) := by
      simp only [spiralPhase, zsmul_eq_mul, Int.cast_neg]
      ring
    simp only [Function.comp_apply, twistArc, eq]
    exact ((m.periodic _).zsmul (-n)) _
  · refine ⟨fun t => s.flow (m.align (c.source t)) (m.reverse (s.depart (c.source t))),
      fun t => m.slide (turn d t) + m.backwards (c.time t, s.depart (c.source t)) -
        m.align (c.source t), ?_, ?_, ?_⟩
    · exact (s.flow.cont'.comp ((m.align_cont.comp c.source_cont).prodMk
        (m.reverse_cont.comp hu))).continuousAt
    · exact (((m.slide_cont _ (c.in_strip a) ha).comp hc).add
        (m.back_cont.comp (c.time_cont.prodMk hu)).continuousAt).sub
        (m.align_cont.comp c.source_cont).continuousAt
    filter_upwards [he] with t ht
    refine ⟨m.image (reversedArc m d t) ht, m.swaps _, ?_⟩
    rw [← s.flow.map_add, sub_add_cancel, s.flow.map_add, ← m.conjugate, c.graph]
    exact (m.rev (turn d t) (c.in_strip t) ht).symm

theorem crossing_of_phase (m : Passage s) (c : Transport s d) (hd : Continuous s.depart)
    {a : ℝ} {n : ℤ} (ha : m.rad d a ∈ Ioo 0 m.cut)
    (he : spiralPhase (m.angle d) (m.rad d) m.g m.h a = 2 * π * n)
    (hp : deriv (spiralPhase (m.angle d) (m.rad d) m.g m.h) a ≠ 0)
    (hr : deriv (m.rad d) a ≠ 0) : s.Crossing := by
  obtain ⟨hu, hs⟩ := traces_of_return m c hd ha n
  have hφ := differentiableAt_of_deriv_ne_zero hp
  have hD := differentiableAt_of_deriv_ne_zero hr
  have hA : DifferentiableAt ℝ (m.angle d) a := (normal_turn m c a).differentiableAt.fst
  have hu' := (hφ.hasDerivAt.sub hA.hasDerivAt).sub_const (2 * π * n)
  have hs' := hA.hasDerivAt.neg
  have heq : twistArc m d n a = reversedArc m d a :=
    Prod.ext (by simp only [twistArc, reversedArc, he]; ring) rfl
  have hx : DifferentiableAt ℝ (twistArc m d n) a := hu'.differentiableAt.prodMk hD
  have hy : DifferentiableAt ℝ (reversedArc m d) a := hs'.differentiableAt.prodMk hD
  obtain ⟨hdx, hinj⟩ := m.diffeo (twistArc m d n a) ha
  refine ⟨true, _, _, a, hu, hs, congrArg m.out heq, hdx.comp a hx,
    (m.diffeo (reversedArc m d a) ha).1.comp a hy,
    Wedge.comp_ne_zero heq hx hy hdx hinj ?_⟩
  unfold Wedge twistArc reversedArc
  dsimp only
  have hd1 : deriv (fun t => spiralPhase (m.angle d) (m.rad d) m.g m.h t -
      m.angle d t - 2 * π * n) a =
      deriv (spiralPhase (m.angle d) (m.rad d) m.g m.h) a - deriv (m.angle d) a := hu'.deriv
  have hd2 : deriv (fun t => -m.angle d t) a = -deriv (m.angle d) a := hs'.deriv
  rw [hd1, hd2]
  convert mul_ne_zero hp hr using 1
  ring

theorem crossing_of_signs (m : Passage s) (c : Transport s d) (hd : Continuous s.depart)
    (hp : ∃ t, 0 < d t) (hn : ∃ t, d t < 0) : s.Crossing := by
  have hA : AnalyticOnNhd ℝ (m.angle d) univ :=
    fun t _ => analyticAt_fst.comp (normal_turn m c t)
  have hD : AnalyticOnNhd ℝ (m.rad d) univ :=
    fun t _ => analyticAt_snd.comp (normal_turn m c t)
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hn
  obtain ⟨a, h₁, h₂, ⟨n, he⟩, hφ, hD'⟩ :=
    exists_spiral_crossing hA hD ⟨x, m.pos (turn d x) (c.in_strip x) hx⟩
      ⟨y, m.neg (turn d y) (c.in_strip y) hy⟩ m.g_analytic m.h_analytic m.h_pos _ m.cut_pos
  exact crossing_of_phase m c hd ⟨h₁, h₂⟩ he hφ hD'

theorem no_crossing_iff_zero (m : Passage s) (c : Transport s d) (hd : Continuous s.depart)
    (ht : s.StableTangent) {D : C(Icc (0 : ℝ) (2 * π), ℝ)}
    (he : ∀ θ, D θ = d θ) {b : ℝ → ℝ → ℝ}
    (hb : Continuous (Function.uncurry b))
    (hb₀ : ∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIcc 0 (d θ), b θ v ≠ 0)
    (ha : (∫ θ in 0..2 * π, ∫ v in 0..d θ, b θ v) = 0) :
    ¬ s.Crossing ↔ discrepancyB D = 0 := by
  constructor
  · intro hx
    by_contra h
    obtain ⟨⟨x, _, h₁⟩, y, _, h₂⟩ := discrepancy_both_signs_of_B_pos he hb hb₀ ha
      (lt_of_le_of_ne (discrepancyB_nonneg D) (Ne.symm h))
    exact hx (crossing_of_signs m c hd ⟨x, h₁⟩ ⟨y, h₂⟩)
  · intro h
    exact s.full_no_crossing hd ht
      (full_of_zero m c ((discrepancyB_eq_zero_iff_of_agree he).mp h))

end Sections
end Neck
