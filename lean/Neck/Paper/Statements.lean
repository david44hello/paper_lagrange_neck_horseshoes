-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Defs
public import Neck.Proofs.Dynamics

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

/-- Theorem 1.1 on a common compact metric model. Assume the joint
range above the neck, saddle and chamber geometry, local section and
contact data, identification of the inward branches in a physical chart,
the regularized transverse orbits and return-map horseshoe in the
noncoincident case, and symmetric examples with local exit data.
The two coincidence sets form the exception. Outside it in the band,
each chamber has transverse collision-free homoclinics. The compact
invariant sets may meet the boundary periodic orbit. -/
theorem theorem_1_1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {N : Param → Set Phase} {C : Param → Side → Set Phase}
    {G : Set Param} {W : Side → Param → Bool → Set X}
    {r : Side → Param → Flow ℝ X}
    (hr : AboveNeck G) (hd : NeckData (model N C) G W r)
    (ha : NoncoincidentDynamics (model N C) G W r)
    (hs : Examples (model N C) G) :
    ∃ U Z, Band (fun m => upperLevel m - lowerLevel m) U ∧
      (∀ p ∈ U, NeckLevels p.1 (lowerLevel p.1) (upperLevel p.1) ∧
        (model N C).Geometry p ∧ IsNeck p (N p) ∧
        Chambers p.1 (lowerLevel p.1 + p.2) (N p) (C p .a) (C p .b)) ∧
      Exceptional U Z ∧
      (∀ i, LocalZero U (exceptional U (W i)) ∧ ∃ p ∈ U, p ∉ exceptional U (W i)) ∧
      (∀ p ∈ U, p ∈ Z ↔ ∃ i, W i p false = W i p true) ∧
      ∀ p ∈ U \ Z, ∀ i, W i p false ≠ W i p true ∧
        Chaos p.1 (lowerLevel p.1 + p.2) (N p) (C p i) := by
  exact collision_free hr hd ha hs

/-- Lemma 3.1 near a reference parameter with no transverse connection.
The noncoincidence alternative is used only at that parameter. For the
local section and reversible passage data, the single analytic equation
recognizes both absence and coincidence nearby. Middle segments may
pass through collisions or the other chamber. -/
theorem lemma_3_1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {W : Param → Bool → Set X} {p : Param} {s : Param → Sections X}
    {c : Sections.Clocks s} {V : Set Param}
    (h : Patch W p s c V) (h0 : ¬ (s p).Crossing)
    (halt : W p false ≠ W p true → (s p).Crossing)
    (hm : ∀ᶠ q in 𝓝 p, Nonempty (Sections.Passage (s q))) :
    ∃ A : Set Param, IsOpen A ∧ p ∈ A ∧ A ⊆ V ∧
      ∃ B : Param → ℝ, AnalyticOnNhd ℝ B A ∧
        ∀ q ∈ A, (¬ (s q).Crossing ↔ B q = 0) ∧ (W q false = W q true ↔ B q = 0) := by
  exact h.local_test h0 halt hm

/-- Section 3.2. For the same inward branch at both ends, take
radial collars, disjoint circles with the arrival circle outside the
departure collar, contact data, analytic hit charts and the stated
chamber boundary condition. One orbit staying in the chamber gives
compact positive flights and an analytic circle diffeomorphism. -/
theorem whole_circle {X : Type*} [MetricSpace X] {s : Sections X} {B W : Set X}
    (a : s.CircleData W) (h : s.InteriorGeometry B)
    (hm : ∃ y ∈ W, ∀ t, s.flow t y ∈ B) :
    ∃ (T : ℝ → ℝ) (A : ℝ ≃o ℝ), Continuous T ∧ Function.Periodic T (2 * Real.pi) ∧
      (∃ M, ∀ x, |T x| ≤ M) ∧
      (∀ x, s.flow (T x) (s.depart x) = s.arrive (A x)) ∧
      (∀ x, A (x + 2 * Real.pi) = A x + 2 * Real.pi) ∧
      (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧ (∀ x, AnalyticAt ℝ A.symm x) ∧
      (∀ x, 0 < T x) ∧ (∀ x, ∀ u ∈ Icc 0 (T x), s.flow u (s.depart x) ∈ B) ∧
      IsCompact (s.flightSegments T) ∧ s.flightSegments T ⊆ B := by
  exact Sections.confined_circle a.travel a.charts.analyticTerminal a.coincide ⟨h,a.one_hit hm⟩

/-- Section 3.3. At a fixed point with diagonal hyperbolic derivative
of an analytic return family, take a sufficiently small orbit bound.
Assume the analytic chart has a base point with a small contracting
coordinate, forward iterates within the bound and a transverse radial
derivative in the stated cone. The bounded-orbit test cuts out an
analytic graph nearby. -/
theorem stable_trace {T : Param → Param → Param} {p : Param} {a ν : ℝ}
    (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ > 0, ∀ ⦃Q : Sheet.Box → Param⦄ ⦃θ₀ v₀ : ℝ⦄,
      AnalyticAt ℝ Q ((p, θ₀), v₀) → |(Q ((p, θ₀), v₀)).1| < δ →
      (∀ n : ℕ, ‖(T p)^[n] (Q ((p, θ₀), v₀))‖ ≤ ε) →
      |deriv (fun v => (Q ((p, θ₀), v)).1) v₀| < |deriv (fun v => (Q ((p, θ₀), v)).2) v₀| →
      ∃ g, Sheet.Trace (fun z => ∀ n : ℕ, ‖(T z.1.1)^[n] (Q z)‖ ≤ ε) ((p, θ₀), v₀) g := by
  exact Sheet.exists_stable_trace_of_cone ha hν hT h0 hd

/-- Section 3.3. For an analytic return family at a fixed point with
invertible diagonal hyperbolic derivative, the backward orbit test
gives an analytic unstable graph with the two axes exchanged. -/
theorem unstable_graph {T : Param → Param → Param} {p : Param} {a ν : ℝ}
    (ha₀ : a ≠ 0) (ha : |a| < 1) (hν : 1 < |ν|)
    (hT : AnalyticAt ℝ (Function.uncurry T) (p, 0)) (h0 : T p 0 = 0)
    (hd : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)) :
    ∃ ψ : Param × ℝ → ℝ, AnalyticAt ℝ ψ (p, 0) ∧ ψ (p, 0) = 0 ∧
      HasDerivAt (fun t => ψ (p, t)) 0 0 ∧
      ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∃ δ > 0,
        Sheet.Domain (fun q z => Sheet.Backward T ε q z.swap) p ψ δ := by
  exact Sheet.exists_unstable ha₀ ha hν hT h0 hd

/-- Section 3.3. For analytic angle and radius on the real line, assume
both signs of the radius and analytic phase coefficients near zero with
positive logarithmic coefficient at zero. There are transverse phase
crossings at arbitrarily small positive radius. -/
theorem returning_arc {A D g h : ℝ → ℝ}
    (hA : AnalyticOnNhd ℝ A univ)
    (hD : AnalyticOnNhd ℝ D univ) (hpos : ∃ t, 0 < D t) (hneg : ∃ t, D t < 0)
    (hg : AnalyticAt ℝ g 0) (hh : AnalyticAt ℝ h 0) (hh0 : 0 < h 0) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < D t ∧ D t < ε ∧
      (∃ n : ℤ, spiralPhase A D g h t = 2 * Real.pi * n) ∧
      deriv (spiralPhase A D g h) t ≠ 0 ∧ deriv D t ≠ 0 := by
  exact exists_spiral_crossing hA hD hpos hneg hg hh hh0

/-- Section 4. A subset of a connected open band that misses at least
one point and is locally an analytic zero set has zero area and empty
interior, with only locally finitely many exceptional masses. -/
theorem fixed_masses {gap : ℝ → ℝ} {U Z : Set Param}
    (hb : Band gap U) (hs : Z ⊆ U) (hz : LocalZero U Z) (hp : ∃ p ∈ U, p ∉ Z) :
    interior Z = ∅ ∧ volume Z = 0 ∧ ThinFibers U Z := by
  exact thin_of_localZero hb hs hz hp

/-- Section 4. On a compact metric suspension with continuous positive
first return time, assume that a positive iterate of the return map on
a compact subsystem factors onto the full binary shift. A second flow
obtained by integrating a continuous positive speed has positive
time-one entropy. -/
theorem physical_entropy {X : Type*} [MetricSpace X] [CompactSpace X]
    {φ ψ : Flow ℝ X} (h : FullShiftRoof φ) (ht : SmoothClock φ ψ) :
    0 < Dynamics.coverEntropy (ψ 1) univ := by
  exact entropy_of_roof h ht

end Neck
