-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.AddConstMap.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.Dynamics.TopologicalEntropy.Semiconj
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.DerivedSet

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

/-! # Parameters and physical orbits -/

abbrev Param := ℝ × ℝ

def fiber (U : Set Param) (m : ℝ) : Set ℝ := {s | (m, s) ∈ U}

def LocalZero (U Z : Set Param) : Prop :=
  ∀ p ∈ U, ∃ V : Set Param, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
    ∃ f : Param → ℝ, AnalyticOnNhd ℝ f V ∧ ∀ q ∈ V, (q ∈ Z ↔ f q = 0)

def Band (gap : ℝ → ℝ) (U : Set Param) : Prop :=
  IsOpen U ∧ IsConnected U ∧ (∀ p ∈ U, p.1 ∈ Ioo (0 : ℝ) 1) ∧
  ∀ m ∈ Ioo (0 : ℝ) 1, ∃ h : ℝ, 0 < h ∧ h ≤ gap m ∧ fiber U m = Ioo 0 h

def ThinFibers (U Z : Set Param) : Prop :=
  ∃ E : Set ℝ, E ⊆ Ioo (0 : ℝ) 1 ∧
    (∀ m ∈ Ioo (0 : ℝ) 1, ∃ V ∈ 𝓝 m, (V ∩ E).Finite) ∧
    ∀ m ∈ Ioo (0 : ℝ) 1, m ∉ E → ∀ s ∈ fiber U m, ¬ AccPt s (𝓟 (fiber Z m))

/-! Physical time and the Hamiltonian convention of (1.1).
Positions and momenta occur in that order. -/

abbrev Phase := (ℝ × ℝ) × (ℝ × ℝ)

inductive Side where
  | a | b
  deriving DecidableEq

def radius (c : ℝ) (q : ℝ × ℝ) : ℝ := Real.sqrt ((q.1 - c)^2 + q.2^2)

def Regular (m : ℝ) (x : Phase) : Prop :=
  0 < radius (-m) x.1 ∧ 0 < radius (1-m) x.1

def H (m : ℝ) (x : Phase) : ℝ :=
  (x.2.1^2 + x.2.2^2) / 2 + x.1.2 * x.2.1 - x.1.1 * x.2.2 -
    (1-m) / radius (-m) x.1 - m / radius (1-m) x.1

def field (m : ℝ) (x : Phase) : Phase :=
  let a := (1-m) / (radius (-m) x.1)^3
  let b := m / (radius (1-m) x.1)^3
  ((x.2.1 + x.1.2, x.2.2 - x.1.1),
   (x.2.2 - a * (x.1.1 + m) - b * (x.1.1 - (1-m)), -x.2.1 - (a+b) * x.1.2))

def Critical (m E : ℝ) : Prop := ∃ x, Regular m x ∧ field m x = 0 ∧ H m x = E

def NeckLevels (m E₁ E₂ : ℝ) : Prop :=
  (∃ x, Regular m x ∧ field m x = 0 ∧ x.1.2 = 0 ∧ x.1.1 ∈ Ioo (-m) (1-m) ∧
    H m x = E₁) ∧ E₁ < E₂ ∧ Critical m E₂ ∧ ∀ e, Critical m e → E₁ < e → E₂ ≤ e

def SolvesAt (m E : ℝ) (γ : ℝ → Phase) (t : ℝ) : Prop :=
  Regular m (γ t) ∧ H m (γ t) = E ∧ HasDerivAt γ (field m (γ t)) t

def Solution (m E : ℝ) (γ : ℝ → Phase) : Prop := ∀ t, SolvesAt m E γ t

def PeriodicOrbit (m E : ℝ) (P : Set Phase) : Prop :=
  ∃ γ, Solution m E γ ∧ range γ = P ∧ (∃ t > 0, Function.Periodic γ t) ∧
    ∃ t, γ t ≠ γ 0

/-- A varying initial point on a local stable or unstable sheet. Uniform
approach along the local arc keeps the variation on the intrinsic sheet.
Only the indicated half-orbits of the varying points are required. -/
def HalfFamily (m E : ℝ) (P : Set Phase) (future : Bool) (F : ℝ → ℝ → Phase) : Prop :=
  ∃ δ > 0, (∀ u ∈ Ioo (-δ) δ, ∀ t, (if future then 0 ≤ t else t ≤ 0) →
      SolvesAt m E (F u) t) ∧
      ∀ ε > 0, ∀ᶠ t in (if future then atTop else atBot), ∀ u ∈ Ioo (-δ) δ, Metric.infDist (F u t) P < ε

def TailVariation (m E : ℝ) (P : Set Phase) (future : Bool) (x v : Phase) : Prop :=
  ∃ F : ℝ → ℝ → Phase, F 0 0 = x ∧ HasDerivAt (fun u => F u 0) v 0 ∧
    HalfFamily m E P future F

/-- A homoclinic orbit is counted as a geometric curve. The two sheet
variations and the velocity span three independent directions in the level. -/
def Homoclinic (m E : ℝ) (P chamber orbit : Set Phase) : Prop :=
  ∃ γ, Solution m E γ ∧ range γ = orbit ∧ orbit ⊆ chamber ∧ Disjoint orbit P ∧
    Tendsto (fun t => Metric.infDist (γ t) P) atBot (𝓝 0) ∧
    Tendsto (fun t => Metric.infDist (γ t) P) atTop (𝓝 0) ∧
    ∃ u v, TailVariation m E P false (γ 0) u ∧ TailVariation m E P true (γ 0) v ∧
      LinearIndependent ℝ ![field m (γ 0), u, v]

/-- An invariant compactum, presented by its time-parametrized Hamiltonian flow. -/
def InChamber (m E : ℝ) (P chamber K : Set Phase) (φ : Flow ℝ K) : Prop :=
  IsCompact K ∧ K ⊆ chamber ∪ P ∧ ∀ x : K, Solution m E (fun t => (φ t x).val)

def Chaos (m E : ℝ) (P chamber : Set Phase) : Prop :=
  {orbit | Homoclinic m E P chamber orbit}.Infinite ∧
    ∃ (K : Set Phase) (φ : Flow ℝ K), InChamber m E P chamber K φ ∧
      0 < Dynamics.coverEntropy (φ 1) univ

/-- The distinguished orbit and the interiors of the two chambers are
parameters of the external foliation theorem. Labels stay fixed at equal mass. -/
structure Problem where
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  neck : Param → Set Phase
  room : Param → Side → Set Phase

def Problem.gap (P : Problem) (m : ℝ) := P.upper m - P.lower m

def Problem.energy (P : Problem) (p : Param) := P.lower p.1 + p.2

def Problem.Geometry (P : Problem) (p : Param) : Prop :=
  PeriodicOrbit p.1 (P.energy p) (P.neck p) ∧ Disjoint (P.room p .a) (P.room p .b) ∧
    ∀ i, P.neck p ⊆ frontier (P.room p i) ∧ Disjoint (P.neck p) (P.room p i)

/-- The exceptional set is closed only in the band. -/
def Exceptional (U Z : Set Param) : Prop :=
  Z ⊂ U ∧ IsOpen (U \ Z) ∧ LocalZero U Z ∧ U ⊆ closure (U \ Z) ∧
    volume Z = 0 ∧ ThinFibers U Z

abbrev SphereCoord := ℝ × ℝ × ℝ

def positionA (m : ℝ) : ℝ × ℝ := (-m,0)

def positionB (m : ℝ) : ℝ × ℝ := (1-m,0)

/-- Close up the two punctures in configuration space only when
specifying the component. Actual trajectories always satisfy Regular. -/
def hill (m E : ℝ) : Set (ℝ × ℝ) :=
  connectedComponentIn
    ({q | ∃ p, Regular m (q,p) ∧ H m (q,p) = E} ∪ {positionA m,positionB m}) (positionA m)

def levelOverHill (m E : ℝ) : Set Phase :=
  {x | Regular m x ∧ H m x = E ∧ x.1 ∈ hill m E}

/-- A continuous injection of a sphere separates the level over the
bounded Hill component into two connected open pieces. The periodic
orbit is the equator. The primaries in the closures of the projected
positions determine the labels. The frontier conditions are in Geometry. -/
def Chambers (m E : ℝ) (P A B : Set Phase) : Prop :=
  Bornology.IsBounded (hill m E) ∧
  positionA m ∈ closure (Prod.fst '' A) ∧ positionB m ∉ closure (Prod.fst '' A) ∧
  positionB m ∈ closure (Prod.fst '' B) ∧ positionA m ∉ closure (Prod.fst '' B) ∧
  ∃ f : SphereCoord → Phase,
    let D := Metric.sphere (0 : SphereCoord) 1
    let S := f '' D
    ContinuousOn f D ∧ InjOn f D ∧ P = f '' {x ∈ D | x.1 = 0} ∧
      S ⊆ levelOverHill m E ∧ levelOverHill m E \ S = A ∪ B ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      Disjoint (closure A) B ∧ Disjoint A (closure B)

/-! ## Canonical energies and symmetries -/

/-! The critical levels of the rotating Hamiltonian. Measure distance `r` from
the right primary, in direction `s = -1` for the inner point and `s = 1` for
the right outer point. Reflection gives the remaining collinear point. -/

namespace Collinear

/-- Component of the force in the chosen direction at rest. -/
def force (s m r : ℝ) : ℝ :=
  r + s * (1 - m) - s * (1 - m) / (1 + s * r)^2 - m / r^2

open Classical in
/-- Distance from the right primary to the equilibrium on the given branch. -/
def distance (s m : ℝ) : ℝ :=
  if h : ∃ t ∈ Ioo (0 : ℝ) 1, force s m t = 0 then h.choose else 0

/-- Phase point at rest on the horizontal axis in rotating coordinates. -/
def axis (x : ℝ) : Phase := ((x, 0), (0, x))

/-- Hamiltonian restricted to points at rest along the ray. -/
def potential (s m r : ℝ) : ℝ :=
  -(1 - m + s * r)^2 / 2 - (1 - m) / (1 + s * r) - m / r

/-- Canonical collinear phase point for either direction. -/
def point (s m : ℝ) := axis (1 - m + s * distance s m)

/-- Energy at the canonical point. -/
def level (s m : ℝ) := potential s m (distance s m)

end Collinear

/-- Energy of the interior collinear equilibrium. -/
def lowerLevel (m : ℝ) := Collinear.level (-1) m

/-- The lesser of the two exterior collinear energies. -/
def upperLevel (m : ℝ) := min (Collinear.level 1 m) (Collinear.level 1 (1 - m))

/-- The reversing involution for the original Hamiltonian. -/
def timeReversal : Phase →L[ℝ] Phase where
  toFun x := ((x.1.1, -x.1.2), (-x.2.1, x.2.2))
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp
  cont := by fun_prop

/-- Local uniqueness selects the neck orbit in a small isolating
neighborhood of the inner equilibrium at the specified energy. -/
def IsNeck (p : Param) (N : Set Phase) : Prop :=
  ∃ r > 0, N ⊆ Metric.ball (Collinear.point (-1) p.1) r ∧
    ∀ Q, PeriodicOrbit p.1 (lowerLevel p.1 + p.2) Q →
      Q ⊆ Metric.ball (Collinear.point (-1) p.1) r → Q = N

def excessRange (G : Set Param) : Set Param :=
  {p | (p.1, lowerLevel p.1 + p.2) ∈ G}

/-- The derivative of a scalar coordinate in the physical vector field. -/
def HasFieldDerivAt (m : ℝ) (f : Phase → ℝ) (d : ℝ) (z : Phase) : Prop :=
  DifferentiableAt ℝ f z ∧ fderiv ℝ f z (field m z) = d

/-- Elliptic action in Cartesian center coordinates. -/
def centerAction (u v : ℝ) : ℝ := (u ^ 2 + v ^ 2) / 2

/-- Local saddle-center data. Only the values and first derivatives in the
block matter. The rates may depend on the point, as for a change of clock.
The energy comparison is restricted to the center plane. -/
structure SaddleChart (m : ℝ) (U : Set Phase) where
  x : Phase → ℝ
  y : Phase → ℝ
  u : Phase → ℝ
  v : Phase → ℝ
  inj : InjOn (fun z => ((x z, y z), (u z, v z))) U
  saddle : ∀ z ∈ U, ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
    HasFieldDerivAt m x (a * x z) z ∧ HasFieldDerivAt m y (b * y z) z
  rotation : ∀ z ∈ U, x z = 0 → y z = 0 → ∃ ω : ℝ, ω ≠ 0 ∧
    HasFieldDerivAt m u (-ω * v z) z ∧ HasFieldDerivAt m v (ω * u z) z
  energy : ∀ z ∈ U, x z = 0 → y z = 0 → ∀ w ∈ U, x w = 0 → y w = 0 →
    centerAction (u z) (v z) < centerAction (u w) (v w) → H m z < H m w

/-- A physical periodic orbit in a ball about the inner collinear
equilibrium, covered by an injective saddle-center chart. On its center
plane energy increases strictly with the center action. -/
def SaddleBlock (p : Param) (N : Set Phase) : Prop :=
  PeriodicOrbit p.1 (lowerLevel p.1 + p.2) N ∧
  ∃ r > 0, N ⊆ Metric.ball (Collinear.point (-1) p.1) r ∧
    ∃ U, Metric.ball (Collinear.point (-1) p.1) r ⊆ U ∧ Nonempty (SaddleChart p.1 U)

/-! ## Return times and entropy -/

section

variable {X : Type*} [MetricSpace X]

/-- The first-return arcs from the compact section `S` fill the state space.
On a compact subset `A`, the `k`th iterate of the return map factors onto the
two-sided binary shift. Intermediate returns may also land in `A`. Only the
restriction of the code to `A` matters. -/
def FullShiftRoof (φ : Flow ℝ X) : Prop :=
  ∃ (S A : Set X) (ρ : X → ℝ) (code : X → ℤ → Bool) (k : ℕ),
    IsCompact S ∧ IsCompact A ∧ A ⊆ S ∧ 0 < k ∧
    ContinuousOn ρ S ∧ (∀ x ∈ S, 0 < ρ x) ∧
    (∀ x ∈ S, φ (ρ x) x ∈ S) ∧
    (∀ x ∈ S, ∀ t ∈ Ioo 0 (ρ x), φ t x ∉ S) ∧
    (∀ y : X, ∃ x ∈ S, ∃ t ∈ Icc 0 (ρ x), φ t x = y) ∧
    MapsTo ((fun x => φ (ρ x) x)^[k]) A A ∧
    ContinuousOn code A ∧ SurjOn code A univ ∧
    ∀ x ∈ A, ∀ j : ℤ, code ((fun y => φ (ρ y) y)^[k] x) j = code x (j + 1)

/-- Physical time is the integral of a continuous positive speed along the
regularized orbit. Both flows act on the same state space. -/
def SmoothClock (φ ψ : Flow ℝ X) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
    ∀ x t, ψ (∫ u in (0 : ℝ)..t, f (φ u x)) x = φ t x

end

section

variable {Y : Type*} [MetricSpace Y]

/-- Only the values of the return time on its specified domain will matter. -/
def roofReturn (φ : Flow ℝ Y) (ρ : Y → ℝ) (x : Y) : Y := φ (ρ x) x

/-- A compact horseshoe for an iterate of a return map. The return time is
controlled on a subset `D` of the section `B`. Avoidance is relative to all
of `B`. The intermediate images need not be disjoint or lie in `Λ`. -/
structure ReturnHorseshoe (φ : Flow ℝ Y) where
  B : Set Y
  D : Set Y
  domain_subset : D ⊆ B
  ρ : Y → ℝ
  continuous : ContinuousOn ρ D
  positive : ∀ x ∈ D, 0 < ρ x
  first : ∀ x ∈ D, ∀ t ∈ Ioo 0 (ρ x), φ t x ∉ B
  Λ : Set Y
  compact : IsCompact Λ
  k : ℕ
  stride_pos : 0 < k
  interim : ∀ j : ℕ, j < k → MapsTo ((roofReturn φ ρ)^[j]) Λ D
  onto : (roofReturn φ ρ)^[k] '' Λ = Λ
  code : Λ → ℤ → Bool
  code_continuous : Continuous code
  code_surjective : Function.Surjective code
  shift : ∀ x : Λ, ∀ j : ℤ,
    code ⟨(roofReturn φ ρ)^[k] x.val, mapsTo_iff_image_subset.mpr onto.le x.property⟩ j =
      code x (j + 1)

namespace ReturnHorseshoe

variable {φ : Flow ℝ Y} (h : ReturnHorseshoe φ)

abbrev F : Y → Y := roofReturn φ h.ρ

/-- All intermediate sections in one block of returns. -/
def S : Set Y := ⋃ j < h.k, h.F^[j] '' h.Λ

/-- The closed return arcs, specified before proving compactness or invariance. -/
def K : Set Y := {y | ∃ x ∈ h.S, ∃ t ∈ Icc 0 (h.ρ x), φ t x = y}

end ReturnHorseshoe

end

/-! ## Traces, crossings and local branches -/

/-- A pair of designated circles on one side, an incoming and an outgoing
annulus in lifted coordinates, and the regularized Reeb flow. -/
structure Sections (X : Type*) [MetricSpace X] where
  flow : Flow ℝ X
  depart : ℝ → X
  arrive : ℝ → X
  chart : Bool → Param → X
  width : ℝ

namespace Sections

variable {X : Type*} [MetricSpace X] (s : Sections X)

def Hit (x t : ℝ) : Prop := s.flow t (s.depart x) ∈ range s.arrive

/-- Intrinsic unstable and stable traces in either annulus. The time
parameter in a lift is locally continuous, so a distant visit cannot
supply a tangent at this visit. -/
def OutTrace (j : Bool) (f : ℝ → Param) (a : ℝ) : Prop :=
  ∃ x T : ℝ → ℝ, ContinuousAt x a ∧ ContinuousAt T a ∧
    ∀ᶠ t in 𝓝 a, |(f t).2| < s.width ∧
      s.chart j (f t) = s.flow (T t) (s.depart (x t))

def InTrace (j : Bool) (f : ℝ → Param) (a : ℝ) : Prop :=
  ∃ (y : ℝ → X) (T : ℝ → ℝ), ContinuousAt y a ∧ ContinuousAt T a ∧
    ∀ᶠ t in 𝓝 a, |(f t).2| < s.width ∧ y t ∈ range s.arrive ∧
      s.chart j (f t) = s.flow (T t) (y t)

def Wedge (f g : ℝ → Param) (a : ℝ) : ℝ :=
  deriv (fun t => (f t).1) a * deriv (fun t => (g t).2) a -
  deriv (fun t => (f t).2) a * deriv (fun t => (g t).1) a

/-- Transverse intersection in the annulus, with the two prescribed
tails. The intermediate trajectory is unrestricted. -/
def Crossing : Prop :=
  ∃ j f g a, s.OutTrace j f a ∧ s.InTrace j g a ∧ f a = g a ∧
    DifferentiableAt ℝ f a ∧ DifferentiableAt ℝ g a ∧ Wedge f g a ≠ 0

/-- A forward invariant collar with a continuous positive radius
decreasing strictly under positive time. The designated circle is its
outer level. Subannuli bounded away from zero are compact, and local
flow continuation in both directions holds below the outer level. -/
structure RadialCollar (φ : Flow ℝ X) (boundary : ℝ → X) where
  B : Set X
  r : X → ℝ
  R : ℝ
  radial : ∀ p ∈ B, r p ∈ Ioc 0 R
  cont : ContinuousOn r B
  compact : ∀ a > 0, IsCompact {p ∈ B | a ≤ r p}
  outer : range boundary = {p ∈ B | r p = R}
  invariant : IsForwardInvariant φ B
  shrink : ∀ p ∈ B, ∀ t > 0, r (φ t p) < r p
  local_flow : ∀ p ∈ B, r p < R → ∀ᶠ t in 𝓝 (0 : ℝ), φ t p ∈ B

/-- The external set `W` is characterized by eventual membership in the
chosen local half-cylinder. Use `true` for the stable tail (arrival) and
`false` for the unstable tail (departure). -/
def LocalBranch (s : Sections X) (boundary : ℝ → X) (future : Bool) (W : Set X) : Prop :=
  ∃ c : RadialCollar (if future then s.flow else s.flow.reverse) boundary,
    W = {p | ∀ᶠ t in (if future then atTop else atBot), s.flow t p ∈ c.B}

end Sections

/-- The kernel of projection to the transverse section on an energy
level consists of flow directions. -/
def AlongFlow (m : ℝ) (x : Phase) (π : Phase → Param) : Prop :=
  ∀ w : Phase, fderiv ℝ (H m) x w = 0 → fderiv ℝ π x w = 0 →
    ∃ k : ℝ, w = k • field m x

/-! ## Lifted angles and section visits -/

/-- The logarithmic phase as a function of the angle. -/
def spiralPhase (A D g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * A t + g (D t) - h (D t) * Real.log (D t)

/-! Local charts for individual visits to an annulus. The lifted variables
include the time of the visit. Only points near that lift have to lie on
the same branch, even if other branches accumulate in the annulus. -/

namespace Sections

variable {X : Type*} [MetricSpace X]

/-- The unstable lift records the departure angle and time. -/
def OutVisit (s : Sections X) (j : Bool) (z : Param) (w : Param) : Prop :=
  |z.2| < s.width ∧ s.chart j z = s.flow w.2 (s.depart w.1)

/-- The stable lift records the point on the arrival circle and time. -/
def InVisit (s : Sections X) (j : Bool) (z : Param) (w : X × ℝ) : Prop :=
  |z.2| < s.width ∧ w.1 ∈ range s.arrive ∧ s.chart j z = s.flow w.2 w.1

/-- At each lifted visit, express the annulus and the incoming flow surface
in the same three coordinates. The flow surface is immersed and the annulus
is transverse to the time direction. -/
def StableImmersion (s : Sections X) : Prop :=
  ∀ j (z : Param) (θ t : ℝ), |z.2| < s.width → s.chart j z = s.flow t (s.arrive θ) →
    ∃ e : X → Param × ℝ,
      let A := e ∘ s.chart j
      let B := fun p : Param => e (s.flow p.2 (s.arrive p.1))
      ContDiffAt ℝ 1 A z ∧ ContDiffAt ℝ 1 B (θ, t) ∧
      Function.Injective (fderiv ℝ B (θ, t)) ∧
      (∀ u : Param, ∀ c : ℝ, fderiv ℝ A z u = fderiv ℝ B (θ, t) (0, c) → u = 0 ∧ c = 0)

end Sections

abbrev HitVars := ℝ × ℝ × ℝ

namespace Sections

variable {X : Type*} [MetricSpace X]

/-- Hamiltonian flow and two slots for time conversion. Theorem 1.1
uses only the flow field here. The conversion maps are constructed
from the positive rate when continuing a finite flight. -/
structure Clocks (s : Param → Sections X) where
  ham : Param → Flow ℝ X
  toReeb : Param → ℝ × X → ℝ
  toHam : Param → ℝ × X → ℝ

variable {s : Param → Sections X}

/-- Reeb time accumulates at a positive continuous rate along Hamiltonian orbits.
On departures the rate is jointly C¹ in the angle and Hamiltonian time. -/
def Rate (c : Clocks s) (p : Param) : Prop :=
  ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
    (∀ x t, (s p).flow (∫ u in (0 : ℝ)..t, f (c.ham p u x)) x = c.ham p t x) ∧
    ContDiff ℝ 1 (fun z : Param => f (c.ham p z.2 ((s p).depart z.1)))

end Sections

/-! ## Contact forms and the section hypotheses -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local flow hypotheses at time `t`, starting at `x`, for an initial
variation `v`. The velocity and fixed-time invariance are separate conditions. -/
structure ReebFlightAt (α : E → E →L[ℝ] ℝ) (R : E → E) (Φ : ℝ → E → E)
    (t : ℝ) (x v : E) : Prop where
  differentiable : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)
  velocity : HasDerivAt (fun s ↦ Φ s x) (R (Φ t x)) t
  invariant : α (Φ t x) (fderiv ℝ (Φ t) x v) = α x v
  normalized : α (Φ t x) (R (Φ t x)) = 1

/-- At the chart point there is a nonzero tangent vector in the kernel
of `dα` against both tangent directions. The test uses only the ambient
derivative of the one-form at the image point. -/
def CharacteristicAt (α : E → E →L[ℝ] ℝ) (χ : Param → E) (p : Param) : Prop :=
  ∃ u : Param, fderiv ℝ χ p u ≠ 0 ∧ ∀ v : Param,
    fderiv ℝ α (χ p) (fderiv ℝ χ p u) (fderiv ℝ χ p v) =
    fderiv ℝ α (χ p) (fderiv ℝ χ p v) (fderiv ℝ χ p u)

end

namespace Sections

open Real
variable {X : Type*} [MetricSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cylinder joining two prescribed ambient curves. In ReebModel the two
cylinders share an inner curve and end at the departure and arrival circles. -/
structure OrientedCylinder (α : E → E →L[ℝ] ℝ) (orbit circle : ℝ → E) where
  chart : Param → E
  inner : (fun θ => chart (θ, 0)) = orbit
  outer : (fun θ => chart (θ, 1)) = circle
  seam : ∀ r ∈ Ioo (0:ℝ) 1, chart (2 * π, r) = chart (0, r)
  smooth : ∀ p ∈ Icc (0, 0) (2 * π, 1), ContDiffAt ℝ 2 chart p
  characteristic : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 1, CharacteristicAt α chart p

/-- Smooth contact data in ambient coordinates. The cylinder actions
and the variation of time along a flight are conclusions. -/
structure ReebModel (s : Sections X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : X → E
  embedding : IsEmbedding e
  α : E → E →L[ℝ] ℝ
  R : E → E
  Φ : ℝ → E → E
  orbit : ℝ → E
  period : ℝ
  positive : 0 < period
  parametrized : ∀ θ, HasDerivAt orbit ((period / (2 * π)) • R (orbit θ)) θ
  unit : ∀ θ, α (orbit θ) (R (orbit θ)) = 1
  smooth : Differentiable ℝ α
  extension : ∀ t x, Φ t (e x) = e (s.flow t x)
  invariant : ∀ (t x k : ℝ), ReebFlightAt α R Φ t (e (s.depart x))
    (k • deriv (e ∘ s.depart) x)
  out_smooth : ContDiff ℝ 1 (e ∘ s.depart)
  in_smooth : ContDiff ℝ 1 (e ∘ s.arrive)
  out_per : Function.Periodic s.depart (2 * π)
  in_per : Function.Periodic s.arrive (2 * π)
  out_cyl : OrientedCylinder α orbit (e ∘ s.depart)
  in_cyl : OrientedCylinder α orbit (e ∘ s.arrive)

namespace SectionForm

/-- Pointwise data on the three-dimensional tangent space of the energy level.
The section is immersed and transverse to the Reeb line, which is precisely
the kernel of the restriction of `dα` to this space. -/
structure TransverseAt (α : E → E →L[ℝ] ℝ) (R : E) (χ : Param → E)
    (p : Param) (T : Submodule ℝ E) : Prop where
  dim : Module.finrank ℝ T = 3
  reeb : R ∈ T
  tangent : ∀ w, fderiv ℝ χ p w ∈ T
  immersion : Function.Injective (fderiv ℝ χ p)
  transverse : R ∉ range (fderiv ℝ χ p)
  kernel : ∀ x ∈ T, (∀ y ∈ T,
    fderiv ℝ α (χ p) x y = fderiv ℝ α (χ p) y x) ↔ ∃ c : ℝ, x = c • R

end SectionForm

/-- Ambient contact form and a transverse strip. The angular and
radial coefficients are given smooth extensions from a narrower strip.
Nonvanishing of the area density follows from the Reeb kernel. -/
structure Strip (s : Sections X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  r : ReebModel s E
  A : Param → ℝ
  B : Param → ℝ
  hA : ContDiff ℝ 1 A
  hB : ContDiff ℝ 1 B
  perA : ∀ v, Function.Periodic (fun θ => A (θ,v)) (2 * π)
  perB : ∀ v, Function.Periodic (fun θ => B (θ,v)) (2 * π)
  smooth : ∀ z : Param, |z.2| < s.width → ContDiffAt ℝ 2 (r.e ∘ s.chart false) z
  pull : ∀ z : Param, |z.2| < s.width → ∀ w : Param,
    r.α ((r.e ∘ s.chart false) z) (fderiv ℝ (r.e ∘ s.chart false) z w) =
      A z * w.1 + B z * w.2
  regular : ∀ z : Param, |z.2| < s.width → ∃ T : Submodule ℝ E,
    SectionForm.TransverseAt r.α (r.R ((r.e ∘ s.chart false) z)) (r.e ∘ s.chart false) z T

/-- A flow box at a single lifted arrival. The two variables of each function
are departure angle and Hamiltonian time. The chart meets the arrival circle
at radial coordinate and height zero. Only the angular comparison needs a
choice of lift near `y`. The Reeb clock need only be C¹. -/
structure HitChart (s : Sections X) (x t y : ℝ) where
  τ : ℝ
  reeb : Param → ℝ
  time_eq : reeb (x, τ) = t
  time_smooth : ContDiffAt ℝ 1 reeb (x, τ)
  time_deriv : deriv (fun r => reeb (x, r)) τ ≠ 0
  u : Param → ℝ
  v : Param → ℝ
  w : Param → ℝ
  angle : AnalyticAt ℝ u (x, τ)
  radial : AnalyticAt ℝ v (x, τ)
  height : AnalyticAt ℝ w (x, τ)
  transverse : deriv (fun r => w (x, r)) τ ≠ 0
  rank : Function.Injective (fderiv ℝ (fun p => (u p, v p, w p)) (x, τ))
  hit_iff : ∀ᶠ p : Param in 𝓝 (x, τ),
    s.Hit p.1 (reeb p) ↔ v p = 0 ∧ w p = 0
  lift : ∀ᶠ q : Param × ℝ in 𝓝 ((x, τ), y),
    s.flow (reeb q.1) (s.depart q.1.1) = s.arrive q.2 → q.2 = u q.1

/-- The chart may be chosen separately for every hit and every lift. -/
def HitCharts (s : Sections X) : Prop :=
  ∀ x t y, s.flow t (s.depart x) = s.arrive y → Nonempty (s.HitChart x t y)

/-- One parameter only. The hitting charts are used just at visits to
the local stable circle. No data on a varying family enter here. -/
structure CircleData (s : Sections X) (W : Set X) : Prop where
  outgoing : ∃ c : RadialCollar s.flow.reverse s.depart,
    Disjoint c.B (range s.arrive) ∧ W = {y | ∀ᶠ t in atBot, s.flow t y ∈ c.B}
  incoming : s.LocalBranch s.arrive true W
  out_inj : ∀ ⦃x y : ℝ⦄, s.depart x = s.depart y → (x : AddCircle (2 * π)) = y
  in_inj : ∀ ⦃x y : ℝ⦄, s.arrive x = s.arrive y → (x : AddCircle (2 * π)) = y
  contact : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Nonempty (ReebModel s E)
  charts : s.HitCharts

/-- A positive hit whose entire closed flight segment lies in the open chamber. -/
def ConfinedHit (s : Sections X) (B : Set X) (x t : ℝ) : Prop :=
  s.Hit x t ∧ 0 < t ∧ ∀ u ∈ Icc 0 t, s.flow u (s.depart x) ∈ B

/-- Both circles lie in the chamber. A boundary orbit either stays on the
boundary for all time or visits the exterior arbitrarily close to time zero. -/
structure InteriorGeometry (s : Sections X) (B : Set X) : Prop where
  isOpen : IsOpen B
  depart_subset : range s.depart ⊆ B
  arrive_subset : range s.arrive ⊆ B
  disjoint : Disjoint (range s.depart) (range s.arrive)
  boundary : ∀ z ∈ closure B \ B, (∀ v, s.flow v z ∈ closure B \ B) ∨
    ∃ᶠ v in 𝓝 (0 : ℝ), s.flow v z ∉ closure B

/-- All points of the closed segments for source angles in one turn. -/
def flightSegments (s : Sections X) (T : ℝ → ℝ) : Set X :=
  {z | ∃ x ∈ Icc 0 (2 * π), ∃ u ∈ Icc 0 (T x), s.flow u (s.depart x) = z}

end Sections

/-! # Local circles in analytic flow boxes

The return to the saddle section sends `((q, θ), v)` to `(x, y)`. The finite
flow is included in this map. A single domain on the saddle section works
for all the annulus charts returning to it. On each transverse chart the
entire orbit test cuts out one analytic branch over `(q, θ)`.
-/

namespace Sheet

open Metric

abbrev Box := (Param × ℝ) × ℝ

/-- A local trace through `c`. The test applies to all nearby vertical
coordinates, including those off the trace. -/
structure Trace (R : Box → Prop) (c : Box) (g : Param × ℝ → ℝ) : Prop where
  analyticAt : AnalyticAt ℝ g c.1
  value : g c.1 = c.2
  test : ∀ᶠ z in 𝓝 c, R z ↔ g z.1 = z.2

/-- On this domain `R` characterizes the graph, with no restriction on
the other coordinate `y`. The slope bound gives a cone of transverse lines. -/
structure Domain (R : Param → Param → Prop) (p : Param) (ψ : Param × ℝ → ℝ) (δ : ℝ) :
    Prop where
  analytic : AnalyticOnNhd ℝ ψ (ball p δ ×ˢ ball 0 δ)
  slope : ∀ q ∈ ball p δ, ∀ x ∈ ball (0 : ℝ) δ, |deriv (fun t => ψ (q, t)) x| < 1
  test : ∀ q ∈ ball p δ, ∀ x ∈ ball (0 : ℝ) δ, ∀ y, R q (x, y) ↔ y = ψ (q, x)

/-- A full backward orbit in the closed ball, expressed using the
original return map and the original section coordinates. -/
def Backward (T : Param → Param → Param) (ε : ℝ) (q z : Param) : Prop :=
  ∃ u : ℕ → Param, u 0 = z ∧ (∀ n, T q (u (n + 1)) = u n) ∧ ∀ n, ‖u n‖ ≤ ε

end Sheet

/-! ## Regularized trajectories and finite returns -/

namespace Elliptic

/-! Simultaneous regularization at the two primaries. The angle is lifted to the
real line. The phase coordinates are `((u,v),(y₁,y₂))`, with the momenta given
by the cotangent change of coordinates. -/

def a (w : Param) : ℝ := Real.sinh w.1 * Real.cos w.2 / 2

def b (w : Param) : ℝ := Real.cosh w.1 * Real.sin w.2 / 2

def q (m : ℝ) (w : Param) : Param :=
  (1 / 2 - m + Real.cosh w.1 * Real.cos w.2 / 2, Real.sinh w.1 * Real.sin w.2 / 2)

def D (w : Param) : ℝ := a w ^ 2 + b w ^ 2

def rA (w : Param) : ℝ := (Real.cosh w.1 + Real.cos w.2) / 2

def rB (w : Param) : ℝ := (Real.cosh w.1 - Real.cos w.2) / 2

/-- Regularized Hamiltonian with the rotation term in the convention of `Neck.H`. -/
def K (m E : ℝ) (z : Phase) : ℝ :=
  (z.2.1 ^ 2 + z.2.2 ^ 2) / 2 +
    (q m z.1).2 * (a z.1 * z.2.1 - b z.1 * z.2.2) -
    (q m z.1).1 * (b z.1 * z.2.1 + a z.1 * z.2.2) -
    (1 - m) * rB z.1 - m * rA z.1 - E * D z.1

/-- Canonical Hamiltonian vector field in regularized time. -/
def X (m E : ℝ) (z : Phase) : Phase :=
  let L := fderiv ℝ (K m E) z
  ((L (0, (1, 0)), L (0, (0, 1))), (-L ((1, 0), 0), -L ((0, 1), 0)))

/-- Freeze the mass and energy excess along trajectories. -/
def ode (x : Param × Phase) : Param × Phase :=
  (0, X x.1.1 (lowerLevel x.1.1 + x.1.2) x.2)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous family of regularized trajectory segments given by the
ODE, with analytic initial chart at the base and analytic readout at the
terminal point. No analytic dependence of the solutions is assumed. -/
structure Segment (F : ℝ × Y → HitVars) (b : Y) (u : ℝ) where
  trajectory : ℝ × Y → Param × Phase
  readout : Param × Phase → HitVars
  start : AnalyticAt ℝ (fun y => trajectory (0, y)) b
  mass : ∀ t ∈ uIcc 0 u, (trajectory (t,b)).1.1 ∈ Ioo (0:ℝ) 1
  cont : ∀ t ∈ uIcc 0 u, ContinuousAt trajectory (t, b)
  solves : ∀ t ∈ uIcc 0 u, ∀ᶠ z in 𝓝 (t,b),
    HasDerivAt (fun a => trajectory (a,z.2)) (ode (trajectory z)) z.1
  coords : AnalyticAt ℝ readout (trajectory (u,b))
  evaluated : readout ∘ trajectory =ᶠ[𝓝 (u,b)] F

/-- A finite passage to a section given by zero height. Only a continuous
choice of the particular hit and vertical transversality are required. -/
def Transition (Q : Y → Param) (b : Y) : Prop :=
  ∃ (u : ℝ) (F : ℝ × Y → HitVars) (τ : Y → ℝ), Nonempty (Segment F b u) ∧
    Tendsto τ (𝓝 b) (𝓝 u) ∧ deriv (fun t => (F (t,b)).2.2) u ≠ 0 ∧
    ∀ᶠ y in 𝓝 b, F (τ y,y) = ((Q y).1,(Q y).2,0)

def timeFirst (F : (Param × ℝ × ℝ) × ℝ → HitVars) (w : ℝ × Sheet.Box) : HitVars :=
  F ((w.2.1.1, w.2.1.2, w.1), w.2.2)

end Elliptic

section

variable {Y : Type*} [TopologicalSpace Y]

/-- A forward bounded-orbit test at a given visit. For each chosen
transport, nearby points passing the test have visits with uniformly
bounded times. No continuous choice of these visits is required. -/
def ShortReturnAt (R : Param → Param → Y → Prop) (time : Y → ℝ) (p z : Param) (w : Y) : Prop :=
  ∃ (T : Param → Param → Param) (a ν : ℝ),
    Elliptic.Transition (Function.uncurry T) (p, 0) ∧ T p 0 = 0 ∧
    |a| < 1 ∧ 1 < |ν| ∧
    (∀ x, fderiv ℝ (T p) 0 x = (a * x.1, ν * x.2)) ∧
    ∃ r > 0, ∀ ε ∈ Ioc (0 : ℝ) r, ∀ δ > (0 : ℝ),
      ∃ Q : Param × Param → Param, Elliptic.Transition Q (p, z) ∧
        Function.Surjective (fderiv ℝ (fun y => Q (p, y)) z) ∧ |(Q (p, z)).1| < δ ∧
        let stays (v : Param × Param) := ∀ n : ℕ, ‖(T v.1)^[n] (Q v)‖ ≤ ε
        (∀ᶠ v in 𝓝 (z, w), R p v.1 v.2 → stays (p, v.1)) ∧
        ∃ M : ℝ, ∀ᶠ v in 𝓝 (p, z), stays v → ∃ l : Y, |time l| ≤ M ∧ R v.1 v.2 l

end

/-- The parameter v in this chart tests membership in the sheet by
finite transport to a hyperbolic return section. The return can be
taken arbitrarily far into the local tail. For the unstable tail use
the inverse return in exchanged coordinates. -/
structure ReturnTest (g : Param × ℝ → ℝ) (p : Param) (θ : ℝ) where
  a : ℝ
  ν : ℝ
  T : Param → Param → Param
  small : |a| < 1
  large : 1 < |ν|
  return_map : Elliptic.Transition (Function.uncurry T) (p,0)
  fixes : T p 0 = 0
  diagonal : ∀ z, fderiv ℝ (T p) 0 z = (a * z.1, ν * z.2)
  reaches : ∃ r > 0, ∀ ε ∈ Ioc (0:ℝ) r, ∀ δ > 0, ∃ Q : Sheet.Box → Param,
    let v := g (p,θ)
    Elliptic.Transition Q ((p,θ),v) ∧ |(Q ((p,θ),v)).1| < δ ∧
    (∀ n : ℕ, ‖(T p)^[n] (Q ((p,θ),v))‖ ≤ ε) ∧
    (∀ᶠ z in 𝓝 ((p,θ),v), (∀ n : ℕ, ‖(T z.1.1)^[n] (Q z)‖ ≤ ε) → g z.1 = z.2) ∧
    |deriv (fun r => (Q ((p,θ),r)).1) v| < |deriv (fun r => (Q ((p,θ),r)).2) v|

namespace Sections

open Real
variable {X : Type*} [MetricSpace X] {s : Param → Sections X}

/-- The map F takes a parameter, source angle, time and independent
source radius. Substitute the radius given by b, then subtract the
stable graph a from the resulting terminal radius. -/
def centered (F : (Param × ℝ × ℝ) × ℝ → HitVars)
    (b a : Param × ℝ → ℝ) (z : Param × ℝ × ℝ) : HitVars :=
  let y := F (z,b (z.1,z.2.1))
  (y.1, y.2.1 - a (z.1,y.1), y.2.2)

structure AnnulusCoordinates (c : Clocks s) (p : Param) (x θ v u : ℝ) where
  F : (Param × ℝ × ℝ) × ℝ → HitVars
  b : Param × ℝ → ℝ
  a : Param × ℝ → ℝ
  source_test : ReturnTest b p x
  target_test : ReturnTest a p θ
  segment : Elliptic.Segment (Elliptic.timeFirst F) ((p,x),b (p,x)) u
  chart_iff : ∀ᶠ z : (Param × ℝ × ℝ) × Param in 𝓝 ((p,x,u),θ,v),
    c.ham z.1.1 z.1.2.2 ((s z.1.1).depart z.1.2.1) = (s z.1.1).chart false z.2 ↔
      F (z.1,b (z.1.1,z.1.2.1)) = (z.2.1, z.2.2 + a (z.1.1,z.2.1), 0)
  transverse : deriv (fun r => (centered F b a (p,x,r)).2.2) u ≠ 0
  immersion : Function.Injective (fderiv ℝ (fun z : Param => centered F b a (p,z)) (x,u))

/-- Only visits to the designated incoming circle need joint analytic
coordinates. The radial coordinate of a visit at the center is zero. -/
def CentralVisits (c : Clocks s) (p : Param) : Prop :=
  ∀ x θ u, c.ham p u ((s p).depart x) = (s p).arrive θ →
    Nonempty (AnnulusCoordinates c p x θ 0 u)

/-- The designated circles are periodic, injective modulo one turn and
specify the two inward branches. The incoming chart is periodic in angle.
Its zero section is the arrival circle and no other radius in the strip
meets it. The strip has positive width. Contact and clock data and
analytic hit coordinates at central visits complete the local data. -/
structure Visits (s : Param → Sections X) (c : Clocks s) (W : Param → Bool → Set X)
    (p : Param) : Prop where
  outgoing : (s p).LocalBranch (s p).depart false (W p false)
  incoming : (s p).LocalBranch (s p).arrive true (W p true)
  out_inj : ∀ ⦃x y : ℝ⦄, (s p).depart x = (s p).depart y → (x : AddCircle (2 * π)) = y
  in_inj : ∀ ⦃x y : ℝ⦄, (s p).arrive x = (s p).arrive y → (x : AddCircle (2 * π)) = y
  in_per : ∀ r, Function.Periodic (fun θ => (s p).chart false (θ,r)) (2 * π)
  central : ∀ θ, (s p).chart false (θ,0) = (s p).arrive θ
  radial : ∀ θ v, |v| < (s p).width → (s p).chart false (θ,v) ∈ range (s p).arrive → v = 0
  width : 0 < (s p).width
  strip : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    ∃ b : Strip (s p) E,
      ContDiff ℝ 1 (fun z : Param => b.r.Φ z.2 (b.r.e ((s p).depart z.1)))
  rate : Rate c p
  visits : CentralVisits c p

/-- A transverse crossing with the two continuous lifts retained. The
outgoing lift records an angle and time, the incoming lift a point and time. -/
structure CrossingWitness (r : Sections X) where
  j : Bool
  f : ℝ → Param
  g : ℝ → Param
  a : ℝ
  outLift : ℝ → Param
  inLift : ℝ → X × ℝ
  out_cont : ContinuousAt outLift a
  in_cont : ContinuousAt inLift a
  out_visit : ∀ᶠ t in 𝓝 a, r.OutVisit j (f t) (outLift t)
  in_visit : ∀ᶠ t in 𝓝 a, r.InVisit j (g t) (inLift t)
  meet : f a = g a
  out_diff : DifferentiableAt ℝ f a
  in_diff : DifferentiableAt ℝ g a
  transverse : Wedge f g a ≠ 0

/-- A transverse witness with a bounded return test at each of its two visits. -/
def ShortMeeting (s : Param → Sections X) (p : Param) : Prop :=
  ∃ c : CrossingWitness (s p),
    ShortReturnAt (fun q => (s q).OutVisit c.j) Prod.snd p (c.f c.a) (c.outLift c.a) ∧
    ShortReturnAt (fun q => (s q).InVisit c.j) Prod.snd p (c.g c.a) (c.inLift c.a)

/-- Fixed-parameter normal coordinates need not vary analytically in
the parameters. The incoming chart can slide to the normal sections,
and the outgoing chart can slide back. Reverse flights use their own
continuous time change. -/
structure Passage (s : Sections X) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  delay : Param → ℝ
  slide : Param → ℝ
  reverse : X → X
  backwards : ℝ × X → ℝ
  align : ℝ → ℝ
  normal : Param → Param
  out : Param → Param
  cut : ℝ
  cut_pos : 0 < cut
  width_pos : 0 < s.width
  g_analytic : AnalyticAt ℝ g 0
  h_analytic : AnalyticAt ℝ h 0
  h_pos : 0 < h 0
  normal_an : ∀ z, |z.2| < s.width → AnalyticAt ℝ normal z
  pos : ∀ z, |z.2| < s.width → 0 < z.2 → 0 < (normal z).2
  neg : ∀ z, |z.2| < s.width → z.2 < 0 → (normal z).2 < 0
  image : ∀ z, z.2 ∈ Ioo 0 cut → |(out z).2| < s.width
  diffeo : ∀ z, z.2 ∈ Ioo 0 cut → DifferentiableAt ℝ out z ∧ Function.Injective (fderiv ℝ out z)
  delay_cont : ∀ z, |z.2| < s.width → (normal z).2 ∈ Ioo 0 cut → ContinuousAt delay z
  slide_cont : ∀ z, |z.2| < s.width → (normal z).2 ∈ Ioo 0 cut → ContinuousAt slide z
  reverse_cont : Continuous reverse
  back_cont : Continuous backwards
  align_cont : Continuous align
  conjugate : ∀ t x, reverse (s.flow t x) = s.flow (backwards (t,x)) (reverse x)
  swaps : ∀ x, s.flow (align x) (reverse (s.depart x)) ∈ range s.arrive
  incoming : ∀ θ, s.chart false (θ, 0) = s.arrive θ
  rev : ∀ z, |z.2| < s.width → (normal z).2 ∈ Ioo 0 cut →
    s.flow (slide z) (reverse (s.chart false z)) =
      s.chart true (out (-(normal z).1, (normal z).2))
  periodic : ∀ r, Function.Periodic (fun θ => s.chart true (out (θ,r))) (2 * π)
  twist : ∀ z, |z.2| < s.width → (normal z).2 ∈ Ioo 0 cut →
    s.flow (delay z) (s.chart false z) =
      s.chart true (out ((normal z).1 + g (normal z).2 - h (normal z).2 * log (normal z).2,
        (normal z).2))

end Sections

/-! ## Hypotheses for the two chambers -/

def Admissible (P : Problem) (p : Param) : Prop :=
  p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (P.gap p.1)

def mirror (p : Param) : Param := (1-p.1, p.2)

/-- Both tails have the specified chamber label. The middle segment is unrestricted. -/
def PhysicalConnection (m E : ℝ) (N C : Set Phase) : Prop :=
  ∃ γ, Solution m E γ ∧
    (∀ᶠ t in atBot, γ t ∈ C) ∧ (∀ᶠ t in atTop, γ t ∈ C) ∧
    Disjoint (range γ) N ∧
    Tendsto (fun t => Metric.infDist (γ t) N) atBot (𝓝 0) ∧
    Tendsto (fun t => Metric.infDist (γ t) N) atTop (𝓝 0) ∧
    ∃ u v, TailVariation m E N false (γ 0) u ∧
      TailVariation m E N true (γ 0) v ∧
      LinearIndependent ℝ ![field m (γ 0), u, v]
section

variable {X : Type*} [MetricSpace X]

/-- Ordinary coordinates on the open collision-free part of a regularized
level. Only the derivative at time zero and the speed there are specified. -/
structure PhysicalChart (φ : Flow ℝ X) (m E : ℝ) (P : Set Phase) where
  D : Set X
  Q : Set X
  regular : IsOpen D
  compact : IsCompact Q
  safe : Q ⊆ D
  proj : X → Phase
  cont : ContinuousOn proj D
  inj : InjOn proj D
  neck : proj '' Q = P
  level : ∀ x ∈ D, Regular m (proj x) ∧ H m (proj x) = E
  speed : X → ℝ
  smooth : Continuous speed
  pos : ∀ x ∈ D, 0 < speed x
  equation : ∀ x ∈ D, HasDerivAt (fun t => proj (φ t x)) (speed x • field m (proj x)) 0

/-- A local arc on the intrinsic manifold uses a bounded amount of flow
from a small half-cylinder. The time bound is only local at the base point. -/
def CollarArc (φ : Flow ℝ X) (Q : Set X) (future : Bool) (f : ℝ → X) : Prop :=
  ContinuousAt f 0 ∧ ∃ (boundary : ℝ → X)
    (c : Sections.RadialCollar (if future then φ else φ.reverse) boundary),
    closure c.B ⊆ c.B ∪ Q ∧ ∃ T ≥ (0:ℝ),
      ∀ᶠ a in 𝓝 (0:ℝ), (if future then φ else φ.reverse) T (f a) ∈ c.B

namespace PhysicalChart

variable {φ : Flow ℝ X} {m E : ℝ} {P : Set Phase}

/-- The inward stable or unstable tail, expressed using actual approach
to the neck and eventual presence in the selected physical chamber. -/
def inward (c : PhysicalChart φ m E P) (C : Set Phase) (future : Bool) : Set X :=
  {x | Tendsto (fun t => φ t x) (if future then atTop else atBot) (𝓝ˢ c.Q) ∧
    ∀ᶠ t in (if future then atTop else atBot), φ t x ∈ c.D ∧ c.proj (φ t x) ∈ C}

/-- Transversality in the regular part of an energy surface. Use the
ordinary phase chart there to compare the two manifold tangents with the
velocity. Nearby points of the two arcs need no global collision exclusion. -/
def TransverseOrbit (c : PhysicalChart φ m E P) (W : Bool → Set X)
    (C : Set Phase) (O : Set X) : Prop :=
  O ⊆ c.D ∧ Disjoint O c.Q ∧ MapsTo c.proj O C ∧
    ∃ y, range (fun t => φ t y) = O ∧
    ∃ f g : ℝ → X, f 0 = y ∧ g 0 = y ∧
      (∀ᶠ a in 𝓝 0, f a ∈ W false ∧ g a ∈ W true) ∧
      CollarArc φ c.Q false f ∧ CollarArc φ c.Q true g ∧
      ∃ u v, HasDerivAt (c.proj ∘ f) u 0 ∧ HasDerivAt (c.proj ∘ g) v 0 ∧
        LinearIndependent ℝ ![field m (c.proj y), u, v]

/-- Infinitely many distinct transverse collision-free orbit ranges in
one chamber, and a compact symbolic subsystem for an iterate of a return
map. Its swept arcs lie in the open chart domain and project into that
chamber together with the periodic orbit. -/
structure Alternative (c : PhysicalChart φ m E P) (W : Bool → Set X) (C : Set Phase) : Prop where
  multiplicity : {O | c.TransverseOrbit W C O}.Infinite
  horseshoe : ∃ h : ReturnHorseshoe φ, h.K ⊆ c.D ∧ MapsTo c.proj h.K (C ∪ P)

end PhysicalChart

/-- The two selected physical half-arcs project to the same annulus.
Measured from the designated local circles, the two amounts of flow
are locally bounded on these arcs. No choices of angles or times, or
correspondence for other trapped points, are required. -/
def TailProjection (s : Sections X) (m : ℝ) (x : Phase) (F G : ℝ → ℝ → Phase) : Prop :=
  ∃ (j : Bool) (π : Phase → Param), DifferentiableAt ℝ π x ∧ AlongFlow m x π ∧
    ContinuousAt (s.chart j) (π x) ∧
    (∃ R : ℝ, ∀ᶠ a in 𝓝 0, |(π (F a 0)).2| < s.width ∧
      ∃ θ t : ℝ, |t| ≤ R ∧ s.chart j (π (F a 0)) = s.flow t (s.depart θ)) ∧
    (∃ R : ℝ, ∀ᶠ a in 𝓝 0, |(π (G a 0)).2| < s.width ∧
      ∃ θ t : ℝ, |t| ≤ R ∧ s.chart j (π (G a 0)) = s.flow t (s.arrive θ))

/-- The predicate under the existential in `PhysicalConnection`, with
its orbit and two half-families exposed. -/
def PhysicalConnection.Witness (m E : ℝ) (P C : Set Phase) (γ : ℝ → Phase)
    (F G : ℝ → ℝ → Phase) : Prop :=
  Solution m E γ ∧
    (∀ᶠ t in atBot, γ t ∈ C) ∧ (∀ᶠ t in atTop, γ t ∈ C) ∧
    Disjoint (range γ) P ∧
    Tendsto (fun t => Metric.infDist (γ t) P) atBot (𝓝 0) ∧
    Tendsto (fun t => Metric.infDist (γ t) P) atTop (𝓝 0) ∧
    ∃ u v, (F 0 0 = γ 0 ∧ HasDerivAt (fun a => F a 0) u 0 ∧ HalfFamily m E P false F) ∧
      (G 0 0 = γ 0 ∧ HasDerivAt (fun a => G a 0) v 0 ∧ HalfFamily m E P true G) ∧
      LinearIndependent ℝ ![field m (γ 0), u, v]

/-- Only one pair of local arcs on one physical connection needs a
projection. Each arc can use a different bound on the flight times. -/
def ProjectsTails (s : Sections X) (m E : ℝ) (P C : Set Phase) : Prop :=
  PhysicalConnection m E P C →
    ∃ γ F G, PhysicalConnection.Witness m E P C γ F G ∧ TailProjection s m (γ 0) F G

/-- Local section data with a positive lower bound on annulus
half-widths near the reference parameter. At a crossing only one
pair of lifted visits needs bounded return tests. -/
structure Patch (W : Param → Bool → Set X) (p : Param) (s : Param → Sections X)
    (c : Sections.Clocks s) (V : Set Param) : Prop where
  domain : V ∈ 𝓝 p
  radius : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, δ ≤ (s q).width
  visits : ∀ q ∈ V, Sections.Visits s c W q
  immersion : ∀ q ∈ V, (s q).StableImmersion
  charts : ∀ q ∈ V, ∀ j z, |z.2| < (s q).width → ContinuousAt ((s q).chart j) z
  returns : (s p).Crossing → Sections.ShortMeeting s p

def LocalSections (P : Problem) (i : Side) (W : Param → Bool → Set X) (p : Param)
    (φ : Flow ℝ X) : Prop :=
  ∃ s c V, Patch W p s c V ∧ (s p).flow = φ ∧ ProjectsTails (s p) p.1 (P.energy p) (P.neck p) (P.room p i)

def exceptional (U : Set Param) (W : Param → Bool → Set X) : Set Param :=
  {q | q ∈ U ∧ W q false = W q true}

end

/-! ## Solar examples and the distinguished orbit -/

/-! In the source axes the Sun has mass 1-m and horizontal position m.
The source data do not refer to a chosen problem, chamber or section. -/

/-- Choose the sign of the local unstable exit coordinate so that the Sun
branch has positive sign in the source axes. Only its positive locus on
the germ is used, with no regularity requirement on its extension. -/
structure SunSeed where
  energy : ℝ
  neck : Set Phase
  exit : Phase → ℝ

def SunSeed.param (d : SunSeed) (m : ℝ) : Param :=
  (m, d.energy - lowerLevel (1-m))

/-- A symmetric transverse example at absolute energy. At the symmetric
point the reversed unstable tangent supplies the third direction. Only
negative-time approach, departure and a negative-time variation are inputs. -/
def SunSeed.Source (d : SunSeed) (m : ℝ) : Prop :=
  PeriodicOrbit (1-m) d.energy d.neck ∧ SaddleBlock (mirror (d.param m)) d.neck ∧
  ∃ γ, Solution (1-m) d.energy γ ∧ Disjoint (range γ) d.neck ∧
    Tendsto (fun t => Metric.infDist (γ t) d.neck) atBot (𝓝 0) ∧
    (∀ᶠ t in atBot, 0 < d.exit (γ t)) ∧
    (∀ t, γ (-t) = timeReversal (γ t)) ∧
    ∃ u, TailVariation (1-m) d.energy d.neck false (γ 0) u ∧
      LinearIndependent ℝ ![field (1-m) (γ 0), u, timeReversal u]

/-- Source input at one selected mass. The energy quantifier models
Capiński and Zgliczyński, arXiv:0906.4896v2, Theorems 3–4 and Remark 5.
The departing Sun sign and symmetric
transversality in physical variations are explicit parts of the input. -/
def SymmetricSunExamples (m : ℝ) (D : Set SunSeed) : Prop :=
  (∀ δ > 0, ∃ d ∈ D, d.energy ∈ Ioo (lowerLevel (1-m)) (lowerLevel (1-m) + δ)) ∧
    ∀ d ∈ D, d.Source m

/-- At each point of D the field derivative has components (a u, -a v)
for the coordinate pair (u, v), so the product has zero field derivative there.
Where the product is nonnegative on D, the coordinate differential maps
energy-level tangents onto the coordinate plane. Where the pair is nonzero
on D, each level tangent splits into a curve tangent in D and a flow component. -/
structure SaddleSurface (m : ℝ) (D : Set Phase) (q : Phase → Param) : Prop where
  normal : ∀ z ∈ D, DifferentiableAt ℝ q z ∧
    ∃ a : ℝ, fderiv ℝ q z (field m z) = (a * (q z).1, -a * (q z).2)
  rank : ∀ z ∈ D, 0 ≤ (q z).1 * (q z).2 → ∀ b : Param,
    ∃ w : Phase, fderiv ℝ (H m) z w = 0 ∧ fderiv ℝ q z w = b
  transverse : ∀ z ∈ D, q z ≠ 0 → ∀ w : Phase, fderiv ℝ (H m) z w = 0 →
    ∃ (t : ℝ) (γ : ℝ → Phase), γ 0 = z ∧ HasDerivAt γ (w - t • field m z) 0 ∧
      ∀ᶠ s in 𝓝 0, γ s ∈ D

/-- The dividing set is determined by the two rooms, independently of
the parametrization witnessing `Chambers`. -/
def Problem.divider (P : Problem) (p : Param) : Set Phase :=
  levelOverHill p.1 (P.energy p) \ (P.room p .a ∪ P.room p .b)

namespace SunSeed

/-- Lift the angular coordinate to the real line. The other coordinates
are unstable and stable amplitudes. Keep the two positive half-axes and
the wedge between them, omitting the periodic orbit. -/
def wedge (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  univ ×ˢ ((Ico 0 r ×ˢ Ico 0 r) ∩ {z : ℝ × ℝ | 0 < z.1 + z.2})

/-- Reversal maps the outgoing axis to the incoming axis for 0 < u < r. Each divider has
its own SaddleSurface witness. On the wedge, the turned map at -F z and
the direct map at F z each recover the amplitude pair z.2. The fixed
diagonal point is a further hypothesis in ExitFrame. -/
structure WedgeChart (d : SunSeed) (P : Problem) (m r : ℝ)
    (F : ℝ × ℝ × ℝ → Phase) : Prop where
  cont : ContinuousOn F (wedge r)
  level : ∀ z ∈ wedge r, Regular (1-m) (F z) ∧ H (1-m) (F z) = d.energy
  reverse : ∀ θ, ∀ u ∈ Ioo 0 r, timeReversal (F (θ,u,0)) = F (-θ,0,u)
  turned : ∃ q, SaddleSurface m (P.divider (d.param m)) q ∧
    ∀ z ∈ wedge r, q (-F z) = z.2
  direct : ∃ q, SaddleSurface (1-m) (P.divider (mirror (d.param m))) q ∧
    ∀ z ∈ wedge r, q (F z) = z.2

/-- A stable coordinate vanishing continuously on the periodic orbit.
Its square is nonincreasing along the field near the orbit on the regular
level. No rate is needed. -/
structure StableCoordinate (d : SunSeed) (m ε : ℝ) (v : Phase → ℝ) : Prop where
  zero : ∀ x ∈ d.neck, ContinuousAt v x ∧ v x = 0
  decay : ∀ x, Regular (1-m) x → H (1-m) x = d.energy → Metric.infDist x d.neck < ε →
    ∃ L : Phase →L[ℝ] ℝ, HasFDerivAt v L x ∧ v x * L (field (1-m) x) ≤ 0

end SunSeed

/-- At each fixed mass strictly between zero and one, horizontal
positions on the dividing sphere converge uniformly to that of the inner
equilibrium as the energy excess in the given range decreases to zero. -/
def SmallDividers (P : Problem) (G : Set Param) : Prop :=
  ∀ m ∈ Ioo (0:ℝ) 1, ∀ δ > 0, ∃ η > 0, ∀ t ∈ Ioo (0:ℝ) η,
    (m,t) ∈ excessRange G → ∀ z ∈ P.divider (m,t),
      |z.1.1 - (Collinear.point (-1) m).1.1| < δ

/-- The wedge chart and a stable coordinate cover the regular level in
an ε-tube around the orbit with |u| < r. On the outgoing axis away from
the orbit, a positive exit sign implies u > 0. At angle zero some diagonal
point with 0 < u < r is fixed by reversal and has horizontal position in
[a,m). Its location relative to either sphere is not prescribed. -/
def SunSeed.ExitFrame (d : SunSeed) (P : Problem) (m a : ℝ) : Prop :=
  ∃ (r ε : ℝ) (v : Phase → ℝ) (F : ℝ × ℝ × ℝ → Phase), 0 < ε ∧
    d.WedgeChart P m r F ∧ d.StableCoordinate m ε v ∧
    (∀ x, Regular (1-m) x → H (1-m) x = d.energy → Metric.infDist x d.neck < ε →
      ∃ θ u, |u| < r ∧ F (θ,u,v x) = x) ∧
    (∀ θ u, |u| < r → F (θ,u,0) ∉ d.neck → 0 < d.exit (F (θ,u,0)) → 0 < u) ∧
    ∃ u ∈ Ioo 0 r, timeReversal (F (0,u,u)) = F (0,u,u) ∧
      (F (0,u,u)).1.1 ∈ Ico a m

/-! ## The all-mass range and the collision-free conclusion -/

/-- For each mass strictly between zero and one, G contains all
nearby pairs above the first critical curve in the admissible mass range.
The second coordinate is absolute Hamiltonian energy. -/
def AboveNeck (G : Set Param) : Prop :=
  ∀ m ∈ Ioo (0:ℝ) 1, ∀ᶠ p : Param in 𝓝 (m,lowerLevel m),
    p.1 ∈ Ioo (0:ℝ) 1 → lowerLevel p.1 < p.2 → p ∈ G

/-- Neck and chambers in physical coordinates. The labels are independent
of the ordering of the masses. -/
def model (N : Param → Set Phase) (C : Param → Side → Set Phase) : Problem :=
  ⟨lowerLevel,upperLevel,N,C⟩

variable {X : Type*} [MetricSpace X]

/-- Assume horizontal localization at fixed mass, a periodic orbit in
a saddle block, connected labelled chambers and local sections. At each
parameter the periodic orbit lies on both chamber frontiers. Each
section patch supplies contact and clock data, central hit coordinates,
stable immersion, and bounded tests at a crossing. At a physical
connection it also supplies a transverse projection of two half-arcs. -/
structure NeckData (P : Problem) (G : Set Param) (W : Side → Param → Bool → Set X)
    (r : Side → Param → Flow ℝ X) : Prop where
  localize : SmallDividers P G
  rooms : ∀ p ∈ excessRange G, Admissible P p →
    P.Geometry p ∧ SaddleBlock p (P.neck p) ∧
      Chambers p.1 (P.energy p) (P.neck p) (P.room p .a) (P.room p .b)
  local_sections : ∀ p ∈ excessRange G, Admissible P p →
    ∀ i, LocalSections P i (W i) p (r i p)

/-- At every admissible point of the range and on each side, use a
physical chart on an open collision-free set to identify the two branch
sets by approach to the periodic orbit and eventual chamber membership.
When these branches differ, assume the regularized transverse orbits and
horseshoe for the same flow and chart. -/
def NoncoincidentDynamics (P : Problem) (G : Set Param) (W : Side → Param → Bool → Set X)
    (r : Side → Param → Flow ℝ X) : Prop :=
  ∀ p ∈ excessRange G, Admissible P p → ∀ i,
    ∃ c : PhysicalChart (r i p) p.1 (P.energy p) (P.neck p),
      (∀ b, W i p b = c.inward (P.room p i) b) ∧
      (W i p false ≠ W i p true → c.Alternative (W i p) (P.room p i))

/-- At one fixed mass m strictly between zero and one half, assume the
symmetric example family. In the given range a common coordinate a
strictly to the right of the source inner equilibrium is reached by
the exit frames. The Sun has horizontal coordinate m in these axes. -/
def Examples (P : Problem) (G : Set Param) : Prop :=
  ∃ m ∈ Ioo (0:ℝ) (1/2), ∃ D : Set SunSeed, SymmetricSunExamples m D ∧
    ∃ a > (Collinear.point (-1) (1-m)).1.1,
      ∀ d ∈ D, d.param m ∈ excessRange G → d.ExitFrame P m a

end Neck
