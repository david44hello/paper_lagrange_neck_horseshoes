-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Collar
public import Neck.Persistence
public import Neck.Stokes

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X]

/-- A realization of the transported graph in normed coordinates.
The two actions are measured on the actual source and target circles. -/
def ContactArea (s : Sections X) : Prop :=
  ∀ d : ℝ → ℝ, ∀ c : s.Transport d, ∃ b : ℝ → ℝ → ℝ,
    Continuous (Function.uncurry b) ∧
    (∀ θ ∈ Icc 0 (2 * π), ∀ v ∈ uIcc 0 (d θ), b θ v ≠ 0) ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (e : X → E) (a : AnnularFlight E d b),
      Function.Injective e ∧ a.γ = e ∘ s.depart ∘ c.source ∧ a.τ = c.time ∧
        a.χ = e ∘ s.chart false ∧ (∀ t x, a.Φ t (e x) = e (s.flow t x))

variable {s : Param → Sections X} {p : Param}

end Sections
end Neck
