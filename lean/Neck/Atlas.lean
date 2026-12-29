-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Neck.Potential
public import Neck.Projection
public import Neck.LocalBranch
public import Neck.Tangent
public import Neck.Chain
public import Neck.Rescale

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Neck

open Real
namespace Sections
variable {X : Type*} [MetricSpace X] {s : Param → Sections X} {p : Param}
  {V : Set Param} {c : Clocks s}

def Strip.form {s : Sections X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Strip s E) : SectionForm a.r :=
  SectionForm.ofTransverse a.r a.A a.B a.hA a.hB a.perA a.perB a.smooth a.pull a.regular

end Sections
end Neck
