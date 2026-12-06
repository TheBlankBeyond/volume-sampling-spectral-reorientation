import Lean

namespace VolumePaper.PairEnd

/-- Supply a reflexivity proof for a closed Boolean equality. The declaration
kernel checks whether the computed left side is definitionally true. -/
elab "kernel_true" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let proof ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  goal.assign proof
  Lean.Elab.Tactic.replaceMainGoal []

end VolumePaper.PairEnd
