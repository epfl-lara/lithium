import Lithium

open Lean Elab Tactic

/-- Succeeds when `inox?` reports a counterexample that evaluation confirms. -/
elab "expect_counterexample" : tactic => do
  let g ← getMainGoal
  try
    Lithium.Inox.inoxCheck g
  catch e =>
    let msg ← e.toMessageData.toString
    if (msg.splitOn "Confirmed by evaluation").length > 1 then
      admitGoal g
      return
    throwError "expected a confirmed counterexample, got:\n{msg}"
  throwError "expected a confirmed counterexample, but inox? found none"

/-- Succeeds when `inox?` reports no counterexample (valid, or unknown within the timeout). -/
elab "expect_no_counterexample" : tactic => do
  let g ← getMainGoal
  Lithium.Inox.inoxCheck g
  admitGoal g
