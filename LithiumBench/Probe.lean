import Lithium
import LithiumBench

open Lean Elab Command Term Meta

elab "#bounded_counterexample " depth:num " in " proposition:term : command =>
  liftTermElabM do
    let type ← elabTermEnsuringType proposition (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let type ← withTransparency .all <| whnf (← instantiateMVars type)
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    match ← Lithium.Inox.findCounterexample goal.mvarId! depth.getNat with
    | .confirmed values => logInfo m!"confirmed: {values.toList}"
    | .unconfirmed => logInfo "unconfirmed"
    | .noModel => logInfo "no model"
    | .unknown => logInfo "unknown"
