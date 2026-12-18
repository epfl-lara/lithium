import Lithium.Horn

/-! Search for a short ordinary Lean proof before asking for an invariant. -/
open Lean Meta Elab Tactic

namespace Lithium

private def trySource (root : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    let text := (← PrettyPrinter.ppTactic tac).pretty
    let .ok parsed := Parser.runParserCategory (← getEnv) `tactic text | return false
    Term.withoutErrToSorry <| withoutRecover <| focus (evalTactic parsed)
    let proof ← instantiateMVars (mkMVar root)
    if proof.hasMVar || proof.hasSorry then throwError "Incomplete proof"
    TryThis.addSuggestion (← getRef) text
    return true
  catch _ =>
    saved.restore
    return false

/-- After introducing the parameters, try simplification, structural induction
    on each visible input, then joint invariant discovery. -/
elab "lithium? " "[" rules:term,* "]" : tactic =>
  withOptions (·.setBool `linter.unusedSimpArgs false) <| focus <| withMainContext do
    let root ← getMainGoal
    let target ← root.getType
    let lemmas ← rules.getElems.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:term)
    if ← trySource root (← `(tactic| simp_all [$lemmas,*])) then return
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet || !target.containsFVar decl.fvarId then continue
      let some n := (← whnf decl.type).getAppFn.constName? | continue
      let some (.inductInfo _) := (← getEnv).find? n | continue
      let x := mkIdent decl.userName
      if ← trySource root (← `(tactic| induction $x:ident <;> simp_all [$lemmas,*] <;> omega)) then
        return
    evalTactic (← `(tactic| lithium_horn? [$rules,*]))

end Lithium
