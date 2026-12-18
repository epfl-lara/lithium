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

/-- Strengthen a list-machine goal `machine code [] = some [value]`.
The form of the goal suggests threading extra code and stack through both sides.
This is only a conjecture until both induction and specialization succeed. -/
private def tryMachine (root : MVarId) (target : Expr) (x : Ident)
    (lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  let some (_, lhs, rhs) := target.eq? | return false
  let .app (.app machine code) stack := lhs | return false
  unless stack.isAppOf ``List.nil && rhs.isAppOf ``Option.some do return false
  let result := rhs.appArg!
  unless result.isAppOf ``List.cons && result.appArg!.isAppOf ``List.nil do return false
  let codeType ← inferType code
  unless (← whnf codeType).isAppOf ``List do return false
  let some head := machine.getAppFn.constName? | return false
  let runner ← `(Lean.Parser.Tactic.simpLemma| $(mkIdent head):ident)
  let m ← PrettyPrinter.delab machine
  let p ← PrettyPrinter.delab code
  let v ← PrettyPrinter.delab result.appFn!.appArg!
  let ct ← PrettyPrinter.delab codeType
  let st ← PrettyPrinter.delab (← inferType stack)
  let rest := mkIdent ((← getLCtx).getUnusedName `rest)
  let dataStack := mkIdent ((← getLCtx).getUnusedName `dataStack)
  let spec := mkIdent ((← getLCtx).getUnusedName `spec)
  trySource root (← `(tactic| (
    have $spec : ∀ ($rest : $ct) ($dataStack : $st),
        $m ($p ++ $rest) $dataStack = $m $rest ($v :: $dataStack) := by
      intro $rest $dataStack
      induction $x:ident generalizing $rest $dataStack <;> simp_all [$lemmas,*]
    simpa [$runner] using $spec [] [])))

/-- Try simplification and structural induction before joint invariant search.
Without an explicit rule list, unfold recursive definitions in the goal and
recursive predicates assumed in the local context. -/
private def discover (rules : Option (Array Term)) : TacticM Unit :=
  withOptions (·.setBool `linter.unusedSimpArgs false) <| focus <| withMainContext do
    let root ← getMainGoal
    let target ← root.getType
    let mut predicates := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet then continue
      let some n := decl.type.getAppFn.constName? | continue
      if (← isRecursiveDefinition n) && (← isProp decl.type) then
        predicates := predicates.push n
    let rules : Array Term ← match rules with
      | some rs => pure rs
      | none => do
        let names ← target.getUsedConstants.filterM fun n => isRecursiveDefinition n
        pure ((names ++ predicates).toList.eraseDups.toArray.map fun n => mkIdent n)
    let lemmas ← rules.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:term)
    if ← trySource root (← `(tactic| simp_all [$lemmas,*])) then return
    let mut inputs := #[]
    let mut params := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet || !target.containsFVar decl.fvarId then continue
      let ty ← whnf decl.type
      if !ty.isSort && !ty.isForall && !(← isProp decl.type) then
        params := params.push (mkIdent decl.userName)
      let some n := ty.getAppFn.constName? | continue
      let some (.inductInfo _) := (← getEnv).find? n | continue
      inputs := inputs.push (mkIdent decl.userName)
    for x in inputs do
      if ← trySource root (← `(tactic| induction $x:ident <;> simp_all [$lemmas,*] <;> omega)) then
        return
    if !predicates.isEmpty then
      for x in inputs do
        if ← trySource root (← `(tactic| induction $x:ident <;> simp_all [$lemmas,*] <;> grind)) then
          return
    for x in inputs do
      let others := params.filter (·.getId != x.getId)
      if !others.isEmpty then
        if ← trySource root (← `(tactic|
            induction $x:ident generalizing $others* <;> simp_all [$lemmas,*] <;> omega)) then
          return
        -- A recursive invariant can relate both children, while a second
        -- input (e.g. a path) selects which induction hypothesis to use.
        if let #[y] := others then
          if !predicates.isEmpty then
            if ← trySource root (← `(tactic|
                induction $x:ident generalizing $y <;> cases $y:ident <;> simp_all [$lemmas,*])) then
              return
      if ← tryMachine root target x lemmas then return
    evalTactic (← `(tactic| lithium_horn? [$rules,*]))

elab "lithium?" : tactic => discover none
elab "lithium?" "[" rules:term,* "]" : tactic => discover (some rules.getElems)

end Lithium
