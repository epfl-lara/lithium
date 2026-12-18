import Lithium.Horn.Model

/-!
`lithium_horn t [rules]` discovers a joint numeric invariant about the
measures on `t`. The tactic closes the goal only after Lean proves both the
invariant and its application. The Horn solver never supplies proof terms.
-/
open Lean Meta Elab Tactic

namespace Lithium.Horn

register_option lithium.horn.unroll : Nat := {
  defValue := 12
  descr := "Inox unrolling bound for feedback (0 disables Inox)"
}
register_option lithium.horn.refinements : Nat := {
  defValue := 2
  descr := "maximum number of concrete tuples added to the seed query"
}
register_option lithium.horn.trace : Bool := {
  defValue := false
  descr := "show generated Horn problems, candidates and refinement feedback"
}

private def report (msg : MessageData) : MetaM Unit := do
  if lithium.horn.trace.get (← getOptions) then logInfo msg

private def checkProof (goal : MVarId) (tac : Syntax) : TacticM Expr := do
  setGoals [goal]
  Term.withoutErrToSorry <| withoutRecover <| focus (evalTactic tac)
  let proof ← instantiateMVars (mkMVar goal)
  if proof.hasMVar || proof.hasSorry then throwError "Replay left an incomplete proof"
  return proof

private def replay (root : MVarId) (input law : Expr) (prove finish : Syntax) :
    TacticM Bool := do
  let saved ← saveState
  try
    let g ← mkFreshExprSyntheticOpaqueMVar law
    let proof ← checkProof g.mvarId! prove
    let (_, next) ← root.note `hornSummary (mkApp proof input)
    discard <| checkProof next finish
    setGoals []
    return true
  catch e =>
    saved.restore
    report m!"Replay failed: {e.toMessageData}"
    return false

/-- Only a confirmed counterexample to the *candidate* can add a tuple.
    Candidate queries are closed so the values have an unambiguous order. -/
private def feedback (law input : Expr) (ms : Array Expr) (depth : Nat) :
    MetaM (Option (Array SExp)) := do
  if depth == 0 || law.hasFVar || law.hasMVar then return none
  try
    let result ← withLCtx {} #[] do
      let g ← mkFreshExprSyntheticOpaqueMVar law
      Inox.findCounterexample g.mvarId! depth
    let .confirmed #[x] := result | return none
    let mut values := #[]
    for m in ms do
      let v ← reduce (m.replaceFVar input x)
      let number := match v with
        | .app (.const ``Int.ofNat _) a => (getRawNatValue? a).map Int.ofNat
        | .app (.const ``Int.negSucc _) a => (getRawNatValue? a).map Int.negSucc
        | _ => (getRawNatValue? v).map Int.ofNat <|> v.int?
      let some n := number | return none
      let lit := SExp.atom (toString n.natAbs)
      values := values.push (if n < 0 then sapp "-" [lit] else lit)
    report m!"Candidate refuted at {x}, adding tuple {values.toList}"
    return some values
  catch e =>
    report m!"No candidate feedback: {e.toMessageData}"
    return none

private def diagnose (root : MVarId) (depth : Nat) : MetaM Unit := do
  if depth == 0 then return
  let result ← try
    some <$> Inox.findCounterexample root depth
  catch e =>
    report m!"Original goal search unavailable: {e.toMessageData}"
    pure none
  if let some (.confirmed xs) := result then
    throwError "Lithium confirmed a counterexample to the original goal: {xs.toList}"

abbrev Solver := String → Nat → MetaM Response

/-- Try the restricted system with concrete refinements, then the complete
    constructor equations. Failed replay is transactional. -/
def search (root : MVarId) (input : Expr) (ms : Array Expr) (p : Problem)
    (prove finish : Syntax) (solver : Solver := solve) : TacticM Unit := do
  let opts ← getOptions
  let depth := lithium.horn.unroll.get opts
  let limit := lithium.horn.refinements.get opts
  let mut facts := #[]
  let seed := p.seed
  let full := p.script p.rules
  let mut last := "No invariant"
  let mut script := p.script seed
  for _ in [:limit + 2] do
    let isFull := script == full
    let mut next := full
    report m!"Horn query\n{script}"
    match ← solver script ms.size with
    | .unknown => last := "Horn solver returned unknown"
    | .unsafeQuery => last := "Horn clauses derive false"
    | .model args body =>
      let law ← candidate input ms args body
      report m!"Proposed lemma {law}"
      if ← replay root input law prove finish then return
      last := "Could not prove or apply the proposed invariant"
      if facts.size < limit && !isFull then
        if let some tuple ← feedback law input ms depth then
          unless facts.contains tuple do
            facts := facts.push tuple
            next := p.script seed facts
    if isFull then break
    script := next
  diagnose root depth
  throwError "{last}. No Lean proof found. Enable lithium.horn.trace for details"

syntax "lithium_horn " ident " [" term,* "]"
    (" tracking " "[" term,* "]")? (" replay_by " tacticSeq)? : tactic

elab_rules : tactic
| `(tactic| lithium_horn $x:ident [$rules,*] $[tracking [$more,*]]? $[replay_by $custom:tacticSeq]?) =>
  focus <| withMainContext do
    let root ← getMainGoal
    let input := mkFVar (← elabAsFVar x)
    let target ← instantiateMVars (← root.getType)
    let mut ms ← measures input target
    if let some ts := more then
      for term in ts.getElems do
        let e ← instantiateMVars (← elabTerm term none)
        let ty ← inferType e
        unless (ty.isConstOf ``Nat || ty.isConstOf ``Int) && e.containsFVar input.fvarId! do
          throwError "Expected a numeric measure on {input}"
        unless ms.contains e do ms := ms.push e
    let rules ← rules.getElems.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:term)
    let simpStx ← `(tactic| simp only [$rules,*])
    let ctx ← mkSimpContext simpStx false
    let (tracked, p) ← extract input target ms ctx.ctx
    report m!"Tracking {tracked.toList}"
    let prove ← `(tactic| (intro u; induction u <;>
      simp only [$rules,*] at * <;> (first | omega | (split at * <;> omega))))
    let finish ← `(tactic| omega)
    search root input tracked p (custom.map (·.raw) |>.getD prove) finish

end Lithium.Horn
