import Lithium.Horn.Native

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

register_option lithium.horn.cache : Bool := {
  defValue := true
  descr := "Reuse checked invariant candidates under .lake/lithium-horn"
}

-- Store a predicate in the same restricted data language as solver answers.
-- The key omits the safety property so related goals can try the same law.
private def cacheFile (p : Problem) : System.FilePath :=
  let transitions := { p with target := SExp.atom "true" }
  ".lake" / "lithium-horn" / s!"{hash (transitions.script p.rules)}.smt2"

private def remember (path : System.FilePath) (args : List String) (body : SExp) :
    MetaM Unit := do
  let vars := args.map fun x => SExp.list [.atom x, .atom "Int"]
  let model := sapp "define-fun" [.atom "summary", .list vars, .atom "Bool", body]
  try
    IO.FS.createDirAll path.parent.get!
    IO.FS.writeFile path s!"sat\n({model})\n"
  catch e =>
    report m!"Could not save candidate: {e.toMessageData}"

private def cachedLaw (path : System.FilePath) (input : Expr) (ms : Array Expr) :
    MetaM (Option Expr) := do
  try
    unless ← path.pathExists do return none
    let .ok (.model args body) := parseResponse (← IO.FS.readFile path) ms.size
      | return none
    return some (← candidate input ms args body)
  catch _ => return none

abbrev Solver := String → Nat → MetaM Response

/-- Try the restricted system with concrete refinements, then the complete
    constructor equations. Failed replay is transactional. -/
def search (root : MVarId) (input : Expr) (ms : Array Expr) (p : Problem)
    (prove finish : Syntax) (solver : Option Solver := none)
    (cache := false) (onSuccess : Expr → TacticM Unit := fun _ => pure ()) : TacticM Unit := do
  let opts ← getOptions
  let useCache := cache && lithium.horn.cache.get opts && (← System.FilePath.pathExists ".lake")
  let path := cacheFile p
  if useCache then
    if let some law ← cachedLaw path input ms then
      if ← replay root input law prove finish then
        report m!"Replayed saved invariant {law}"
        return ← onSuccess law
  let depth := lithium.horn.unroll.get opts
  let limit := lithium.horn.refinements.get opts
  let mut facts := #[]
  let seed := p.seed
  let full := p.script p.rules
  let mut last := "No invariant"
  let mut restricted := true
  for _ in [:limit + 2] do
    let rules := if restricted then seed else p.rules
    let script := p.script rules facts
    let isFull := script == full
    restricted := false
    report m!"Horn query\n{script}"
    let result ← match solver with
      | some external => external script ms.size
      | none => Native.solve p rules facts
    match result with
    | .unknown => last := "Horn solver returned unknown"
    | .unsafeQuery => last := "Horn clauses derive false"
    | .model args body =>
      let law ← candidate input ms args body
      report m!"Proposed lemma {law}"
      if ← replay root input law prove finish then
        if useCache then remember path args body
        return ← onSuccess law
      last := "Could not prove or apply the proposed invariant"
      if facts.size < limit && !isFull then
        if let some tuple ← feedback law input ms depth then
          unless facts.contains tuple do
            facts := facts.push tuple
            restricted := true
    if isFull then break
    if !restricted then facts := #[]
  diagnose root depth
  throwError "{last}. No Lean proof found. Enable lithium.horn.trace for details"

/-- Produce a self-contained source proof. Check the printed text as a new
    tactic, so name resolution and coercions match the editor replacement. -/
private def suggest (ref : Syntax) (target law input : Expr) (x : Ident)
    (prove : TSyntax `Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  -- Models often add type bounds that are unnecessary for the proof.
  -- Try just the leading conjunct before printing the whole relation.
  let mut chosen := law
  if let .forallE n ty body bi := law then
    if let some (first, _) := body.app2? ``And then
      let short := mkForall n bi ty first
      let saved ← saveState
      let fresh ← mkFreshExprSyntheticOpaqueMVar target
      if ← replay fresh.mvarId! input short prove (← `(tactic| omega)) then
        chosen := short
      saved.restore
  let statement ← withOptions (·.setBool `pp.coercions.types true) (PrettyPrinter.delab chosen)
  let h := mkIdent ((← getLCtx).getUnusedName `invariant)
  let tac ← `(tactic| (have $h : $statement := (by $prove:tacticSeq); have := $h $x; omega))
  let text := (← PrettyPrinter.ppTactic tac).pretty
  let .ok parsed := Parser.runParserCategory (← getEnv) `tactic text
    | throwError "Could not parse suggested proof: {text}"
  let saved ← saveState
  let fresh ← mkFreshExprSyntheticOpaqueMVar target
  discard <| checkProof fresh.mvarId! parsed
  saved.restore
  TryThis.addSuggestion ref text

private def runHorn (x : Ident) (rules more : Array Term) (custom : Option (TSyntax `Lean.Parser.Tactic.tacticSeq))
    (suggestion : Bool) : TacticM Unit :=
  withOptions (·.setBool `linter.unusedSimpArgs false) <| focus <| withMainContext do
    let root ← getMainGoal
    let input := mkFVar (← elabAsFVar x)
    let target ← instantiateMVars (← root.getType)
    let mut ms ← measures input target
    for term in more do
      let e ← instantiateMVars (← elabTerm term none)
      let ty ← inferType e
      unless (ty.isConstOf ``Nat || ty.isConstOf ``Int) && e.containsFVar input.fvarId! do
        throwError "Expected a numeric measure on {input}"
      unless ms.contains e do ms := ms.push e
    let rules ← rules.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:term)
    let simpStx ← `(tactic| simp only [$rules,*])
    let ctx ← mkSimpContext simpStx false
    let (tracked, p) ← extract input target ms ctx.ctx
    report m!"Tracking {tracked.toList}"
    let u := mkIdent ((← getLCtx).getUnusedName `u)
    let zero := mkIdent ``Nat.zero_eq
    let conj := mkIdent ``true_and
    let prove ← `(tactic| (intro $u:ident; induction $u:ident <;>
      simp only [$zero:term, $conj:term, $rules,*] at * <;> (first | omega | (split at * <;> omega))))
    let finish ← `(tactic| omega)
    let proof ← match custom with
      | some seq => pure seq
      | none => `(tacticSeq| $prove:tactic)
    let ref ← getRef
    search root input tracked p proof finish (cache := true) (onSuccess := fun law => do
      if suggestion then suggest ref target law input x proof)

syntax "lithium_horn " ident " [" term,* "]"
    (" tracking " "[" term,* "]")? (" replay_by " tacticSeq)? : tactic
syntax "lithium_horn? " ident " [" term,* "]"
    (" tracking " "[" term,* "]")? (" replay_by " tacticSeq)? : tactic

elab_rules : tactic
| `(tactic| lithium_horn $x:ident [$rules,*] $[tracking [$more,*]]? $[replay_by $custom:tacticSeq]?) =>
  runHorn x rules.getElems ((more.map (·.getElems)).getD #[]) custom false
| `(tactic| lithium_horn? $x:ident [$rules,*] $[tracking [$more,*]]? $[replay_by $custom:tacticSeq]?) =>
  runHorn x rules.getElems ((more.map (·.getElems)).getD #[]) custom true

/-- Try the visible data inputs of the current target. In particular the
    benchmark driver need not guess user names from a printed proposition. -/
elab "lithium_horn? " "[" rules:term,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let mut last := m!"No visible induction variable"
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || decl.isLet || !target.containsFVar decl.fvarId then continue
    let some n := (← whnf decl.type).getAppFn.constName? | continue
    let some (.inductInfo _) := (← getEnv).find? n | continue
    let saved ← saveState
    try
      runHorn (mkIdent decl.userName) rules.getElems #[] none true
      return
    catch e =>
      saved.restore
      last := e.toMessageData
  throwError "{last}"

end Lithium.Horn
