import waterfall
import Lithium

open Lean Meta Elab Tactic

namespace Lithium.Induction

/-- Construct existential introductions and leave the concrete body to Lean. -/
partial def assembleWitnessProof (p : Expr) (ws : List Expr) :
    MetaM (Expr × MVarId) := do
  match ws with
  | [] =>
    let m ← mkFreshExprSyntheticOpaqueMVar p
    return (m, m.mvarId!)
  | w :: ws =>
    let_expr Exists ty body := p | throwError "Excess witness"
    let (proof, goal) ← assembleWitnessProof (body.beta #[w]) ws
    let proof ← mkAppOptM ``Exists.intro #[some ty, some body, some w, some proof]
    return (proof, goal)



register_option lithium.induction.unroll : Nat := {
  defValue := 12
  descr := "maximum Inox unrolling steps per prototype query"
}

private def model (query : Expr) : MetaM (Array Expr) := withLCtx {} #[] do
  let probe ← mkFreshExprMVar query
  match ← Lithium.Inox.findCounterexample probe.mvarId! (lithium.induction.unroll.get (← getOptions)) with
  | .confirmed values =>
    unless values.all (fun e => !e.hasMVar && !e.hasFVar) do
      throwError "Expected closed model values"
    return values
  | _ => throwError "No confirmed substitution for {query}"

/-- Instantiate exactly the initial, non-dependent data binders of a law. -/
def specialize (law : Expr) (inputs : Array Expr) : MetaM Expr := do
  let mut result := law
  for x in inputs do
    let .forallE _ ty body _ := result | throwError "Too many inputs"
    unless ← isDefEq ty (← inferType x) do throwError "Wrong type of input"
    result := body.instantiate1 x
  if result.isForall then throwError "Missing input or unsupported binder"
  return result

/-- Ask Lithium for parameters fitting every observed input. -/
partial def fit (p : Expr) (samples : Array (Array Expr))
    (vars : Array Expr := #[]) : MetaM (Array Expr) := do
  if let some (ty, body) := p.app2? ``Exists then
    return ← withLocalDeclD (Name.mkSimple s!"param{vars.size}") ty fun x =>
      fit (body.beta #[x]) samples (vars.push x)
  unless p.isForall && !vars.isEmpty do throwError "Expected ∃ params, ∀ inputs, law"
  let mut constraints := mkConst `True
  for xs in samples do
    constraints := mkAnd (← specialize p xs) constraints
  model (← mkForallFVars vars (mkNot constraints))

/-- Start with the default inhabitant of each parameter type. -/
partial def initial (p : Expr) (ws : Array Expr := #[]) : MetaM (Array Expr) := do
  let_expr Exists ty body := p | return ws
  let w ← reduce (← mkDefault ty)
  initial (body.beta #[w]) (ws.push w)

def search (prove : TacticM Unit) : TacticM Unit := withMainContext do
  let root ← getMainGoal
  let p ← instantiateMVars (← root.getType)
  if p.hasFVar || p.hasMVar then throwError "Use a closed specification"
  let mut candidate ← initial p
  let mut samples := #[]
  for round in [:4] do
    logInfo m!"Round {round+1}, parameters {candidate.toList}"
    let saved ← saveState
    let (proof, subgoal) ← assembleWitnessProof p candidate.toList
    let law ← subgoal.getType
    try
      root.assign proof
      replaceMainGoal [subgoal]
      Term.withoutErrToSorry <| withoutRecover <| focus prove
      waterfall.checkComplete [root]
      return
    catch ex =>
      saved.restore
      logInfo m!"Proof attempt failed: {ex.toMessageData}"
    if round == 3 then break
    let bad ← model law
    logInfo m!"Counterexample to these parameters: {bad.toList}"
    samples := samples.push bad
    candidate ← fit p samples
  throwError "Refinement limit reached"

elab "refine_by_examples" : tactic => do
  search (evalTactic (← `(tactic| waterfall (effort := 300) (report := true))))

/-- Select two unary measures applied to the same variable, in order of
    occurrence. Only attempt the template on Nat or Int results. -/
def measures (target : Expr) : MetaM (Expr × Expr × Expr) := do
  let mut seen : Array Expr := #[]
  for e in target.getUsedConstants do
    let info ← getConstInfo e
    if !info.levelParams.isEmpty then continue
    let .forallE _ _ body _ := info.type | continue
    unless body.isConstOf ``Nat || body.isConstOf ``Int do continue
    if let some app := target.find? (fun a => a.isAppOfArity e 1 && a.appArg!.isFVar) then
      seen := seen.push app
  let #[_, _] := seen | throwError "Expected exactly two measures"
  -- Walk the target in term order even if getUsedConstants changes ordering.
  let some lhs := target.find? (fun e => seen.contains e) | throwError "No left measure"
  let some rhs := seen.find? (· != lhs) | throwError "No right measure"
  unless lhs.appArg! == rhs.appArg! && (← isDefEq (← inferType lhs) (← inferType rhs)) do
    throwError "Expected two measures of a common input and result type"
  return (lhs, rhs, lhs.appArg!)

def affineTemplate (target : Expr) : MetaM (Expr × Expr) := do
  let (lhs, rhs, input) ← measures target
  let ty ← inferType lhs
  withLocalDeclD `k ty fun k => withLocalDeclD `b ty fun b => do
    let product ← mkAppM ``HMul.hMul #[k, rhs]
    let sum ← mkAppM ``HAdd.hAdd #[product, b]
    let law ← mkForallFVars #[input] (← mkEq lhs sum)
    let bias ← mkAppM ``Exists #[← mkLambdaFVars #[b] law]
    return (← mkAppM ``Exists #[← mkLambdaFVars #[k] bias], input)

def proveHelper (p : Expr) : TacticM Expr := do
  logInfo m!"Testing helper template {p}"
  if p.hasFVar || p.hasMVar then throwError "Expected closed helper"
  let helper ← withLCtx {} #[] <| mkFreshExprSyntheticOpaqueMVar p
  setGoals [helper.mvarId!]
  search (evalTactic (← `(tactic| waterfall (effort := 300) (report := true))))
  let proof ← instantiateMVars helper
  let_expr Exists.intro _ _ _ inner := proof | throwError "Missing coefficient"
  let_expr Exists.intro _ _ _ h := inner | throwError "Missing offset"
  logInfo m!"Proved helper: {← inferType h}"
  return h

/-- A proved universal relation becomes a local fact about the original input. -/
elab "discover_affine" : tactic => focus <| withMainContext do
  let root ← getMainGoal
  let (p, input) ← affineTemplate (← root.getType)
  let h ← proveHelper p
  let (_, next) ← root.note `measure_law (mkApp h input)
  setGoals [next]
  evalTactic (← `(tactic| waterfall (effort := 300) (report := true)))
  waterfall.checkComplete [root]

/-- Screen a closed candidate, then prove it before adding it to the context. -/
elab "lithium_lemma " name:ident "[" rules:term,* "]" ":" candidate:term : tactic => focus <| withMainContext do
  let root ← getMainGoal
  let type ← Term.elabTermEnsuringType candidate (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  if type.hasFVar || type.hasMVar then throwError "Expected a closed candidate lemma"
  let helper ← mkFreshExprSyntheticOpaqueMVar type
  let rejected ← withoutModifyingState <| withLCtx {} #[] do
    let probe ← mkFreshExprSyntheticOpaqueMVar type
    let result ← try
      some <$> Lithium.Inox.findCounterexample probe.mvarId! (lithium.induction.unroll.get (← getOptions))
    catch _ => pure none
    return match result with | some (.confirmed _) => true | _ => false
  if rejected then throwError "Lithium refuted the candidate lemma"
  setGoals [helper.mvarId!]
  Term.withoutErrToSorry <| withoutRecover <|
    evalTactic (← `(tactic| waterfall (effort := 3000) [$rules,*]))
  waterfall.checkComplete [helper.mvarId!]
  let proof ← instantiateMVars helper
  let (_, next) ← root.note name.getId proof
  setGoals [next]

end Lithium.Induction
