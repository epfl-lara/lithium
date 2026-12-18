import Lithium.Inox

/-!
Joint numeric summaries of structural recursion. Each constructor contributes
one Horn clause. The same tuple represents every use of a given child.
-/
open Lean Meta

namespace Lithium.Horn

structure Column where
  name : String
  type : Expr
  deriving Inhabited

structure Rule where
  ctor : Name
  fields : Array Column
  children : Array (Array Column)
  outputs : Array SExp
  deriving Inhabited

structure Problem where
  columns : Array Column
  rules : Array Rule
  target : SExp

private def numeric (ty : Expr) := ty.isConstOf ``Nat || ty.isConstOf ``Int

/-- Treat maximal non-arithmetic numeric expressions on the input as measures.
    For example, `len (flatten t)` is one measure, and `2 * len (flatten t)`
    has the same measure. -/
partial def measures (input target : Expr) : MetaM (Array Expr) := do
  let rec visit (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let e := e.consumeMData
    if !e.containsFVar input.fvarId! || e.hasLooseBVars then return acc
    let arith := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Nat.succ,
      ``Neg.neg, ``Nat.cast, ``Int.ofNat, ``ite]
    unless arith.any e.isAppOf do
      if numeric (← inferType e) then
        return if acc.contains e then acc else acc.push e
    if e.isForall && !e.bindingBody!.hasLooseBVars then
      return ← visit e.bindingBody! (← visit e.bindingDomain! acc)
    e.getAppArgs.foldlM (fun a x => visit x a) acc
  visit target #[]

private def columns (stem : String) (ms : Array Expr) : MetaM (Array Column) :=
  ms.mapIdxM fun i m => do return ⟨s!"{stem}_{i}", ← inferType m⟩

/-- Replace the terms for each child by fresh variables *before* translating
    arithmetic. Reject any residual program symbols rather than silently
    approximating them by uninterpreted functions. -/
private def encode (terms : Array Expr) (bindings : Array (Expr × Column)) :
    MetaM (Array SExp) := do
  let decls := bindings.map fun (_, c) =>
    (Name.mkSimple c.name, BinderInfo.default, fun _ => pure c.type)
  withLocalDecls decls fun xs => do
    let mut st : Inox.State := {}
    for x in xs, (_, col) in bindings do
      st := { st with locals := st.locals.insert x.fvarId! col.name }
    let keys := bindings.map Prod.fst
    let terms := terms.map fun term => term.replace fun e =>
      (keys.idxOf? e.consumeMData).map fun i => xs[i]!
    let (out, finalState) ← (terms.mapM Inox.transExpr).run st
    unless finalState.funs.isEmpty && finalState.sorts.isEmpty && finalState.uninterpreted.isEmpty do
      throwError "Residual calls in {terms.toList}. Supply simplifying lemmas or track another measure"
    return out

private def simplify (ctx : Simp.Context) (e : Expr) : MetaM Expr := do
  return (← simp e ctx).1.expr.cleanupAnnotations

/-- Simplify a measure on the child as well as on the constructor. This
    matches unfolded wrappers such as `emitted l = len (flatten l)`. -/
private def rule (input ty : Expr) (ms : Array Expr) (ctx : Simp.Context)
    (ctor : Name) : MetaM (Except (Array Expr) Rule) := do
  let c ← getConstInfoCtor ctor
  let fn := mkAppN (mkConst ctor ty.getAppFn.constLevels!) ty.getAppArgs
  forallBoundedTelescope (← inferType fn) c.numFields fun args _ => do
    let atArg := fun x => ms.mapM fun m => simplify ctx (m.replaceFVar input x)
    let rhs ← atArg (mkAppN fn args)
    let mut missing := #[]
    let mut children := #[]
    let mut bindings := #[]
    let mut fields := #[]
    for x in args do
      let t ← whnf (← inferType x)
      if ← isDefEq t ty then
        let cols ← columns s!"c{children.size}" ms
        children := children.push cols
        let known ← atArg x
        bindings := bindings ++ known.zip cols
        -- Close the relation under numeric dependencies on this child.
        -- A term involving a sibling or payload cannot be lifted this way.
        for term in rhs do
          for dep in ← measures x term do
            if known.contains dep then continue
            let m := dep.replaceFVar x input
            if args.any (fun a => m.containsFVar a.fvarId!) then continue
            unless ms.contains m || missing.contains m do missing := missing.push m
      else if numeric t || t.isConstOf ``Bool then
        let col : Column := ⟨s!"f{fields.size}", t⟩
        fields := fields.push col
        bindings := bindings.push (x, col)
    if !missing.isEmpty then return .error missing
    let outputs ← encode rhs bindings
    return .ok { ctor, fields, children, outputs }

/-- Generate the closed transition system using only Lean equations and the
    caller's simplification rules. Conditional expressions retain their guards. -/
def extract (input target : Expr) (ms : Array Expr) (ctx : Simp.Context) :
    MetaM (Array Expr × Problem) := do
  let ty ← whnf (← inferType input)
  let .const n _ := ty.getAppFn | throwError "Expected an inductive type, got {ty}"
  let info ← getConstInfoInduct n
  unless info.numIndices == 0 && info.all.length == 1 do
    throwError "Expected a non-indexed, non-mutual datatype"
  if ms.isEmpty then throwError "No Nat or Int measures on {input} in {target}"
  let mut tracked := ms
  -- Growing arguments like f (f (f ... x)) need a different induction scheme.
  for _ in [:9] do
    let mut rules := #[]
    let mut missing := #[]
    for ctor in info.ctors do
      match ← rule input ty tracked ctx ctor with
      | .ok r => rules := rules.push r
      | .error deps =>
        for dep in deps do
          unless missing.contains dep do missing := missing.push dep
    if missing.isEmpty then
      let cols ← columns "m" tracked
      let #[goal] ← encode #[target] (tracked.zip cols) | unreachable!
      return (tracked, ⟨cols, rules, goal⟩)
    if tracked.size + missing.size > ms.size + 8 then break
    tracked := tracked ++ missing
  throwError "Measure dependencies exceed eight auxiliary terms. Try simplifying lemmas"

private def relation (args : Array SExp) := sapp "summary" args.toList
private def names (cols : Array Column) := cols.map fun c => SExp.atom c.name
private def sort (c : Column) := SExp.atom (if c.type.isConstOf ``Bool then "Bool" else "Int")

private def clause (vars : Array Column) (premises : Array SExp) (head : SExp) : SExp := Id.run do
  let guards := vars.filterMap fun c =>
    if c.type.isConstOf ``Nat then some (Inox.natGuard (.atom c.name)) else none
  let body := match (premises ++ guards).toList with
    | [] => head
    | [p] => sapp "=>" [p, head]
    | ps => sapp "=>" [sapp "and" ps, head]
  let decls := vars.toList.map fun c => SExp.list [.atom c.name, sort c]
  return sapp "assert" [if vars.isEmpty then body else sapp "forall" [.list decls, body]]

private def Rule.assertion (r : Rule) : SExp :=
  clause (r.fields ++ r.children.flatten) (r.children.map (relation ∘ names)) (relation r.outputs)

/-- A cheap conjecture source. Retain the first recursive constructor and
    specialize all but one child to a ground base case. -/
def Problem.seed (p : Problem) : Array Rule := Id.run do
  let bases := p.rules.filter (·.children.isEmpty)
  let some step := p.rules.find? (!·.children.isEmpty) | return p.rules
  if step.children.size == 1 then return bases.push step
  let some base := bases.find? (·.fields.isEmpty) | return p.rules
  let mut substitutions := #[]
  for child in step.children.pop do
    substitutions := substitutions ++ (names child).zip base.outputs
  let rec subst : SExp → SExp
    | .atom s => (substitutions.toList.lookup (.atom s)).getD (.atom s)
    | .list xs => .list (xs.map subst)
  return bases.push { step with children := #[step.children.back!], outputs := step.outputs.map subst }

/-- Facts are concrete joint tuples learned from counterexamples to earlier
    candidates. They cannot be asserted as facts in the Lean proof. -/
def Problem.script (p : Problem) (rules : Array Rule) (facts : Array (Array SExp) := #[]) : String :=
  let header := #[sapp "set-logic" [.atom "HORN"],
    sapp "declare-fun" [.atom "summary", .list (p.columns.toList.map sort), .atom "Bool"]]
  let learned := facts.map fun xs => sapp "assert" [relation xs]
  let bad := clause p.columns #[relation (names p.columns), sapp "not" [p.target]] (.atom "false")
  let lines := header ++ rules.map Rule.assertion ++ learned ++ #[bad, .list [.atom "check-sat"]]
  "\n".intercalate (lines.toList.map toString) ++ "\n"

end Lithium.Horn
