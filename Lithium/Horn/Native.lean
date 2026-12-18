import Lithium.Horn.Model

/-!
A bounded Horn solver for one joint summary over integer observations.
Ground transitions propose predicates. Omega checks symbolic closure and
safety. Failing a check says nothing about reachability.
-/
open Lean Meta
namespace Lithium.Horn.Native

private def lit (n : Int) : SExp :=
  let a := SExp.atom (toString n.natAbs)
  if n < 0 then sapp "-" [a] else a

private partial def subst (env : List (String × SExp)) : SExp → SExp
  | .atom x => (env.lookup x).getD (.atom x)
  | .list xs => .list (xs.map (subst env))

-- Used only to select templates. Unsupported ground terms are skipped.
private partial def value : SExp → Option Int
  | .atom x => x.toInt?
  | .list [.atom "-", a] => do return -(← value a)
  | .list [.atom "+", a, b] => do return (← value a) + (← value b)
  | .list [.atom "-", a, b] => do return (← value a) - (← value b)
  | .list [.atom "*", a, b] => do return (← value a) * (← value b)
  | _ => none

private def vars (cs : Array Column) := cs.map (fun c => SExp.atom c.name)

private def applyAt (p : Problem) (body : SExp) (xs : Array SExp) : SExp :=
  subst ((p.columns.map (·.name)).zip xs).toList body

private def conj (xs : Array SExp) :=
  match xs.toList with
  | [] => SExp.atom "true"
  | [x] => x
  | ys => sapp "and" ys

/-- Check a universally quantified arithmetic implication in an isolated
    local context. No assumptions from the original goal are available. -/
private def entails (cols : Array Column) (pre : Array SExp) (post : SExp) :
    MetaM Bool := withoutModifyingState <| withLCtx {} #[] do
  let decls := cols.map fun c =>
    let ty := if c.type.isConstOf ``Bool then mkConst ``Bool else mkConst ``Int
    (Name.mkSimple c.name, BinderInfo.default, fun _ => pure ty)
  withLocalDecls decls fun xs => do
    let env := ((cols.map (·.name)).zip xs).toList
    let guards := cols.filterMap fun c =>
      if c.type.isConstOf ``Nat then some (Inox.natGuard (.atom c.name)) else none
    let hyp ← predicate env (conj (pre ++ guards))
    let conclusion ← predicate env post
    withLocalDeclD `premises hyp fun h =>
      withLocalDeclD `bad (mkNot conclusion) fun bad => do
        let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        try
          Elab.Tactic.Omega.omega [h, bad] g.mvarId!
          return ← g.mvarId!.isAssigned
        catch _ => return false

private def closed (p : Problem) (rules : Array Rule) (facts : Array (Array SExp))
    (body : SExp) (assume : SExp := body) : MetaM Bool := do
  for fact in facts do
    unless ← entails #[] #[] (applyAt p body fact) do return false
  for r in rules do
    let pre := r.children.map fun cs => applyAt p assume (vars cs)
    unless ← entails (r.fields ++ r.children.flatten) pre (applyAt p body r.outputs) do
      return false
  return true

private def samples (rules : Array Rule) (facts : Array (Array SExp)) : Array (Array Int) := Id.run do
  let mut points := #[]
  for r in rules do
    if !r.children.isEmpty then continue
    if let some xs := r.outputs.mapM value then points := points.push xs
  if let some base := points[0]? then
    for r in rules do
      if r.children.isEmpty then continue
      let bindings := r.children.flatMap fun cs => (cs.map (·.name)).zip (base.map lit)
      let env := bindings ++ r.fields.map fun c => (c.name, lit 0)
      if let some xs := r.outputs.mapM (fun e => value (subst env.toList e)) then
        points := points.push xs
  for fact in facts do
    if let some xs := fact.mapM value then points := points.push xs
  return points

-- Lines through the initial point and an observed successor give candidate
-- equalities or one-sided bounds. Use integer cross products for slopes.
private def templates (p : Problem) (points : Array (Array Int)) : Array SExp := Id.run do
  let mut out := #[]
  let some base := points[0]? | return #[p.target]
  let xs := vars p.columns
  let scale := fun (k : Int) (x : SExp) => if k == 1 then x else sapp "*" [lit k, x]
  for i in [:xs.size] do
    for j in [i+1:xs.size] do
      let mut bounds := #[]
      for pt in points do
        let a := pt[j]! - base[j]!
        let b := pt[i]! - base[i]!
        if a == 0 || b == 0 then continue
        let d := Int.ofNat (Nat.gcd a.natAbs b.natAbs)
        let a := a / d
        let b := b / d
        let offset := a * base[i]! - b * base[j]!
        let diff := fun (v : Array Int) => a * v[i]! - b * v[j]! - offset
        let lo := points.all fun v => diff v ≥ 0
        let hi := points.all fun v => diff v ≤ 0
        unless lo || hi do continue
        let rhs := scale b xs[j]!
        let rhs := if offset == 0 then rhs else sapp "+" [rhs, lit offset]
        let test := sapp (if lo && hi then "=" else if lo then ">=" else "<=") [scale a xs[i]!, rhs]
        unless bounds.contains test do bounds := bounds.push test
      if !bounds.isEmpty then out := out.push (conj bounds)
  out := out.push p.target
  let mut limits := #[]
  for x in xs, b in base do
    let lower := sapp "<=" [lit b, x]
    if lower != p.target then limits := limits.push lower
  return out.push (conj (#[p.target] ++ limits))

/-- Houdini elimination. Start with every available predicate, then remove
    those that fail initiation or preservation even under the conjunction.
    Dropping one predicate can invalidate others, so repeat to a fixed point. -/
private def strengthen (p : Problem) (rules : Array Rule) (facts : Array (Array SExp))
    (pool : Array SExp) : MetaM (Option SExp) := do
  let mut active := pool
  for _ in [:pool.size + 1] do
    if active.isEmpty then return none
    let inv := conj active
    let kept ← active.filterM fun atom => closed p rules facts atom inv
    if kept.size == active.size then
      if ← entails p.columns #[inv] p.target then return some inv
      return none
    active := kept
  return none

def solve (p : Problem) (rules : Array Rule) (facts : Array (Array SExp)) :
    MetaM Response := do
  let points := samples rules facts
  let candidates := templates p points
  let names := p.columns.toList.map (·.name)
  for body in candidates do
    if body != p.target && !(← entails p.columns #[body] p.target) then continue
    if ← closed p rules facts body then
      return .model names body
  let mut pool := #[]
  for body in candidates do
    let atoms := match body with
      | .list (.atom "and" :: xs) => xs
      | _ => [body]
    for atom in atoms do
      if !pool.contains atom && pool.size < 12 then pool := pool.push atom
  if pool.size > 1 then
    if let some inv ← strengthen p rules facts pool then return .model names inv
  return .unknown

end Lithium.Horn.Native
