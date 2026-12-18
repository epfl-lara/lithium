import Lean
import Lithium.SExp

/-!
# `inox?`: Inox as a counterexample finder for Lean goals

The tactic abstracts the goal and its local context into a closed proposition,
translates the decidable first-order (plus lambdas) fragment to TIP, the
SMT-LIB dialect Inox parses, and asks Inox for a model of the negated goal.
A model is mapped back to Lean terms and re-checked by evaluating the
hypotheses and the goal, so Inox and the translation are not trusted for
counterexamples.

Translation boundary (first version):
* types: `Int`, `Nat` (as `Int` with `≥ 0` guards and datatype invariants),
  `Bool`, `Prop` (as `Bool`), non-indexed inductive types instantiated at
  closed parameters (monomorphised, e.g. `List Int` becomes `List_Int`),
  non-dependent function types;
* terms: logic, linear and nonlinear integer arithmetic (`/`, `%` with
  Lean's Euclidean semantics), `if`, `match` (through the matcher's
  `casesOn` unfolding), constructors, structure projections, typeclass
  methods whose instance reduces to a constructor, lambdas, and calls to
  definitions, which are translated from their `eq_def` equation and
  monomorphised over type and instance arguments;
* type variables of the goal are instantiated with `Int` (a counterexample
  for one instance refutes the polymorphic statement).
Hypotheses outside the fragment are dropped with a note; the evaluation check
then rejects any model that violates them.
-/

open Lean Meta Elab Tactic
open Lithium (SExp sapp parseSExps)

namespace Lithium.Inox

register_option inox.cmd : String := {
  defValue := "inox"
  descr := "command used to run Inox (split on spaces), e.g. `java -jar /path/inox.jar`"
}
register_option inox.args : String := {
  defValue := "--solvers=smt-z3"
  descr := "extra arguments passed to Inox"
}
register_option inox.timeout : Nat := {
  defValue := 10
  descr := "Inox timeout in seconds"
}
register_option inox.rounds : Nat := {
  defValue := 3
  descr := "how many models to try when a model violates a dropped hypothesis"
}
register_option inox.trace : Bool := {
  defValue := false
  descr := "log the generated TIP problem and Inox's raw answer"
}

/-! ## Translation state -/

structure FieldInfo where
  tipName : String
  erased : Bool
  type : Expr
deriving Inhabited

structure CtorInfo where
  tipName : String
  /-- The Lean constructor applied to the inductive's parameters. -/
  leanCtor : Expr
  fields : Array FieldInfo
deriving Inhabited

structure SortInfo where
  tipName : String
  ctors : Array CtorInfo := #[]
  decl : SExp := .atom ""
deriving Inhabited

structure State where
  sorts : Std.HashMap Expr SortInfo := {}
  sortOrder : Array Expr := #[]
  funs : Std.HashMap Expr String := {}
  /-- name, parameters, result sort, body -/
  funDefs : Array (String × List SExp × SExp × SExp) := #[]
  uninterpreted : Array SExp := #[]
  invariants : Array SExp := #[]
  used : Std.HashSet String := {}
  locals : Std.HashMap FVarId String := {}
  notes : Array MessageData := #[]

abbrev M := StateRefT State MetaM

def reserved : List String :=
  ["Int", "Bool", "Real", "true", "false", "not", "and", "or", "xor", "ite", "match", "case",
   "default", "lambda", "forall", "exists", "let", "div", "mod", "abs", "distinct", "choose",
   "assume", "as", "par", "x"]

def sanitize (s : String) : String :=
  let s := s.map fun c => if c.isAlphanum then c else '_'
  if s.isEmpty || s.front.isDigit then "v" ++ s else s

def freshName (base : String) : M String := do
  let base := sanitize base
  let used := (← get).used
  let mut n := base
  let mut i := 1
  while used.contains n || reserved.contains n do
    n := s!"{base}_{i}"
    i := i + 1
  modify fun s => { s with used := s.used.insert n }
  return n

def bindLocal (x : Expr) : M String := do
  let n ← freshName (← x.fvarId!.getUserName).eraseMacroScopes.toString
  modify fun s => { s with locals := s.locals.insert x.fvarId! n }
  return n

def note (m : MessageData) : M Unit :=
  modify fun s => { s with notes := s.notes.push m }

/-! ## Types -/

def isIntTy (ty : Expr) : Bool := ty.isConstOf ``Int
def isNatTy (ty : Expr) : Bool := ty.isConstOf ``Nat

def natGuard (n : SExp) : SExp := sapp ">=" [n, .atom "0"]

/-- A readable name for a monomorphic type. -/
partial def mangle (ty : Expr) : String :=
  match ty.getAppFn with
  | .const n _ =>
    let base := n.components.getLast?.map (·.toString) |>.getD "T"
    let args := ty.getAppArgs.filter (fun a => !a.isSort) |>.map mangle
    "_".intercalate (base :: args.toList)
  | _ => "T"

/-- Types whose Lean representation does not match their meaning (proof fields,
machine integers, opaque runtime types). -/
def unsupportedTypes : List Name :=
  [``String, ``Char, ``Float, ``Float32, ``Array, ``ByteArray, ``Fin, ``BitVec,
   ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64,
   ``Subtype, ``Thunk, ``Task, ``IO.RealWorld]

mutual
partial def transType (ty : Expr) : M SExp := do
  let ty ← whnfR (← instantiateMVars ty)
  if isIntTy ty || isNatTy ty then return .atom "Int"
  if ty.isConstOf ``Bool || ty.isProp then return .atom "Bool"
  if let .forallE _ d b _ := ty then
    if b.hasLooseBVars then throwError "inox?: dependent function type {ty} is not supported"
    if ← isProp d then throwError "inox?: function type taking a proof {ty} is not supported"
    return .list [.atom "=>", ← transType d, ← transType b]
  match ty.getAppFn with
  | .const n _ =>
    if unsupportedTypes.contains n then
      throwError "inox?: values of type {n} are not supported yet"
    if ((← getEnv).find? n matches some (.inductInfo _)) then return .atom (← declareSort ty)
    throwError "inox?: unsupported type {ty}"
  | _ => throwError "inox?: unsupported type {ty}"

partial def declareSort (ty : Expr) : M String := do
  if let some si := (← get).sorts[ty]? then return si.tipName
  if ty.hasFVar || ty.hasMVar then
    throwError "inox?: type {ty} depends on local variables"
  let .const n lvls := ty.getAppFn | throwError "inox?: unsupported type {ty}"
  let iv ← getConstInfoInduct n
  if iv.numIndices != 0 then throwError "inox?: indexed family {n} is not supported"
  let params := ty.getAppArgs
  unless params.size == iv.numParams do throwError "inox?: partially applied type {ty}"
  let name ← freshName (mangle ty)
  modify fun s => { s with sorts := s.sorts.insert ty { tipName := name },
                           sortOrder := s.sortOrder.push ty }
  let mut ctors := #[]
  for c in iv.ctors do
    let cinfo ← getConstInfoCtor c
    let cApp := mkAppN (.const c lvls) params
    let cty ← instantiateForall (cinfo.type.instantiateLevelParams cinfo.levelParams lvls) params
    let cname ← freshName (name ++ "_" ++ c.components.getLast!.toString)
    let fields ← forallTelescopeReducing cty fun xs _ => do
      let mut fs := #[]
      for x in xs do
        let xty ← instantiateMVars (← inferType x)
        if ← isProp xty then
          fs := fs.push { tipName := "", erased := true, type := xty }
        else
          if xty.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then
            throwError "inox?: constructor {c} has a dependent field"
          let fname ← freshName (cname ++ "_" ++ (← x.fvarId!.getUserName).eraseMacroScopes.toString)
          fs := fs.push { tipName := fname, erased := false, type := xty }
      return fs
    ctors := ctors.push { tipName := cname, leanCtor := cApp, fields }
  -- register constructors before translating field types (recursive types)
  modify fun s => { s with sorts := s.sorts.insert ty { tipName := name, ctors } }
  let mut ctorDecls := #[]
  let mut invCases := #[]
  for ci in ctors do
    let mut fds := #[]
    let mut guards := #[]
    for f in ci.fields do
      unless f.erased do
        fds := fds.push (SExp.list [.atom f.tipName, ← transType f.type])
        if isNatTy (← whnfR f.type) then guards := guards.push (natGuard (sapp f.tipName [.atom "x"]))
    ctorDecls := ctorDecls.push (SExp.list (.atom ci.tipName :: fds.toList))
    unless guards.isEmpty do
      invCases := invCases.push (sapp "=>" [sapp ("is-" ++ ci.tipName) [.atom "x"],
        if guards.size == 1 then guards[0]! else sapp "and" guards.toList])
  let decl := SExp.list (.atom name :: ctorDecls.toList)
  modify fun s => { s with sorts := s.sorts.insert ty { tipName := name, ctors, decl } }
  unless invCases.isEmpty do
    let body := if invCases.size == 1 then invCases[0]! else sapp "and" invCases.toList
    let inv := sapp "datatype-invariant" [.atom "x", .atom name, body]
    modify fun s => { s with invariants := s.invariants.push inv }
  return name
end

/-! ## Terms -/

inductive ArgKind | static | erased | value
deriving BEq, Inhabited

def classifyBinder (x : Expr) : MetaM ArgKind := do
  let ty ← inferType x
  if ← isProp ty then return .erased
  if (← forallTelescopeReducing ty fun _ b => pure b.isSort) then return .static
  if (← x.fvarId!.getBinderInfo).isInstImplicit then return .static
  if (← isClass? ty).isSome then return .static
  return .value

def numLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .mdata _ e => numLit? e
  | _ => none

def isArith (α : Expr) : MetaM Bool := do
  let α ← whnfR α
  return isIntTy α || isNatTy α

def arithKind (α : Expr) : MetaM (Option Bool) := do
  let α ← whnfR α
  if isNatTy α then return some true
  if isIntTy α then return some false
  return none

/-- `a - b` on `Nat` truncates at zero. -/
def natSub (a b : SExp) : SExp := sapp "ite" [sapp "<=" [b, a], sapp "-" [a, b], .atom "0"]
/-- Lean's `/` and `%` on `Int` and `Nat` are Euclidean and total (`x / 0 = 0`,
`x % 0 = x`). Inox's `mod` is Euclidean but its `div` truncates, so the
quotient is computed exactly from the remainder. -/
def eMod (a b : SExp) : SExp := sapp "ite" [sapp "=" [b, .atom "0"], a, sapp "mod" [a, b]]
def eDiv (a b : SExp) : SExp :=
  sapp "ite" [sapp "=" [b, .atom "0"], .atom "0", sapp "div" [sapp "-" [a, sapp "mod" [a, b]], b]]

mutual
partial def transExpr (e : Expr) : M SExp := do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => transExpr b
  | .fvar id =>
    match (← get).locals[id]? with
    | some n => return .atom n
    | none =>
      if let some v ← id.getValue? then transExpr v
      else throwError "inox?: unknown local {e}"
  | .lit (.natVal n) => return .atom (toString n)
  | .letE _ _ v b _ => transExpr (b.instantiate1 v)
  | .lam .. => transLambda e
  | .forallE .. => transForall e
  | .proj s i x => transProj s i x
  | .app .. | .const .. => transApp e
  | _ => throwError "inox?: unsupported term {e}"

partial def transLambda (e : Expr) : M SExp :=
  lambdaBoundedTelescope e 1 fun xs body => do
    let x := xs[0]!
    let ty ← inferType x
    if ← isProp ty then throwError "inox?: lambda over a proof is not supported: {e}"
    let n ← bindLocal x
    return .list [.atom "lambda", .list [.list [.atom n, ← transType ty]], ← transExpr body]

partial def transForall (e : Expr) : M SExp := do
  let .forallE _ d b _ := e | unreachable!
  if !b.hasLooseBVars && (← isProp d) then
    return sapp "=>" [← transExpr d, ← transExpr b]
  forallBoundedTelescope e (some 1) fun xs body => do
    let x := xs[0]!
    let ty ← inferType x
    if ← isProp ty then throwError "inox?: dependent implication is not supported: {e}"
    let n ← bindLocal x
    let b ← transExpr body
    let b := if isNatTy (← whnfR ty) then sapp "=>" [natGuard (.atom n), b] else b
    return .list [.atom "forall", .list [.list [.atom n, ← transType ty]], b]

partial def transProj (_s : Name) (i : Nat) (x : Expr) : M SExp := do
  let ty ← whnfR (← inferType x)
  let _ ← declareSort ty
  let some si := (← get).sorts[ty]? | throwError "inox?: projection on {ty}"
  let some f := si.ctors[0]!.fields[i]? | throwError "inox?: bad projection"
  if f.erased then throwError "inox?: projection of a proof field"
  return sapp f.tipName [← transExpr x]

partial def transCases (n : Name) (args : Array Expr) : M SExp := do
  -- Lean compiles wildcard alternatives to sparse cases combinators.
  -- Preserve their branch order and expand the fallback only for omitted
  -- constructors, before unfolding can expose the dependent recursor.
  let sparse ← getSparseCasesOnInfo n
  let indName := (sparse.map (·.indName)).getD n.getPrefix
  let iv ← getConstInfoInduct indName
  let nminors := iv.numCtors
  let majorIdx := iv.numParams + 1 + iv.numIndices
  let arity := (sparse.map (·.arity)).getD (majorIdx + 1 + nminors)
  if args.size < arity then throwError "inox?: partially applied {n}"
  let major := args[majorIdx]!
  let minors := args[majorIdx + 1:arity].toArray
  let extra := args[arity:].toArray
  let m ← transExpr major
  -- the body of minor `i` with its fields bound
  let withMinor {α} (i : Nat) (k : Array Expr → Expr → M α) : M α := do
    let ctor := iv.ctors[i]!
    let nfields := (← getConstInfoCtor ctor).numFields
    let idx := match sparse with
      | none => some i
      | some info => info.insterestingCtors.idxOf? ctor
    let some j := idx | do
      let ty ← whnfR (← inferType major)
      let fn := mkAppN (mkConst ctor ty.getAppFn.constLevels!) args[:iv.numParams]
      let fallback := minors.back!
      return ← forallBoundedTelescope (← inferType fn) nfields fun xs _ => do
        forallBoundedTelescope (← inferType fallback) (some 1) fun proof _ =>
          k xs (mkAppN fallback (proof ++ extra)).headBeta
    let minor := minors[j]!
    forallBoundedTelescope (← inferType minor) (some nfields) fun xs _ =>
      k xs (mkAppN minor (xs ++ extra)).headBeta
  if indName == ``Nat then
    let z ← withMinor 0 fun _ b => transExpr b
    let s ← withMinor 1 fun xs b => do
      let k ← bindLocal xs[0]!
      return sapp "let" [.list [.list [.atom k, sapp "-" [m, .atom "1"]]], ← transExpr b]
    return sapp "ite" [sapp "=" [m, .atom "0"], z, s]
  if indName == ``Bool then
    let f ← withMinor 0 fun _ b => transExpr b
    let t ← withMinor 1 fun _ b => transExpr b
    return sapp "ite" [m, t, f]
  if indName == ``Int then
    let p ← withMinor 0 fun xs b => do
      let k ← bindLocal xs[0]!
      return sapp "let" [.list [.list [.atom k, m]], ← transExpr b]
    let q ← withMinor 1 fun xs b => do
      let k ← bindLocal xs[0]!
      return sapp "let" [.list [.list [.atom k, sapp "-" [sapp "-" [m], .atom "1"]]], ← transExpr b]
    return sapp "ite" [sapp ">=" [m, .atom "0"], p, q]
  let ty ← whnfR (← inferType major)
  let _ ← declareSort ty
  let some si := (← get).sorts[ty]? | throwError "inox?: match on {ty}"
  let mut cases := #[]
  for i in [0:nminors] do
    let ci := si.ctors[i]!
    let c ← withMinor i fun xs b => do
      let mut names := #[]
      for x in xs, f in ci.fields do
        unless f.erased do names := names.push (SExp.atom (← bindLocal x))
      let pat := if names.isEmpty then .atom ci.tipName else .list (.atom ci.tipName :: names.toList)
      return SExp.list [.atom "case", pat, ← transExpr b]
    cases := cases.push c
  return .list (.atom "match" :: m :: cases.toList)

partial def transCtor (e : Expr) (c : ConstructorVal) (args : Array Expr) : M SExp := do
  if args.size < c.numParams + c.numFields then return ← transExpr (← etaExpand e)
  let ty ← whnfR (← inferType (mkAppN e.getAppFn args[:c.numParams + c.numFields]))
  let _ ← declareSort ty
  let some si := (← get).sorts[ty]? | throwError "inox?: constructor of {ty}"
  let ci := si.ctors[c.cidx]!
  let mut fs := #[]
  for f in ci.fields, j in [0:c.numFields] do
    unless f.erased do fs := fs.push (← transExpr args[c.numParams + j]!)
  let r := sapp ci.tipName fs.toList
  applyExtra r args[c.numParams + c.numFields:].toArray

partial def applyExtra (f : SExp) (extra : Array Expr) : M SExp := do
  let mut r := f
  for a in extra do r := sapp "@" [r, ← transExpr a]
  return r

/-- Open the binders of `ty`, instantiating the static ones with `statics`. -/
partial def instTelescope {α} (ty : Expr) (kinds : List ArgKind) (statics : List Expr)
    (acc : Array Expr) (k : Array Expr → Expr → M α) : M α := do
  match kinds with
  | [] => k acc ty
  | kd :: ks =>
    match ← whnf ty with
    | .forallE n d b bi =>
      if kd == .static then
        instTelescope (b.instantiate1 statics.head!) ks statics.tail acc k
      else
        withLocalDecl n bi d fun x => instTelescope (b.instantiate1 x) ks statics (acc.push x) k
    | ty =>
      -- a point-free equation `f = g`: apply both sides to the next argument
      let some (fT, l, r) := ty.eq? | throwError "inox?: expected a function type, got {ty}"
      let .forallE n d _ bi ← whnf fT | throwError "inox?: expected a function type, got {fT}"
      if kd == .static then
        let s := statics.head!
        instTelescope (← mkEq (mkApp l s).headBeta (mkApp r s).headBeta) ks statics.tail acc k
      else
        withLocalDecl n bi d fun x => do
          instTelescope (← mkEq (mkApp l x).headBeta (mkApp r x).headBeta) ks statics (acc.push x) k

/-- Translate a call to a definition, monomorphised over its static arguments. -/
partial def transCall (e : Expr) (n : Name) (lvls : List Level) (args : Array Expr) : M SExp := do
  let cinfo ← getConstInfo n
  let fty ← instantiateForall (cinfo.instantiateTypeLevelParams lvls) #[]
  let kinds ← forallTelescopeReducing fty fun xs _ => xs.mapM fun x => do return (← classifyBinder x)
  if args.size < kinds.size then return ← transExpr (← etaExpand e)
  let mut statics := #[]
  let mut vals := #[]
  for k in kinds, a in args do
    match k with
    | .static =>
      if a.hasFVar then throwError "inox?: {n} is applied to a non-closed type or instance {a}"
      statics := statics.push a
    | .value => vals := vals.push a
    | .erased => pure ()
  let key := mkAppN (.const n lvls) statics
  let name ← match (← get).funs[key]? with
    | some nm => pure nm
    | none => defineFun key n lvls kinds statics
  let call := sapp name (← vals.toList.mapM transExpr)
  applyExtra call args[kinds.size:].toArray

partial def defineFun (key : Expr) (n : Name) (lvls : List Level) (kinds : Array ArgKind)
    (statics : Array Expr) : M String := do
  let name ← freshName (mangle key)
  modify fun s => { s with funs := s.funs.insert key name }
  let eqn? ← try getUnfoldEqnFor? n (nonRec := true) catch _ => pure none
  let src ← match eqn? with
    | some eqn => pure ((← getConstInfo eqn).instantiateTypeLevelParams lvls)
    | none => pure ((← getConstInfo n).instantiateTypeLevelParams lvls)
  instTelescope src kinds.toList statics.toList #[] fun xs body => do
    let mut params := #[]
    for k in kinds.filter (· != .static), x in xs do
      if k == .value then
        let pn ← bindLocal x
        params := params.push (SExp.list [.atom pn, ← transType (← inferType x)])
    match eqn? with
    | some _ =>
      let some (_, lhs, rhs) := body.eq? | throwError "inox?: unexpected equation for {n}"
      let rs ← transType (← inferType lhs)
      let b ← transExpr rhs
      modify fun s => { s with funDefs := s.funDefs.push (name, params.toList, rs, b) }
    | none =>
      -- no equation: an uninterpreted function (models are re-checked by evaluation)
      note m!"{n} has no equation lemma; treated as uninterpreted"
      let rs ← transType body
      let decl := sapp "declare-fun" [.atom name, .list (params.toList.map fun
        | .list [_, t] => t | t => t), rs]
      modify fun s => { s with uninterpreted := s.uninterpreted.push decl }
  return name

partial def transApp (e : Expr) : M SExp := do
  let e := e.headBeta
  let f := e.getAppFn
  let args := e.getAppArgs
  match f with
  | .fvar _ =>
    if args.isEmpty then return ← transExpr f
    applyExtra (← transExpr f) args
  | .const n lvls => transConst e n lvls args
  | .lam .. => transExpr e  -- unreachable after headBeta
  | _ => throwError "inox?: unsupported application {e}"

partial def transConst (e : Expr) (n : Name) (lvls : List Level) (args : Array Expr) : M SExp := do
  let t := transExpr
  let bin (op : String) (a b : Expr) : M SExp := do return sapp op [← t a, ← t b]
  match n, args with
  | ``True, #[] => return .atom "true"
  | ``False, #[] => return .atom "false"
  | ``Bool.true, #[] => return .atom "true"
  | ``Bool.false, #[] => return .atom "false"
  | ``Not, #[a] => return sapp "not" [← t a]
  | ``And, #[a, b] => bin "and" a b
  | ``Or, #[a, b] => bin "or" a b
  | ``Iff, #[a, b] => bin "=" a b
  | ``Eq, #[_, a, b] => bin "=" a b
  | ``Ne, #[_, a, b] => return sapp "not" [← bin "=" a b]
  | ``ite, #[_, c, _, a, b] => return sapp "ite" [← t c, ← t a, ← t b]
  | ``dite, #[_, c, _, a, b] =>
    let pa := mkApp2 (.const ``sorryAx [.zero]) c (toExpr false)
    let pb := mkApp2 (.const ``sorryAx [.zero]) (mkNot c) (toExpr false)
    return sapp "ite" [← t c, ← t (mkApp a pa).headBeta, ← t (mkApp b pb).headBeta]
  | ``Decidable.decide, #[p, _] => t p
  | ``Exists, #[_, p] =>
    let p ← whnfR p
    unless p.isLambda do return ← t (← etaExpand p)
    lambdaBoundedTelescope p 1 fun xs body => do
      let x := xs[0]!
      let ty ← inferType x
      let nm ← bindLocal x
      let b ← t body
      let b := if isNatTy (← whnfR ty) then sapp "and" [natGuard (.atom nm), b] else b
      return .list [.atom "exists", .list [.list [.atom nm, ← transType ty]], b]
  | ``Membership.mem, #[α, γ, _, c, a] =>
    -- `a ∈ l` on lists, through the Boolean `List.elem`
    let γ ← whnfR γ
    if γ.isAppOf ``List then
      let (l, x) := if (← isDefEq (← inferType c) γ) then (c, a) else (a, c)
      let _ := α
      return sapp "=" [← t (← mkAppM ``List.elem #[x, l]), .atom "true"]
    transGeneric e n lvls args
  | ``and, #[a, b] => bin "and" a b
  | ``or, #[a, b] => bin "or" a b
  | ``not, #[a] => return sapp "not" [← t a]
  | ``xor, #[a, b] => return sapp "not" [← bin "=" a b]
  | ``bne, #[_, _, a, b] => return sapp "not" [← bin "=" a b]
  | ``BEq.beq, #[_, _, a, b] => bin "=" a b
  | ``Nat.zero, #[] => return .atom "0"
  | ``Nat.succ, #[a] => return sapp "+" [← t a, .atom "1"]
  | ``OfNat.ofNat, #[α, k, _] =>
    if (← isArith α) then
      if let some v := numLit? k then return .atom (toString v)
    transGeneric e n lvls args
  | ``Int.ofNat, #[a] => t a
  | ``Int.negSucc, #[a] => return sapp "-" [sapp "-" [← t a], .atom "1"]
  | ``NatCast.natCast, #[_, _, a] => t a
  | ``Nat.cast, #[_, _, a] => t a
  | ``IntCast.intCast, #[α, _, a] => if (← isArith α) then t a else transGeneric e n lvls args
  | ``Int.toNat, #[a] => do let a ← t a; return sapp "ite" [sapp ">=" [a, .atom "0"], a, .atom "0"]
  | ``Int.natAbs, #[a] => do let a ← t a; return sapp "ite" [sapp ">=" [a, .atom "0"], a, sapp "-" [a]]
  | ``Neg.neg, #[α, _, a] => if (← isArith α) then return sapp "-" [← t a] else transGeneric e n lvls args
  | ``Int.neg, #[a] => return sapp "-" [← t a]
  | ``HAdd.hAdd, #[α, _, _, _, a, b] | ``Add.add, #[α, _, a, b] =>
    if (← isArith α) then bin "+" a b else transGeneric e n lvls args
  | ``HMul.hMul, #[α, _, _, _, a, b] | ``Mul.mul, #[α, _, a, b] =>
    if (← isArith α) then bin "*" a b else transGeneric e n lvls args
  | ``HSub.hSub, #[α, _, _, _, a, b] | ``Sub.sub, #[α, _, a, b] =>
    match ← arithKind α with
    | some true => return natSub (← t a) (← t b)
    | some false => bin "-" a b
    | none => transGeneric e n lvls args
  | ``HDiv.hDiv, #[α, _, _, _, a, b] | ``Div.div, #[α, _, a, b] =>
    if (← isArith α) then return eDiv (← t a) (← t b) else transGeneric e n lvls args
  | ``HMod.hMod, #[α, _, _, _, a, b] | ``Mod.mod, #[α, _, a, b] =>
    if (← isArith α) then return eMod (← t a) (← t b) else transGeneric e n lvls args
  | ``Nat.add, #[a, b] | ``Int.add, #[a, b] => bin "+" a b
  | ``Nat.mul, #[a, b] | ``Int.mul, #[a, b] => bin "*" a b
  | ``Int.sub, #[a, b] => bin "-" a b
  | ``Nat.sub, #[a, b] => return natSub (← t a) (← t b)
  | ``Nat.div, #[a, b] | ``Int.ediv, #[a, b] => return eDiv (← t a) (← t b)
  | ``Nat.mod, #[a, b] | ``Int.emod, #[a, b] => return eMod (← t a) (← t b)
  | ``LE.le, #[α, _, a, b] => if (← isArith α) then bin "<=" a b else transGeneric e n lvls args
  | ``LT.lt, #[α, _, a, b] => if (← isArith α) then bin "<" a b else transGeneric e n lvls args
  | ``GE.ge, #[α, _, a, b] => if (← isArith α) then bin ">=" a b else transGeneric e n lvls args
  | ``GT.gt, #[α, _, a, b] => if (← isArith α) then bin ">" a b else transGeneric e n lvls args
  | ``Nat.le, #[a, b] | ``Int.le, #[a, b] => bin "<=" a b
  | ``Nat.lt, #[a, b] | ``Int.lt, #[a, b] => bin "<" a b
  | ``Max.max, #[α, _, a, b] =>
    if (← isArith α) then do
      let a ← t a; let b ← t b; return sapp "ite" [sapp "<=" [a, b], b, a]
    else transGeneric e n lvls args
  | ``Min.min, #[α, _, a, b] =>
    if (← isArith α) then do
      let a ← t a; let b ← t b; return sapp "ite" [sapp "<=" [a, b], a, b]
    else transGeneric e n lvls args
  | _, _ => transGeneric e n lvls args

partial def transGeneric (e : Expr) (n : Name) (lvls : List Level) (args : Array Expr) : M SExp := do
  if ← isMatcher n then
    let v ← instantiateValueLevelParams (← getConstInfo n) lvls
    return ← transExpr (v.beta args)
  if isCasesOnRecursor (← getEnv) n || (← getSparseCasesOnInfo n).isSome then
    return ← transCases n args
  match ← getConstInfo n with
  | .ctorInfo c => transCtor e c args
  | _ =>
    if (← getProjectionFnInfo? n).isSome then
      if let some e' ← unfoldProjInst? e then return ← transExpr e'.headBeta
      if let some e' ← unfoldDefinition? e then return ← transExpr e'.headBeta
    -- class method applied to an instance that is not a constructor yet
    if let some e' ← unfoldProjInst? e then return ← transExpr e'.headBeta
    -- instances and reducible wrappers: unfold instead of translating
    if (← isInstance n) || (← getReducibilityStatus n) == .reducible then
      if let some e' ← unfoldDefinition? e then return ← transExpr e'.headBeta
    if (← inferType e).isSort then throwError "inox?: unexpected type {e}"
    transCall e n lvls args
end

/-! ## Models back to Lean -/

def parseInt? (s : SExp) : Option Int :=
  match s with
  | .atom a => a.toInt?
  | .list [.atom "-", .atom a] => a.toNat?.map (- ·)
  | _ => none

partial def fromModel (ty : Expr) (v : SExp) (env : List (String × Expr) := []) : M Expr := do
  let ty ← whnfR (← instantiateMVars ty)
  -- expressions that can appear inside function models
  match v with
  | .atom a =>
    if let some (_, x) := env.find? (·.1 == a) then return x
  | .list [.atom "ite", c, a, b] =>
    let c ← fromModel (.sort .zero) c env
    let a ← fromModel ty a env
    let b ← fromModel ty b env
    if c.isConstOf ``True || a == b then return a
    if c.isConstOf ``False then return b
    return ← mkAppOptM ``ite #[ty, c, none, a, b]
  | .list [.atom "=", a, b] =>
    -- the type of `a` is that of a lambda parameter or a literal
    let aTy ← match a, b with
      | .atom x, _ | _, .atom x => match env.find? (·.1 == x) with
        | some (_, e) => inferType e
        | none => pure (mkConst ``Int)
      | _, _ => pure (mkConst ``Int)
    return ← mkEq (← fromModel aTy a env) (← fromModel aTy b env)
  | .list [.atom "and", a, b] =>
    return mkAnd (← fromModel (.sort .zero) a env) (← fromModel (.sort .zero) b env)
  | .list [.atom "lambda", .list [.list [.atom x, _]], body] =>
    let .forallE bn d b _ := ty | throwError "inox?: lambda model for non-function type {ty}"
    return ← withLocalDeclD bn d fun xv => do
      mkLambdaFVars #[xv] (← fromModel b body ((x, xv) :: env))
  | _ => pure ()
  if isIntTy ty then
    if let some i := parseInt? v then return toExpr i
  if isNatTy ty then
    if let some i := parseInt? v then return toExpr i.toNat
  if ty.isConstOf ``Bool then
    if v == .atom "true" then return toExpr true
    if v == .atom "false" then return toExpr false
  if ty.isProp then
    if v == .atom "true" then return mkConst ``True
    if v == .atom "false" then return mkConst ``False
  if let some si := (← get).sorts[ty]? then
    let (c, fargs) := match v with
      | .atom c => (c, [])
      | .list (.atom c :: as) => (c, as)
      | _ => ("", [])
    if let some ci := si.ctors.find? (·.tipName == c) then
      let vals := ci.fields.filter (!·.erased)
      if ci.fields.any (·.erased) then
        throwError "inox?: cannot rebuild constructor {ci.leanCtor} with proof fields"
      let mut xs := #[]
      for f in vals, a in fargs do
        xs := xs.push (← fromModel f.type a env)
      return mkAppN ci.leanCtor xs
  throwError "inox?: cannot read model value {v} at type {ty}"

/-! ## Running Inox -/

def runInox (script : String) (maxUnroll : Option Nat := none) : MetaM (String × String) := do
  let opts ← getOptions
  let cmd := (inox.cmd.get opts).splitOn " " |>.filter (· ≠ "")
  let extra := (inox.args.get opts).splitOn " " |>.filter (· ≠ "")
  let extra := match maxUnroll with
    | none => extra
    | some depth =>
      (extra.filter fun arg => arg != "--unroll-bound" && !arg.startsWith "--unroll-bound=") ++
        [s!"--unroll-bound={depth}"]
  let (h, path) ← IO.FS.createTempFile
  let args := cmd.tail ++ extra ++
    [s!"--timeout={inox.timeout.get opts}", "--model-format=smtlib", path.toString]
  try
    h.putStr script
    h.flush
    let out ← IO.Process.output { cmd := cmd.headD "inox", args := args.toArray }
    return (out.stdout, out.stderr)
  finally
    IO.FS.removeFile path

/-- Parse Inox's machine-readable answer: `sat` followed by a
`((x v) ...)` model, `unsat`, or `unknown`. -/
def parseAnswer (out : String) : Except String (String × List (String × SExp)) := do
  let lines := out.splitOn "\n" |>.map (fun l => l.trimAscii.toString)
  let some i := lines.findIdx? (fun l => l == "sat" || l == "unsat" || l == "unknown")
    | .error "no answer"
  let ans := lines[i]!
  if ans != "sat" then return (ans, [])
  let rest := "\n".intercalate (lines.drop (i + 1))
  let es ← parseSExps rest
  let ms ← match (es[0]? : Option SExp) with
    | some (.list ms) => pure ms
    | _ => .error "missing model"
  let ms ← ms.mapM fun
    | .list [.atom x, v] => pure (x, v)
    | m => .error s!"bad model entry {m}"
  return ("sat", ms)

unsafe def evalBoolImpl (e : Expr) : MetaM Bool := Meta.evalExpr Bool (mkConst ``Bool) e
@[implemented_by evalBoolImpl] opaque evalBool (e : Expr) : MetaM Bool

partial def isCtorValue (e : Expr) : MetaM Bool := do
  if e.isRawNatLit then return true
  if let some _ := e.int? then return true
  if let some _ := e.nat? then return true
  let .const c _ := e.getAppFn | return false
  let some (.ctorInfo ci) := (← getEnv).find? c | return false
  e.getAppArgs[ci.numParams:].toArray.allM fun a => do
    if (← isProp (← inferType a)) then return true  -- proof fields
    isCtorValue a

/-- Evaluate a closed proposition: through its `Decidable` instance, or for an
equation without one, by normalising both sides. -/
partial def evalProp? (p : Expr) : MetaM (Option Bool) := do
  try
    let d ← mkDecide p
    let d ← instantiateMVars d
    return some (← evalBool d)
  catch _ =>
    if let some q := p.not? then return (← evalProp? q).map (!·)
    let some (_, a, b) := p.eq? | return none
    let a ← withTransparency .all <| reduce a (skipTypes := true)
    let b ← withTransparency .all <| reduce b (skipTypes := true)
    if ← isDefEq a b then return some true
    if (← isCtorValue a) && (← isCtorValue b) then return some false
    return none

/-! ## The tactic -/

/-- Introduce the binders of a closed goal: type variables become `Int`,
instances are synthesised, propositions become hypotheses and the rest
become variables. -/
partial def introAll (p : Expr) (vars hyps : Array Expr)
    (k : Array Expr → Array Expr → Expr → M α) : M α := do
  let p ← whnfR (← instantiateMVars p)
  match p with
  | .forallE n d b bi =>
    if (← forallTelescopeReducing d fun _ r => pure r.isSort) then
      if d.isSort then return ← introAll (b.instantiate1 (mkConst ``Int)) vars hyps k
      throwError "inox?: higher-kinded type variable {n}"
    if bi.isInstImplicit || (← isClass? d).isSome then
      let inst ← synthInstance d
      return ← introAll (b.instantiate1 inst) vars hyps k
    withLocalDecl n bi d fun x => do
      if ← isProp d then introAll (b.instantiate1 x) vars (hyps.push x) k
      else introAll (b.instantiate1 x) (vars.push x) hyps k
  | _ => k vars hyps p

inductive CounterexampleResult where
  /-- Values in the order of the data binders after type specialization. -/
  | confirmed (values : Array Expr)
  | unconfirmed
  | noModel
  | unknown

private def search (g : MVarId) (maxUnroll : Option Nat) (report : Bool) :
    MetaM CounterexampleResult := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let fvars := lctx.getFVars.filter fun x => !(lctx.get! x.fvarId!).isImplementationDetail
  let closed ← mkForallFVars fvars target
  let opts ← getOptions
  let act : M (CounterexampleResult × Option MessageData) := introAll closed #[] #[] fun vars hyps goal => do
    let mut consts := #[]
    for x in vars do
      let ty ← inferType x
      let n ← bindLocal x
      let s ← transType ty
      consts := consts.push (sapp "declare-const" [.atom n, s])
      if isNatTy (← whnfR ty) then consts := consts.push (sapp "assert" [natGuard (.atom n)])
    let mut asserts := #[]
    let mut dropped := #[]
    for h in hyps do
      let st ← get
      try
        asserts := asserts.push (sapp "assert" [← transExpr (← inferType h)])
      catch ex =>
        set st
        dropped := dropped.push h
        note m!"dropped hypothesis {← ppExpr (← inferType h)}: {← ex.toMessageData.toString}"
    let g ← transExpr goal
    let st ← get
    let mut script := #[]
    unless st.sortOrder.isEmpty do
      let decls := st.sortOrder.toList.map fun ty => st.sorts[ty]!.decl
      script := script.push (sapp "declare-datatypes" [.list [], .list decls])
    script := script ++ st.invariants ++ st.uninterpreted
    unless st.funDefs.isEmpty do
      let sigs := st.funDefs.toList.map fun (n, ps, r, _) => SExp.list [.atom n, .list ps, r]
      let bodies := st.funDefs.toList.map (·.2.2.2)
      script := script.push (sapp "define-funs-rec" [.list sigs, .list bodies])
    script := script ++ consts ++ asserts
    script := script.push (sapp "assert" [sapp "not" [g]])
    let notes := (← get).notes
    let notesMsg := if notes.isEmpty then m!"" else
      m!"\nTranslation notes:\n" ++ MessageData.joinSep (notes.toList.map (m!"  " ++ ·)) "\n"
    -- Ask Inox; when a model is rejected by evaluation (it violates a dropped
    -- hypothesis), block it and ask again.
    let mut blocked : Array SExp := #[]
    let mut rejected : Array MessageData := #[]
    for _ in [0:inox.rounds.get opts] do
      let full := script ++ blocked |>.push (.list [.atom "check-sat"])
      let text := "\n".intercalate (full.toList.map toString) ++ "\n"
      if inox.trace.get opts then logInfo m!"TIP problem:\n{text}"
      let (out, err) ← runInox text maxUnroll
      if inox.trace.get opts then logInfo m!"Inox output:\n{out}\n{err}"
      let (ans, model) ← match parseAnswer out with
        | .ok r => pure r
        | .error msg => throwError "inox?: could not read Inox's answer ({msg}):\n{out}\n{err}"
      let rejMsg := if rejected.isEmpty then m!"" else
        m!"\nRejected models:\n" ++ MessageData.joinSep rejected.toList "\n"
      match ans with
      | "unsat" =>
        if report then
          if rejected.isEmpty then
            logInfo (m!"Inox found no counterexample: the goal holds, assuming the translation is faithful" ++
              (if dropped.isEmpty then m!"" else m!" (some hypotheses were dropped, so this is only a hint)") ++
              "." ++ notesMsg)
          else
            logInfo m!"Inox found no counterexample that satisfies the dropped hypotheses."
        return (.noModel, none)
      | "unknown" =>
        if report then
          logWarning (m!"Inox found no counterexample within the timeout. The goal may need induction, which unrolling alone does not provide." ++ rejMsg ++ notesMsg)
        return (.unknown, none)
      | _ => pure ()
      let mut vals := #[]
      let mut lines := #[]
      let mut eqs := #[]
      for x in vars do
        let n := (← get).locals[x.fvarId!]!
        let v ← match model.find? (·.1 == n) with
          | some (_, v) =>
            eqs := eqs.push (sapp "=" [.atom n, v])
            fromModel (← inferType x) v
          | none => pure (← mkArbitrary (← inferType x))
        vals := vals.push v
        lines := lines.push m!"  {(← x.fvarId!.getUserName).eraseMacroScopes} := {← ppExpr v}"
      let inst (e : Expr) := e.replaceFVars vars vals
      let mut check := #[]
      for h in hyps do
        let r ← evalProp? (inst (← inferType h))
        check := check.push (← inferType h, r)
      let gr ← evalProp? (inst goal)
      let confirmed := gr == some false && check.all (·.2 == some true)
      let violated := check.filter (·.2 == some false)
      let modelMsg := MessageData.joinSep lines.toList "\n"
      if !violated.isEmpty && !(toString eqs).contains "lambda" then
        let violatedPP ← violated.mapM fun (p, _) => ppExpr p
        rejected := rejected.push (modelMsg ++ m!"\n    (violates {violatedPP})")
        blocked := blocked.push (sapp "assert" [sapp "not" [sapp "and" (eqs.toList ++ [.atom "true"])]])
        continue
      let violatedPP ← violated.mapM fun (p, _) => ppExpr p
      let status :=
        if confirmed then m!"Confirmed by evaluation: the hypotheses hold and the goal is false."
        else if gr == some true then m!"Not confirmed: the goal evaluates to true on this model (translation mismatch)."
        else if !violated.isEmpty then
          m!"Not confirmed: the model violates {violatedPP}."
        else m!"Not checked: some propositions could not be evaluated."
      let result := if confirmed then .confirmed vals else .unconfirmed
      let message := m!"Inox found a counterexample:\n" ++ modelMsg ++ "\n" ++ status ++ notesMsg
      return (result, if report then some message else none)
    if report then
      logWarning (m!"inox?: every model Inox proposed violated a dropped hypothesis." ++
        m!"\nRejected models:\n" ++ MessageData.joinSep rejected.toList "\n" ++ notesMsg)
    return (.unconfirmed, none)
  let (result, message) ← act.run' {}
  if let some msg := message then throwError msg
  return result
where
  mkArbitrary (ty : Expr) : MetaM Expr := do
    let inst ← synthInstance (mkApp (mkConst ``Inhabited [← getLevel ty]) ty)
    return mkApp2 (mkConst ``Inhabited.default [← getLevel ty]) ty inst

/-- Search for a counterexample using at most `maxUnroll` Inox unfolding steps.
An unsuccessful bounded search supplies no Lean proof. Translation and solver
errors propagate to the caller. -/
def findCounterexample (goal : MVarId) (maxUnroll : Nat) : MetaM CounterexampleResult :=
  search goal (some maxUnroll) false

def inoxCheck (goal : MVarId) : MetaM Unit :=
  discard <| search goal none true

/-- `inox?` asks Inox for a counterexample to the goal. It fails with the
counterexample (checked by evaluation) if it finds one, and otherwise leaves
the goal unchanged. -/
elab "inox?" : tactic => do
  inoxCheck (← getMainGoal)

end Lithium.Inox
