import Lithium.Horn.Encode

/-! External Horn models are untrusted suggestions. Reconstruct only a small
integer language, resolving formal parameters by position. -/
open Lean Meta

namespace Lithium.Horn

inductive Response where
  | model (args : List String) (body : SExp)
  | unsafeQuery
  | unknown
  deriving Repr

def parseResponse (text : String) (arity : Nat) : Except String Response := do
  match ← parseSExps text with
  | #[.atom "unknown"] => return .unknown
  | #[.atom "unsat"] => return .unsafeQuery
  | #[.atom "sat", .list [.list [.atom "define-fun", .atom "summary",
      .list args, .atom "Bool", body]]] =>
    let names ← args.mapM fun
      | .list [.atom x, .atom "Int"] => pure x
      | _ => throw "Expected an Int parameter"
    unless names.length == arity && names.eraseDups.length == arity do
      throw "Wrong number of distinct summary arguments"
    return .model names body
  | _ => throw s!"Unexpected Horn model: {text.take 500}"

-- Resolve formal arguments by position. Never elaborate solver text as Lean code.
mutual
partial def arithmetic (env : List (String × Expr)) : SExp → MetaM Expr
  | .atom s => do
    if let some x := env.lookup s then return x
    if let some n := s.toNat? then return mkIntLit n
    throwError "Unknown arithmetic symbol {s}"
  | .list [.atom "ite", c, t, e] => do
    mkAppM ``ite #[← predicate env c, ← arithmetic env t, ← arithmetic env e]
  | .list [.atom "-", a] => do mkAppM ``Neg.neg #[← arithmetic env a]
  | .list [.atom op, a, b] => do
    let f ← match op with
      | "+" => pure ``HAdd.hAdd
      | "-" => pure ``HSub.hSub
      | "*" => pure ``HMul.hMul
      | _ => throwError "Unsupported operator {op}"
    mkAppM f #[← arithmetic env a, ← arithmetic env b]
  | x => throwError "Unsupported expression {x}"

partial def predicate (env : List (String × Expr)) : SExp → MetaM Expr
  | .atom "true" => return mkConst ``True
  | .atom "false" => return mkConst ``False
  | .atom s => do
    let some x := env.lookup s | throwError "Unknown Boolean {s}"
    unless (← inferType x).isConstOf ``Bool do throwError "Expected Bool"
    mkEq x (mkConst ``Bool.true)
  | .list [.atom "=>", a, b] => do mkArrow (← predicate env a) (← predicate env b)
  | .list [.atom "not", p] => do return mkNot (← predicate env p)
  | .list (.atom op :: xs) => do
    if op == "and" || op == "or" then
      let p :: ps ← xs.mapM (predicate env) | throwError "Empty connective"
      return ps.foldl (if op == "and" then mkAnd else mkOr) p
    let [x, y] := xs | throwError "Expected two operands for {op}"
    if op == "=" then
      try
        return mkIff (← predicate env x) (← predicate env y)
      catch _ => pure ()
    let a ← arithmetic env x
    let b ← arithmetic env y
    match op with
    | "=" => mkEq a b
    | "<=" => mkAppM ``LE.le #[a, b]
    | ">=" => mkAppM ``LE.le #[b, a]
    | "<" => mkAppM ``LT.lt #[a, b]
    | ">" => mkAppM ``LT.lt #[b, a]
    | _ => throwError "Unsupported comparison {op}"
  | x => throwError "Unsupported predicate {x}"

end

/-- Interpret subtraction over Int even when the input measures return Nat. -/
def candidate (input : Expr) (ms : Array Expr) (args : List String) (body : SExp) :
    MetaM Expr := do
  let cast := mkApp2 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt)
  let terms ← ms.mapM fun m => do
    return if (← inferType m).isConstOf ``Nat then mkApp cast m else m
  mkForallFVars #[input] (← predicate (args.zip terms.toList) body)

end Lithium.Horn
