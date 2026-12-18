import Lithium.Discover

/-! Lean adaptation of Bolts expression-compiler/ExpressionCompiler.scala.
See README.md for changes and LICENSE for the upstream Apache 2.0 license. -/
namespace Bolts.Compiler

abbrev Value := Int32
abbrev Env := String → Value
abbrev Stack := List Value

inductive Binary where
  | minus | plus | times

def Binary.apply : Binary → Value → Value → Value
  | .minus => (· - ·)
  | .plus => (· + ·)
  | .times => (· * ·)

inductive Unary where
  | negate | bitwiseNot

def Unary.apply : Unary → Value → Value
  | .negate => (- ·)
  | .bitwiseNot => (~~~ ·)

inductive Expr where
  | var (name : String)
  | const (v : Value)
  | bin (l : Expr) (op : Binary) (r : Expr)
  | unary (op : Unary) (e : Expr)

def eval (env : Env) : Expr → Value
  | .var name => env name
  | .const v => v
  | .bin l op r => op.apply (eval env l) (eval env r)
  | .unary op e => op.apply (eval env e)

inductive Instr where
  | push (v : Value)
  | load (name : String)
  | bin (op : Binary)
  | unary (op : Unary)

abbrev Code := List Instr

def run (env : Env) : Code → Stack → Option Stack
  | [], s => some s
  | .push v :: bs, s => run env bs (v :: s)
  | .load name :: bs, s => run env bs (env name :: s)
  | .bin op :: bs, y :: x :: s => run env bs (op.apply x y :: s)
  | .unary op :: bs, x :: s => run env bs (op.apply x :: s)
  | _, _ => none

def compile : Expr → Code
  | .var name => [.load name]
  | .const v => [.push v]
  | .bin l op r => compile l ++ (compile r ++ [.bin op])
  | .unary op e => compile e ++ [.unary op]

def sample : Expr :=
  .bin (.bin (.var "x") .times (.var "y")) .plus
    (.bin (.bin (.var "y") .times (.var "z")) .plus (.bin (.var "x") .times (.var "z")))

def sampleEnv : Env
  | "x" => 3
  | "y" => 4
  | "z" => 5
  | _ => 0

#guard eval sampleEnv sample == 47
#guard run sampleEnv (compile sample) [] == some [47]
#guard run sampleEnv [.push 3, .push 5, .bin .minus] [] == some [-2]
#guard run sampleEnv [.bin .minus] [3] == none
#guard run sampleEnv [.unary .negate] [] == none

set_option lithium.horn.cache false
set_option lithium.horn.unroll 0

-- No previously proved compiler lemma is available to this search.
theorem closed (env : Env) (e : Expr) :
    run env (compile e) [] = some [eval env e] := by
  lithium?

theorem correct (env : Env) (e : Expr) (bs : Code) (s : Stack) :
    run env (compile e ++ bs) s = run env bs (eval env e :: s) := by
  lithium?

-- Controls for the induction experiment. Each restricted motive leaves a
-- recursive call on the wrong suffix or the wrong stack in the binary case.
example (env : Env) (e : Expr) (bs : Code) (s : Stack) :
    run env (compile e ++ bs) s = run env bs (eval env e :: s) := by
  fail_if_success (induction e <;> simp_all [eval, compile, run] <;> done)
  fail_if_success (induction e generalizing bs <;> simp_all [eval, compile, run] <;> done)
  fail_if_success (induction e generalizing s <;> simp_all [eval, compile, run] <;> done)
  exact correct env e bs s

end Bolts.Compiler
