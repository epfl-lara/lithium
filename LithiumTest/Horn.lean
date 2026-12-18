import Lithium.Discover

/-! Offline tests use fixed solver answers so that CI exercises actual
extraction, backtracking and kernel replay without a solver installation. -/
open Lean Meta Elab Tactic Lithium.Horn

namespace HornTest

set_option lithium.horn.unroll 0

#guard (parseResponse "sat ((define-fun summary ((a Int)) Bool true))" 2).isOk == false
#guard (parseResponse "sat ((define-fun summary ((a Int) (a Int)) Bool true))" 2).isOk == false
#guard (parseResponse "sat ((define-fun summary ((a Bool)) Bool true))" 1).isOk == false
#guard (parseResponse "sat ((define-fun summary ((a Int)) Bool true)) garbage" 1).isOk == false

inductive Tree where
  | empty
  | node (left right : Tree)

def nodes : Tree → Nat
  | .empty => 0
  | .node l r => nodes l + nodes r + 1

def visits : Tree → Nat
  | .empty => 1
  | .node l r => visits l + visits r + 1

private def answer (s : String) (arity : Nat) : MetaM Response := do
  match parseResponse s arity with
  | .ok r => return r
  | .error e => throwError e

private def valid := "sat ((define-fun summary ((z Int) (a Int)) Bool
  (and (= (- z (* 2 a)) 1) (>= a 0))))"

elab "tree_test " x:ident mode:str : tactic => withMainContext do
  let root ← getMainGoal
  let input := mkFVar (← elabAsFVar x)
  let target ← root.getType
  let ctx ← mkSimpContext (← `(tactic| simp only [visits, nodes])) false
  let (ms, p) ← extract input target (← measures input target) ctx.ctx
  unless p.rules.size == 2 && p.rules[1]!.children.size == 2 &&
      p.seed[1]!.children.size == 1 do throwError "Wrong arity of the branching clause"
  let solver : Solver := fun script arity => do
    unless script.contains "(summary 1 0)" && script.contains "(>= m_0 0)" &&
        script.contains "(not (= (<= m_0 101) (<= m_1 50)))" do
      throwError "Unexpected base, type guard or query"
    if script == p.script p.rules then
      unless script.contains "(summary c0_0 c0_1)" && script.contains "(summary c1_0 c1_1)" &&
          script.contains "(summary (+ (+ c0_0 c1_0) 1) (+ (+ c0_1 c1_1) 1))" do
        throwError "Missing child correlation"
      if mode.getString == "recover" then return ← answer valid arity
    match mode.getString with
    | "unknown" => answer "unknown" arity
    | "unsafe" => answer "unsat" arity
    | "weak" => answer "sat ((define-fun summary ((z Int) (a Int)) Bool (>= a 0)))" arity
    | _ => answer "sat ((define-fun summary ((z Int) (a Int)) Bool (= z a)))" arity
  let prove ← `(tactic| (intro u; induction u <;> simp only [visits, nodes] at * <;> omega))
  search root input ms p prove (← `(tactic| omega)) solver

theorem recovered (t : Tree) : visits t ≤ 101 ↔ nodes t ≤ 50 := by
  fail_if_success tree_test t "unknown"
  fail_if_success tree_test t "unsafe"
  fail_if_success tree_test t "false"
  fail_if_success tree_test t "weak"
  tree_test t "recover"

-- The recurrence mentions an extra measure absent from the property.
def step : Nat → Int
  | 0 => 2
  | n+1 => step n + 1

def cost : Nat → Int
  | 0 => 0
  | n+1 => cost n + step n

example (n : Nat) : 0 ≤ cost n := by
  run_tac
    let x ← getFVarFromUserName `n
    let goal ← getMainGoal
    let target ← goal.getType
    let ctx ← mkSimpContext (← `(tactic| simp only [step, cost])) false
    let (ms, p) ← extract x target (← measures x target) ctx.ctx
    unless ms.size == 2 && (p.script p.rules).contains "(summary (+ c0_0 c0_1) (+ c0_1 1))" do
      throwError "Expected auxiliary measure step"
    let prove ← `(tactic| (intro k; induction k <;> simp only [step, cost] at * <;> omega))
    search goal x ms p prove (← `(tactic| omega)) (some fun _ arity =>
      answer "sat ((define-fun summary ((c Int) (d Int)) Bool (and (>= c 0) (>= d 2))))" arity)

end HornTest

namespace DiscoveryTest

set_option lithium.horn.unroll 0
set_option lithium.horn.cache false

def fuel : Nat → Nat
  | 0 => 3
  | n+1 => fuel n + 2

-- Exercise both the plain structural proof path and the fallback to
-- native synthesis. Both replacements are re-elaborated by the tactics.
#guard_msgs (drop info) in
example (n : Nat) : fuel n = 2 * n + 3 := by
  lithium? [fuel]

#guard_msgs (drop info) in
example (n : Nat) : fuel n ≤ 17 ↔ n ≤ 7 := by
  lithium? [fuel]

-- The adjacent false threshold has no sufficient inductive predicate.
example : ¬ (∀ n, fuel n ≤ 16 ↔ n ≤ 7) := by
  fail_if_success
    have wrong : ∀ n, fuel n ≤ 16 ↔ n ≤ 7 := by
      intro n
      lithium_horn n [fuel]
  intro h
  have atSeven := (h 7).mpr (by decide)
  exact (by decide : ¬fuel 7 ≤ 16) atSeven

end DiscoveryTest
