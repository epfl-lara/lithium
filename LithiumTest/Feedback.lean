import Lithium.Horn

/-! Run Inox against a deliberately over-specific first proposal. The
second answer is available only after a confirmed counterexample has
changed the query. This test does not need Eldarica. -/
namespace FeedbackTest
open Lean Meta Elab Tactic Lithium.Horn

inductive Path where
  | stop
  | cheap (p : Path)
  | expensive (p : Path)

def size : Path → Nat
  | .stop => 0
  | .cheap p | .expensive p => size p + 1

def work : Path → Nat
  | .stop => 1
  | .cheap p => work p + 2
  | .expensive p => work p + 3

theorem recovered (p : Path) : work p ≤ 4 ↔ size p ≤ 1 := by
  run_tac
    let x ← getFVarFromUserName `p
    let root ← getMainGoal
    let target ← root.getType
    let ctx ← mkSimpContext (← `(tactic| simp only [work, size])) false
    let (ms, prob) ← extract x target (← measures x target) ctx.ctx
    let solver : Solver := fun script arity => do
      let body ← if script == prob.script prob.seed then
        pure "(not (= w 4))"
      else if script.contains "(assert (summary 4 1))" then
        pure "(and (<= (+ (* 2 n) 1) w) (<= w (+ (* 3 n) 1)))"
      else
        throwError "Missing concrete tuple from expensive stop in {script}"
      let result := parseResponse s!"sat ((define-fun summary ((w Int) (n Int)) Bool {body}))" arity
      ofExcept result
    let prove ← `(tactic| (intro a; induction a <;> simp only [work, size] at * <;> omega))
    search root x ms prob prove (← `(tactic| omega)) solver

-- A witness to a false *original* claim must satisfy the local hypothesis.
example (p : Path) (h : p = .expensive .stop) : ¬ (work p ≤ 2 * size p + 1) := by
  run_tac
    let root ← getMainGoal
    let some goal := (← root.getType).not? | throwError "Expected a negation"
    let probe ← mkFreshExprSyntheticOpaqueMVar goal
    let .confirmed #[v] ← Lithium.Inox.findCounterexample probe.mvarId! 12
      | throwError "Missing counterexample"
    unless ← isDefEq v (mkApp (mkConst ``Path.expensive) (mkConst ``Path.stop)) do
      throwError "Invalid witness {v}"
  subst p
  decide

end FeedbackTest
