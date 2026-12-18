import Lithium.Horn
import LithiumBench

/-!
Lean-only Horn examples. Inox optionally supplies counterexamples.
Use `set_option lithium.horn.trace true` to inspect the queries and feedback.
-/
namespace HornExamples
open LithiumBench

def emitted (t : Tree Unit) := len (flatten t)
def visits : Tree Unit → Nat
  | .nil => 1
  | .node l _ r => visits l + visits r + 1

private theorem lenCat (xs ys : List Unit) : len (cat xs ys) = len xs + len ys := by
  induction xs with
  | nil => simp [cat, len]
  | cons _ _ ih => simp [cat, len, ih, Nat.succ_add]

-- A linearized clause can suggest a lemma for the full binary recursion.
theorem capacity (t : Tree Unit) : visits t ≤ 101 ↔ emitted t ≤ 50 := by
  lithium_horn t [visits, emitted, len, flatten, lenCat]

def fuel : Nat → Nat
  | 0 => 3
  | n+1 => fuel n + 2

theorem fuelCap (n : Nat) : fuel n ≤ 17 ↔ n ≤ 7 := by
  lithium_horn n [fuel]

-- Both guards refer to the same element of the list.
def positives : List Int → Int
  | [] => 0
  | x::xs => if 0 < x then positives xs + 1 else positives xs

def nonpositives : List Int → Int
  | [] => 0
  | x::xs => if x ≤ 0 then nonpositives xs + 1 else nonpositives xs

theorem partition (xs : List Int) :
    positives xs + nonpositives xs = intLength xs := by
  lithium_horn xs [positives, nonpositives, intLength]

def delta : List Int → Int
  | [] => 2
  | _ :: xs => delta xs + 1

def total : List Int → Int
  | [] => 0
  | _ :: xs => total xs + delta xs

-- The dependency on delta is discovered from the cons equation.
theorem total_nonneg (xs : List Int) : 0 ≤ total xs := by
  lithium_horn xs [total, delta]

-- The two lower bounds suggested by the empty list fail on a negative
-- payload. The difference between the rates is preserved for every payload.
def income : List Int → Int
  | [] => 2
  | x :: xs => income xs + x + 3

def expense : List Int → Int
  | [] => 1
  | x :: xs => expense xs + x + 3

def balance : List Int → Int
  | [] => 0
  | _ :: xs => balance xs + income xs - expense xs

theorem solvent (xs : List Int) : 0 ≤ balance xs := by
  lithium_horn xs [balance, income, expense]

private theorem sumCat (xs ys : List Int) : sum (cat xs ys) = sum xs + sum ys := by
  induction xs <;> simp [cat, sum, *] <;> omega

private theorem sumInsert (x : Int) (xs : List Int) : sum (LithiumBench.insert x xs) = x + sum xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [LithiumBench.insert]
    split <;> simp only [sum, ih] <;> omega

theorem reverseSort : sumReverseSort := by
  intro xs
  lithium_horn xs [sum, rev, isort, sumCat, sumInsert]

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

-- Inox refutes the first candidate on expensive stop. Learning (4, 1)
-- makes the next candidate cover both transitions in the tested run.
theorem budget (p : Path) : work p ≤ 4 ↔ size p ≤ 1 := by
  lithium_horn p [work, size]

-- Force the fallback to the complete system instead of asking for samples.
set_option lithium.horn.unroll 0 in
theorem fullBudget (p : Path) : work p ≤ 4 ↔ size p ≤ 1 := by
  lithium_horn p [work, size]

theorem badBudget : ¬ ∀ p, work p ≤ 2 * size p + 1 := by
  intro claimed
  have h := claimed (.expensive .stop)
  simp [work, size] at h

#print axioms capacity
#print axioms fuelCap
#print axioms partition
#print axioms total_nonneg
#print axioms solvent
#print axioms reverseSort
#print axioms budget
#print axioms fullBudget
#print axioms badBudget

end HornExamples
