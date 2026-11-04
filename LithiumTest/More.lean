import LithiumTest.Util

-- Nat elements: the datatype invariant keeps them non-negative
example (l : List Nat) (h : l.length = 2) : l.sum ≠ 3 := by
  expect_counterexample

-- Euclidean division and modulo on negative numbers
example (a b : Int) (hb : b ≠ 0) : a / b * b + a % b = a ∧ a % b < 2 := by
  expect_counterexample

-- structures and Option
structure Point where
  x : Int
  y : Int

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

def firstPos : List Point → Option Point
  | [] => none
  | p :: ps => if p.x > 0 then some p else firstPos ps

example (ps : List Point) (q : Point) (h : firstPos ps = some q) : q.y > 0 := by
  expect_counterexample

-- Bool-valued specs and take/drop from core
example (l : List Int) (n : Nat) : l.take n ++ l.drop (n + 1) = l := by
  expect_counterexample

-- a hypothesis outside the fragment is dropped, and evaluation still checks it
example (l : List Int) (h : ∃ x, x ∈ l ∧ x > 5) : l.length > 1 := by
  expect_counterexample

-- true; Inox proves it without induction
example (x y : Int) (h : x < y) : (if x < y then y - x else x - y) > 0 := by
  expect_no_counterexample
