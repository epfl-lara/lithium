import LithiumTest.Util

-- well-founded recursion
def log2 (n : Nat) : Nat := if n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

example (n : Nat) (h : n ≥ 1) : 2 ^ log2 n ≤ n := by
  expect_no_counterexample

example (n : Nat) (h : n ≥ 1) : log2 n * log2 n < n := by
  expect_counterexample

-- nested inductive
inductive Rose where
  | node (v : Int) (kids : List Rose)

mutual
def Rose.sum : Rose → Int
  | .node v ks => v + Rose.sumList ks
def Rose.sumList : List Rose → Int
  | [] => 0
  | r :: rs => r.sum + Rose.sumList rs
end

example (r : Rose) : r.sum ≥ 0 := by
  expect_counterexample

-- Nat subtraction
example (a b : Nat) : a - b + b = a := by
  expect_counterexample

-- strings are out of scope
example (s : String) : s.length > 0 := by
  fail_if_success inox?
  sorry

-- The nested wildcard compiles to sparse Nat and List cases.
def prefixOf : Nat → List Int → List Int
  | n+1, x :: xs => x :: prefixOf n xs
  | _, _ => []

example (n : Nat) (xs : List Int) : prefixOf n xs = [] := by
  expect_counterexample

example (n : Nat) (xs : List Int) : prefixOf n xs = xs := by
  expect_counterexample
