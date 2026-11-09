import LithiumTest.Util

inductive Tree where
  | leaf
  | node (l : Tree) (v : Int) (r : Tree)
deriving Repr

namespace Tree
def size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def insert (t : Tree) (x : Int) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else if x = v then t else .node l v (r.insert x)

def contains (t : Tree) (x : Int) : Bool :=
  match t with
  | .leaf => false
  | .node l v r => if x < v then l.contains x else if v < x then r.contains x else true
end Tree

-- false: insert does not always grow the tree
example (t : Tree) (x : Int) : (t.insert x).size = t.size + 1 := by
  expect_counterexample

-- true
example (t : Tree) (x : Int) : (t.insert x).size ≥ t.size := by
  expect_no_counterexample

-- false: list arithmetic
example (l : List Int) (x : Int) : (l ++ [x]).length = l.length + 1 ∧ l.reverse ≠ l := by
  expect_counterexample

-- false: higher-order
example (f : Int → Int) (l : List Int) : (l.map f).length = l.length ∧ (l.map f).sum ≥ l.sum := by
  expect_counterexample

-- polymorphic: instantiated with Int
example {α : Type} (l : List α) : l.reverse = l := by
  expect_counterexample

def sumTo : Nat → Nat
  | 0 => 0
  | n+1 => n + 1 + sumTo n

-- false (off by one)
example (n : Nat) (h : n > 2) : 2 * sumTo n = n * n := by
  expect_counterexample
