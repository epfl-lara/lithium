import Lithium.Discover

/-! Adapted from Bolts data-structures/trees. See README.md and LICENSE.
ConcRope.scala by Ravi Kandhadai Madhavan @ LARA, EPFL. (c) EPFL.
RedBlackTree.scala copyright 2009-2021 EPFL, Lausanne, modified by Clément Burgelin. -/
namespace Bolts
set_option lithium.horn.cache false
set_option lithium.horn.unroll 0

namespace Rope

inductive Tree (α : Type) where
  | empty
  | single (x : α)
  | cc (l r : Tree α)
  | append (l r : Tree α)

variable {α β : Type}

def toList : Tree α → List α
  | .empty => []
  | .single x => [x]
  | .cc l r | .append l r => toList l ++ toList r

def size : Tree α → Nat
  | .empty => 0
  | .single _ => 1
  | .cc l r | .append l r => size l + size r

def map (f : α → β) : Tree α → Tree β
  | .empty => .empty
  | .single x => .single (f x)
  | .cc l r => .cc (map f l) (map f r)
  | .append l r => .append (map f l) (map f r)

def foldLeft (f : β → α → β) : Tree α → β → β
  | .empty, z => z
  | .single x, z => f z x
  | .cc l r, z | .append l r, z => foldLeft f r (foldLeft f l z)

def foldRight (f : α → β → β) : Tree α → β → β
  | .empty, z => z
  | .single x, z => f x z
  | .cc l r, z | .append l r, z => foldRight f l (foldRight f r z)

def lookup : Tree α → Nat → Option α
  | .empty, _ => none
  | .single x, i => if i = 0 then some x else none
  | .cc l r, i | .append l r, i =>
    if i < size l then lookup l i else lookup r (i - size l)

theorem size_eq (t : Tree α) : size t = (toList t).length := by
  lithium?

theorem map_size (t : Tree α) (f : α → β) : size (map f t) = size t := by
  lithium?

theorem map_list (t : Tree α) (f : α → β) : toList (map f t) = (toList t).map f := by
  lithium?

theorem left_eq (t : Tree α) (f : β → α → β) (z : β) :
    foldLeft f t z = (toList t).foldl f z := by
  lithium?

theorem right_eq (t : Tree α) (f : α → β → β) (z : β) :
    foldRight f t z = (toList t).foldr f z := by
  lithium?

theorem lookup_eq (t : Tree α) (i : Nat) : lookup t i = (toList t)[i]? := by
  lithium? [lookup, toList, size_eq, List.getElem?_append, List.getElem?_singleton]

end Rope

namespace Cached

-- SimpleConc caches both fields at internal nodes.
inductive Tree (α : Type) where
  | empty
  | leaf (x : α)
  | node (l r : Tree α) (size height : Nat)

variable {α : Type}

def size : Tree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ n _ => n

def height : Tree α → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ _ h => h

def valid : Tree α → Prop
  | .empty | .leaf _ => True
  | .node l r n h => valid l ∧ valid r ∧ l ≠ .empty ∧ r ≠ .empty ∧
      n = size l + size r ∧ h = max (height l) (height r) + 1

def toList : Tree α → List α
  | .empty => []
  | .leaf x => [x]
  | .node l r _ _ => toList l ++ toList r

def lookup : Tree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, i => if i = 0 then some x else none
  | .node l r _ _, i => if i < size l then lookup l i else lookup r (i - size l)

theorem size_eq (t : Tree α) (h : valid t) : size t = (toList t).length := by
  lithium? [size, valid, toList]

theorem lookup_eq (t : Tree α) (i : Nat) (h : valid t) : lookup t i = (toList t)[i]? := by
  lithium? [lookup, valid, toList, size_eq, List.getElem?_append, List.getElem?_singleton]

-- Lying about a subtree size misroutes the search.
def bad : Tree Nat := .node (.node (.leaf 1) (.leaf 2) 1 2) (.leaf 3) 3 3
#guard lookup bad 1 == some 3
#guard (toList bad)[1]? == some 2

end Cached

namespace RB

inductive Color where
  | red | black | doubleBlack

inductive Tree where
  | empty (c : Color)
  | node (c : Color) (l : Tree) (key : Int) (r : Tree)

def toList : Tree → List Int
  | .empty _ => []
  | .node _ l k r => toList l ++ k :: toList r

def size : Tree → Nat
  | .empty _ => 0
  | .node _ l _ r => size l + 1 + size r

def content : Tree → Int → Prop
  | .empty _, _ => False
  | .node _ l k r, x => content l x ∨ x = k ∨ content r x

def contains : Tree → Int → Bool
  | .empty _, _ => false
  | .node _ l k r, x => x == k || (if x < k then contains l x else contains r x)

def ordered : Tree → Prop
  | .empty _ => True
  | .node _ l k r => ordered l ∧ ordered r ∧
    (∀ x ∈ toList l, x < k) ∧ (∀ x ∈ toList r, k < x)

theorem size_eq (t : Tree) : size t = (toList t).length := by
  lithium?

theorem content_eq (t : Tree) (x : Int) : content t x ↔ x ∈ toList t := by
  lithium?

theorem contains_eq (t : Tree) (x : Int) (h : ordered t) :
    contains t x = true ↔ x ∈ toList t := by
  lithium?

-- Ordered search misses a misplaced key.
def bad : Tree := .node .black (.node .red (.empty .black) 7 (.empty .black))
  3 (.empty .black)
#guard !(contains bad 7)
#guard (toList bad).contains 7

def weight : Color → Nat
  | .red => 0
  | .black => 1
  | .doubleBlack => 2

def blackHeight : Tree → Nat
  | .empty c => weight c
  | .node c l _ _ => blackHeight l + weight c

def blackBalanced : Tree → Prop
  | .empty _ => True
  | .node _ l _ r => blackBalanced l ∧ blackBalanced r ∧ blackHeight l = blackHeight r

-- The upstream definition follows only left children. Compare any path to it.
def pathHeight : Tree → List Bool → Nat
  | .empty c, _ => weight c
  | .node c l _ _, [] => pathHeight l [] + weight c
  | .node c l _ r, goRight :: ds =>
    (if goRight then pathHeight r ds else pathHeight l ds) + weight c

theorem path_eq (t : Tree) (ds : List Bool) (h : blackBalanced t) :
    pathHeight t ds = blackHeight t := by
  lithium?

end RB
end Bolts
