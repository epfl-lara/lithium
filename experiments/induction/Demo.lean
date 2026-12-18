import Prototype
import LithiumBench

open LithiumBench

set_option inox.timeout 2

theorem appendAssociativityThenReverse : reverseInvolution := by
  unfold reverseInvolution
  lithium_lemma appendAssoc [cat] : ∀ (α : Type) (xs ys zs : List α),
    cat (cat xs ys) zs = cat xs (cat ys zs)
  lithium_lemma reverseAppend [appendAssoc, cat, rev] : ∀ (α : Type) (xs ys : List α),
    rev (cat xs ys) = cat (rev ys) (rev xs)
  waterfall [appendAssoc, reverseAppend, cat, rev]

theorem flattenWithAccumulator (α : Type) (t : Tree α) :
    flattenAcc t [] = flatten t := by
  lithium_lemma appendAssoc [cat] : ∀ (β : Type) (xs ys zs : List β),
    cat (cat xs ys) zs = cat xs (cat ys zs)
  lithium_lemma traversal [appendAssoc, flatten, flattenAcc, cat] : ∀ (β : Type) (u : Tree β) (acc : List β),
    flattenAcc u acc = cat (flatten u) acc
  lithium_lemma appendNil [cat] : ∀ (β : Type) (xs : List β), cat xs [] = xs
  exact (traversal α t []).trans (appendNil α (flatten t))

def cost : List Int → Int
  | [] => 7
  | _ :: xs => 3 + cost xs

def size : List Int → Int
  | [] => 0
  | _ :: xs => 1 + size xs

theorem capacity (xs : List Int) : cost xs ≤ 28 ↔ size xs ≤ 7 := by
  discover_affine

-- A deliberately false candidate is screened out before proof search.
example : True := by
  fail_if_success
    lithium_lemma falseDrop [] : (∀ (n : Nat) (xs : List Nat), drop n (drop n xs) = drop n xs)
  trivial

#print axioms appendAssociativityThenReverse
#print axioms flattenWithAccumulator
#print axioms capacity

theorem a10003Counterexample : ¬ sequencePolynomial := by
  intro claimed
  have atOne := claimed 1
  change (7 : Int) = 13 at atOne
  contradiction

#print axioms a10003Counterexample
