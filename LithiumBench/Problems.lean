namespace LithiumBench

def plus : Nat → Nat → Nat
  | 0, y => y
  | x+1, y => (plus x y).succ

def plusAcc : Nat → Nat → Nat
  | 0, y => y
  | x+1, y => plusAcc x y.succ

def half : Nat → Nat
  | 0 | 1 => 0
  | n+2 => (half n).succ

def cat : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: cat xs ys

def len : List α → Nat
  | [] => 0
  | _ :: xs => (len xs).succ

def take : Nat → List α → List α
  | n+1, x :: xs => x :: take n xs
  | _, _ => []

def drop : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | n+1, _ :: xs => drop n xs

def rev : List α → List α
  | [] => []
  | x :: xs => cat (rev xs) [x]

def qrev : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => qrev xs (x :: ys)

def count : Nat → List Nat → Nat
  | _, [] => 0
  | n, x :: xs => if n == x then (count n xs).succ else count n xs

def filter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filter p xs else filter p xs

-- IsaPlanner 01, 02, 08, 09, 14.
def takeDrop : Prop := ∀ (α : Type) (n : Nat) (xs : List α), cat (take n xs) (drop n xs) = xs
def countAppend : Prop := ∀ n xs ys, plus (count n xs) (count n ys) = count n (cat xs ys)
def subCancel : Prop := ∀ k m n, plus k m - plus k n = m - n
def subNested : Prop := ∀ i j k, (i - j) - k = i - plus j k
def filterAppend : Prop := ∀ (α : Type) (p : α → Bool) (xs ys : List α),
  filter p (cat xs ys) = cat (filter p xs) (filter p ys)

-- Productive Use of Failure 03, 06, 07, 10, 11, 12, 13.
def lengthAppend : Prop := ∀ (α : Type) (xs ys : List α), len (cat xs ys) = plus (len ys) (len xs)
def lengthReverseAppend : Prop := ∀ (α : Type) (xs ys : List α),
  len (rev (cat xs ys)) = plus (len xs) (len ys)
def lengthQrev : Prop := ∀ (α : Type) (xs ys : List α), len (qrev xs ys) = plus (len xs) (len ys)
def reverseInvolution : Prop := ∀ (α : Type) (xs : List α), rev (rev xs) = xs
def reverseFlipped : Prop := ∀ (α : Type) (xs ys : List α), rev (cat (rev xs) (rev ys)) = cat ys xs
def qrevCorrect : Prop := ∀ (α : Type) (xs ys : List α), qrev xs ys = cat (rev xs) ys
def halfDouble : Prop := ∀ n, half (plus n n) = n

-- TIP2015 nat_acc_plus_same. The source supplies these four laws as premises.
def accumulatorAdd : Prop :=
  (∀ x y z, plus x (plus y z) = plus (plus x y) z) →
  (∀ x y, plus x y = plus y x) →
  (∀ x, plus x 0 = x) →
  (∀ x, plus 0 x = x) →
  ∀ x y, plus x y = plusAcc x y

-- TIP2015 list_append_inj_1 and list_append_inj_2.
def appendCancelRight : Prop := ∀ (α : Type) (xs ys zs : List α), cat xs zs = cat ys zs → xs = ys
def appendCancelLeft : Prop := ∀ (α : Type) (xs ys zs : List α), cat xs ys = cat xs zs → ys = zs

inductive Tree (α : Type) where
  | nil
  | node (left : Tree α) (value : α) (right : Tree α)

def flatten : Tree α → List α
  | .nil => []
  | .node l x r => cat (flatten l) (x :: flatten r)

def flattenAcc : Tree α → List α → List α
  | .nil, acc => acc
  | .node l x r, acc => flattenAcc l (x :: flattenAcc r acc)

-- TIP2015 tree_Flatten2.
def flattenCorrect : Prop := ∀ (α : Type) (t : Tree α), flattenAcc t [] = flatten t

def insert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def isort : List Int → List Int
  | [] => []
  | x :: xs => insert x (isort xs)

def ordered : List Int → Bool
  | [] | [_] => true
  | x :: y :: ys => decide (x ≤ y) && ordered (y :: ys)

def countInt (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => if x == y then 1 + countInt x ys else countInt x ys

-- TIP2015 sort_ISortSorts and sort_ISortCount.
def insertionSortOrder : Prop := ∀ xs, ordered (isort xs) = true
def insertionSortCount : Prop := ∀ x xs, countInt x (isort xs) = countInt x xs

-- False TIP properties are retained in their original polarity.
def dropIdempotent : Prop := ∀ (n : Nat) (xs : List Nat), drop n (drop n xs) = drop n xs
def dropInvolution : Prop := ∀ (n : Nat) (xs : List Nat), drop n (drop n xs) = xs

-- OEIS ATP pb/A45.smt2. Use Nat for the nonnegative loop index and retain Int accumulators.
def fibLoop : Nat → Int → Int → Int × Int
  | 0, x, y => (x, y)
  | n+1, x, y =>
    let (a, b) := fibLoop n x y
    (a + b, a)

def fibonacciShift : Prop := ∀ n, (fibLoop n 0 1).1 =
  (if n = 0 then 0 else (fibLoop (n-2) 1 1).1)

-- OEIS ATP pb/A10003.smt2. The body uses the current positive loop index.
def sequenceLoop : Nat → Int
  | 0 => 2
  | n+1 => (2 + (n+1 : Nat)) * sequenceLoop n

def sequencePolynomial : Prop := ∀ n : Nat,
  (sequenceLoop n - (n : Int)) * n + (if n = 0 then 1 else 2) =
    11 * ((n : Int) * n) + (if n = 0 then 1 else 2)

-- The three cvc5 blog examples. Use Int lengths, as in the SMT-LIB encoding.
def intLength : List α → Int
  | [] => 0
  | _ :: xs => 1 + intLength xs

def cvcLengthAppend : Prop := ∀ (α : Type) (xs ys : List α),
  intLength (cat xs ys) = intLength xs + intLength ys

def cvcLengthFlip : Prop := ∀ (α : Type) (xs ys : List α),
  intLength (cat xs ys) = intLength (cat ys xs)

def addRight : Nat → Nat → Nat
  | x, 0 => x
  | x, y+1 => (addRight x y).succ

def deepAdd : Nat → Nat → Nat
  | x, 0 => x
  | x, 1 => x.succ
  | x, y+2 => (deepAdd x y).succ.succ

def cvcDeepAdd : Prop := ∀ x y, addRight x y = deepAdd x y

-- AutoProof Example 1, using the sample's insertion sort.
def sum : List Int → Int
  | [] => 0
  | x :: xs => x + sum xs

def sumReverseSort : Prop := ∀ (xs : List Int), sum (rev xs) = sum (isort xs)

end LithiumBench
