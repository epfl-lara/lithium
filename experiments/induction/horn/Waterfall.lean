import Lithium.Horn
import LithiumBench
import waterfall

open LithiumBench

namespace HornWaterfall

def cost : List Int → Int
  | [] => 7
  | _ :: xs => 3 + cost xs

theorem capacity (xs : List Int) : cost xs ≤ 28 ↔ intLength xs ≤ 7 := by
  lithium_horn xs [cost, intLength] replay_by
    waterfall (effort := 800) [cost, intLength]

#print axioms capacity

-- Give Waterfall the two structural subgoals and use default Horn replay.
private theorem sumCat (xs ys : List Int) : sum (cat xs ys) = sum xs + sum ys := by
  waterfall (effort := 1000) [cat, sum]

private theorem sumInsert (x : Int) (xs : List Int) : sum (LithiumBench.insert x xs) = x + sum xs := by
  waterfall (effort := 1000) [LithiumBench.insert, sum]

theorem reverseSort : sumReverseSort := by
  intro xs
  lithium_horn xs [sum, rev, isort, sumCat, sumInsert]

#print axioms reverseSort

end HornWaterfall
