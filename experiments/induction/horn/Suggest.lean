import Lithium.Horn
import LithiumBench.TIP.Prod02

-- TIP prod/prop_01. The successor law is the companion prod/lemma_01,
-- proved here for this problem's own definition of addition.
namespace Casevprod_2f_prop_5f_01

theorem addSucc (x y : Nat) : v_2b_2 x y.succ = (v_2b_2 x y).succ := by
  induction x <;> simp [v_2b_2, *]

theorem discovered : problem := by
  intro n
  lithium_horn? n [vdouble, v_2b_2, addSucc]

#print axioms discovered

end Casevprod_2f_prop_5f_01
