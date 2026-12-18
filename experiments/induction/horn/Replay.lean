namespace HornTree

inductive Tree where
  | empty
  | node (left right : Tree)

def emitted : Tree → Nat
  | .empty => 0
  | .node left right => emitted left + emitted right + 1

def visits : Tree → Nat
  | .empty => 1
  | .node left right => visits left + visits right + 1

-- Eldarica inferred 2*e - v = -1 and e ≥ 0 for the spine.
-- Replay the equality on the full tree recursion. The Nat type supplies e ≥ 0.
theorem jointSummary (t : Tree) : visits t = 2 * emitted t + 1 := by
  induction t with
  | empty => rfl
  | node left right hl hr =>
    simp only [visits, emitted, hl, hr]
    omega

theorem correctBound (t : Tree) : visits t ≤ 101 ↔ emitted t ≤ 50 := by
  rw [jointSummary]
  omega

-- Eldarica's failed proof on the independent projections combines these two counts.
theorem spuriousPair : ¬ ∃ t : Tree, emitted t = 0 ∧ visits t = 127 := by
  rintro ⟨t, he, hv⟩
  have := jointSummary t
  omega

def spine : Nat → Tree
  | 0 => .empty
  | n+1 => .node .empty (spine n)

theorem spineEmitted (n : Nat) : emitted (spine n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine, emitted, ih]

theorem genuineCounterexample :
    ∃ t : Tree, emitted t = 50 ∧ visits t = 101 ∧
      ¬ (visits t ≤ 100 ↔ emitted t ≤ 50) := by
  have he : emitted (spine 50) = 50 := spineEmitted 50
  have hv := jointSummary (spine 50)
  exact ⟨spine 50, he, by omega, by omega⟩

#print axioms correctBound
#print axioms spuriousPair
#print axioms genuineCounterexample

end HornTree
