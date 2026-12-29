module

public import Lines.GenK

/-! # Small partial maps, Init only

A pattern `Pat` is a small part of a triangulation of the quotient: labels are natural numbers, the opposite label of `a` is `anti a` (the numbers `2 v` and `2 v + 1`); a face `(a, b, t)` has the darts
`a → b → t → a` in the direction of the turn; `degs` are the known degrees `(label, degree)`. A pattern knows nothing of the state of a search. -/

@[expose] public noncomputable section
namespace Lines.Forbid

structure Pat where
  faces : List (Nat × Nat × Nat)
  degs : List (Nat × Nat)

/-- the mirror image: every face in the other direction -/
def Pat.flip (p : Pat) : Pat := ⟨p.faces.map fun f => (f.2.1, f.1, f.2.2), p.degs⟩

end Lines.Forbid
