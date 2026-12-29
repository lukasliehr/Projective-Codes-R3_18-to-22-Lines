import L20.Fam4cGK
import L20.ForbidVK

/-! # The family `Fam4c`: the vertices in lanes, Init only -/

noncomputable section
namespace L20.Fam4c
/-- all degrees, one after the other -/
def fd : Lines.Forbid.V18.Vl := fun g a => g 0 4 5 (g 1 5 11 (g 2 6 14 (g 3 7 4 (g 4 8 1 (g 5 9 1 (a))))))
/-- the tests of a block of rows -/
def tV (B : List Nat) : Bool := Gb.blkV tq fd I ds 394 B
end L20.Fam4c
