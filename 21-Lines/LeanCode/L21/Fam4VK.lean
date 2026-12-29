import L21.Fam4GK
import L21.ForbidVK

/-! # The family `Fam4`: the vertices in lanes, Init only -/

noncomputable section
namespace L21.Fam4
/-- all degrees, one after the other -/
def fd : Lines.Forbid.V18.Vl := fun g a => g 0 4 7 (g 1 5 12 (g 2 6 18 (g 3 7 9 (g 4 8 3 (g 5 9 1 (a))))))
/-- the tests of a block of rows -/
def tV (B : List Nat) : Bool := Gb.blkV tq fd I ds 394 B
end L21.Fam4
