import L21.Fam5GK
import L21.ForbidVK

/-! # The family `Fam5`: the vertices in lanes, Init only -/

noncomputable section
namespace L21.Fam5
/-- all degrees, one after the other -/
def fd : Lines.Forbid.V18.Vl := fun g a => g 0 5 14 (g 1 6 15 (g 2 7 7 (g 3 8 3 (g 4 9 1 (a)))))
/-- the tests of a block of rows -/
def tV (B : List Nat) : Bool := Gb.blkV tq fd I ds 338 B
end L21.Fam5
