import L20.Fam5GK
import L20.ForbidRK

/-! # The family `Fam5`: rows with and without rim layer, Init only -/

noncomputable section
namespace L20.Fam5
/-- all degrees, one after the other -/
def fdR : Lines.Forbid.V18.Vl := fun g a => g 0 5 14 (g 1 6 14 (g 2 7 7 (g 3 8 4 (g 4 9 1 (a)))))
/-- the tests of a block of rows -/
def tR (B : List Nat) : Bool := Gb.blkR tq fdR I ds 338 B
end L20.Fam5
