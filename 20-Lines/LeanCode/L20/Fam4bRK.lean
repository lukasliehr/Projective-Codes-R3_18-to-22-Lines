import L20.Fam4bGK
import L20.ForbidRK

/-! # The family `Fam4b`: rows with and without rim layer, Init only -/

noncomputable section
namespace L20.Fam4b
/-- all degrees, one after the other -/
def fdR : Lines.Forbid.V18.Vl := fun g a => g 0 4 7 (g 1 5 13 (g 2 6 15 (g 3 7 8 (g 4 8 4 (a)))))
/-- the tests of a block of rows -/
def tR (B : List Nat) : Bool := Gb.blkR tq fdR I ds 338 B
end L20.Fam4b
