import L20.Fam4fGK
import L20.ForbidRK

/-! # The family `Fam4f`: rows with and without rim layer, Init only -/

noncomputable section
namespace L20.Fam4f
/-- all degrees, one after the other -/
def fdR : Lines.Forbid.V18.Vl := fun g a => g 0 4 8 (g 1 5 11 (g 2 6 17 (g 3 7 10 (a))))
/-- the tests of a block of rows -/
def tR (B : List Nat) : Bool := Gb.blkR tq fdR I ds 282 B
end L20.Fam4f
