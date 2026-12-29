import L20.Fam4bRK
import L20.ForbidTK

/-! # The family `Fam4b`: rows with rim layer, the cheaper test, Init only -/

noncomputable section
namespace L20.Fam4b
/-- the tests of a block of rows -/
def tT (B : List Nat) : Bool := Gb.blkT tq fdR I ds 338 B
end L20.Fam4b
