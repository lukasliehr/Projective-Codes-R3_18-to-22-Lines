import L20.Fam4fRK
import L20.ForbidTK

/-! # The family `Fam4f`: rows with rim layer, the cheaper test, Init only -/

noncomputable section
namespace L20.Fam4f
/-- the tests of a block of rows -/
def tT (B : List Nat) : Bool := Gb.blkT tq fdR I ds 282 B
end L20.Fam4f
