import Lines.RimBlkK
import L21.ForbidGK

/-! # Small forbidden maps for 21 lines: rows with and without rim layer, Init only -/

noncomputable section
namespace L21.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq)
/-- the tests of a block of rows -/
def blkR (tq : Tq) (fd : Lines.Forbid.V18.Vl) (I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.Rr.blkR bk tq fd L21.Fb.pr 358000000000000 1435920000000000 I ds b B
end L21.Gb
