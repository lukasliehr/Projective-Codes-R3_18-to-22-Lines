import Lines.Forbid18GK
import L20.ForbidGK

/-! # Small forbidden maps for 20 lines: the vertices in lanes, Init only -/

noncomputable section
namespace L20.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq)
/-- the tests of a block of rows -/
def blkV (tq : Tq) (fd : Lines.Forbid.V18.Vl) (I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.blkGv bk tq fd L20.Fb.pr 358460000000000 1437940000000000 I ds b B
end L20.Gb
