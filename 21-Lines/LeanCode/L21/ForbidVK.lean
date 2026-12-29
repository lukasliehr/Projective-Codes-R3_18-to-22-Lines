import Lines.Forbid18GK
import L21.ForbidGK

/-! # Small forbidden maps for 21 lines: the vertices in lanes, Init only -/

noncomputable section
namespace L21.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq)
/-- the tests of a block of rows -/
def blkV (tq : Tq) (fd : Lines.Forbid.V18.Vl) (I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.blkGv bk tq fd L21.Fb.pr 358000000000000 1435920000000000 I ds b B
end L21.Gb
