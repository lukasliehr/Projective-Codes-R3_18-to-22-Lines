import Lines.ForbidGK
import L20.ForbidFK

/-! # Small forbidden maps for 20 lines: the cheaper test, Init only -/

noncomputable section
namespace L20.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq Vr)
/-- the block of the table with one more lane -/
def bk : Tammes.CertK.Blk.Bk := Lines.Forbid.G.blT L20.Fb.bk
theorem tp : Lines.Forbid.G.tpOK L20.Fb.bk = true := by decide +kernel
/-- the tests of a block of rows -/
def blkG (tq : Tq) (mnF : Vr) (bs I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.blkG bk tq mnF bs L20.Fb.pr 358460000000000 1437940000000000 I ds b B
end L20.Gb
