import Lines.ForbidGK
import L18.ForbidFK

/-! # Small forbidden maps for 18 lines: the cheaper test, Init only -/

noncomputable section
namespace L18.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq Vr)
/-- the block of the table with one more lane -/
def bk : Tammes.CertK.Blk.Bk := Lines.Forbid.G.blT L18.Fb.bk
theorem tp : Lines.Forbid.G.tpOK L18.Fb.bk = true := by decide +kernel
/-- the tests of a block of rows -/
def blkG (tq : Tq) (mnF : Vr) (bs I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.blkG bk tq mnF bs L18.Fb.pr 360170000000000 1445240000000000 I ds b B
end L18.Gb
