import Lines.ForbidLK
import L18.ForbidK

/-! # Small forbidden maps for 18 lines: the fast test, Init only -/

noncomputable section
namespace L18.Fb
open Lines.Forbid (Dg Tr)
open Tammes.CertK.Blk (Bk)
/-- the only block of the table -/
def bk : Bk := List.rec (motive := fun _ => Bk) ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩ (fun k _ _ => k) L18.LB16x16.L
/-- `k` shared numbers of `b` bits in `E` -/
def comsF (tr : Tr) (b E k : Nat) : Bool := Lines.Forbid.comsF bk tr b E k
/-- the rows `Ws` for the small maps `j, j + 1, …` of `PT` -/
def rowsF (I : Nat) (ds : List Dg) (b E k PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsF bk pr 360170000000000 1445240000000000 I ds b E k PT Ws j
/-- the tests of a block of rows -/
def blkF (tr : Tr) (I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.blkF bk tr pr 360170000000000 1445240000000000 I ds b B
end L18.Fb
