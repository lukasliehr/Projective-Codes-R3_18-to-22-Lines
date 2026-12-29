module
public import Lines.ForbidRimGK
public import Lines.Forbid18GK

/-! # A block of rows with and without rim layer, Init only

As `blkGv` of `Lines/Forbid18GK.lean`. A row `W` of a block is `0` (the small map has too many vertices of one degree), a row with one slope and one curvature (`rowGv`, the byte 3 of `W` is 0), or a row with rim
layer (`rowR` of `Lines/ForbidRimGK.lean`, the byte 3 is the number of the rim sides). -/

@[expose] public noncomputable section
namespace Lines.Forbid.G.Rr
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)

def twoR (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (rowR B fd pr lo hi I ds e w W) (rowGv B fd pr lo hi I ds e w W) (Nat.beq (Nat.land (Nat.shiftRight W 24) 255) 0)
def oneR (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (twoR B fd pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W)) (exF I ds w) (Nat.beq W 0)
def rowsR (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneR B fd pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws
/-- **The test of a block**: `L` = number of the shared numbers, patterns, shared numbers, rows -/
def blkR (B : Bk) (tq : Tq) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k L _ => List.rec (motive := fun _ => Bool) false (fun PT L _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsG B tq b E k) (rowsR B fd pr lo hi I ds b E k PT Ws 0)) L) L) L
end Lines.Forbid.G.Rr
