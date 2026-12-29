module
public import Lines.Forbid18VK

/-! # Small forbidden maps: rows with one slope and one curvature, the vertices in lanes, Init only

As `Lines/ForbidGK.lean`, with `V18.vX` in place of `lpVG`. -/

@[expose] public noncomputable section
namespace Lines.Forbid.G
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-! ### The row -/
/-- `K1`: the vertices, then the total -/
def rG3v (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns z h0 NQ cw wd gd Wm V Wp Ws wf : Nat) : Bool :=
  lpH B NQ V (fun C Z U => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun _ X Y E U1 V1 =>
    lpQ pr.path np Wp 0 0 0 fun S G T => lpR pr.star C D r wf ns Ws S G T fun S G T => and2 (Nat.blt T 1048576) (and2 (edT Z S z (Nat.shiftLeft h0 14))
     (V18.vX fd lo hi cw N C D Z n V (fun X0 => tot pr.budget r n z G U X0 (tt I X Y E U1 V1)))))) r wf Wm 0 0 0
def rG2v (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e r n np ns wd gd Wm V Wp wf : Nat) : Bool :=
  rG3v B fd pr lo hi I ds r n np ns (Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 16383) (nQ B (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383)) (Nat.shiftRight e 58) wd gd
    Wm V Wp (Nat.shiftRight Wp (Nat.mul 56 np)) wf
def rG1v (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W r n np ns Wm V : Nat) : Bool :=
  rG2v B fd pr lo hi I ds e r n np ns (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255) Wm V (Nat.shiftRight V (Nat.mul 16 n)) (Nat.shiftRight w 24)
/-- **The test of a row** -/
def rowGv (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) (Nat.land w 255)) (and2 (Nat.ble (Nat.land w 255) 80)
    (rG1v B fd pr lo hi I ds e w W (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) (Nat.shiftRight W 48)
      (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 124 (Nat.land w 255)))))

/-! ### Blocks -/
def oneGv (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (rowGv B fd pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W)) (exF I ds w) (Nat.beq W 0)
def rowsGv (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneGv B fd pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws
/-- all tests of a block, `B` the table with the additional lane -/
def blkGv (B : Bk) (tq : Tq) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k L _ => List.rec (motive := fun _ => Bool) false (fun PT L _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsG B tq b E k) (rowsGv B fd pr lo hi I ds b E k PT Ws 0)) L) L) L
end Lines.Forbid.G
