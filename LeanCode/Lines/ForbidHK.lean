module
public import Lines.ForbidGK

/-! # Small forbidden maps: rows with different slopes, Init only

The test of `Lines/ForbidGK.lean` for rows whose edges have their own linear and quadratic coefficients `n`, `q`. For every triangle 208 bits: bound, three sides with charge and `h` (28 bits each) as before, then
for the three sides `n`, `q` (14 bits each). A second number `Q` has `2^28 + n + 2^14 q` in the lane of every dart; `edQ` compares the two darts of every edge, or a single dart with the common value `c`. -/

@[expose] public noncomputable section
namespace Lines.Forbid.G.Pe
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-! ### The triangles of the pattern -/
def uH (v x w : Nat) (k : Sd) : Nat := Nat.add (uR v x k) (Nat.add (Nat.mul (Nat.land w 16383) k.NU) (Nat.mul (Nat.shiftRight w 14) k.QU))
def lJ3 (B : Bk) (p q r a b c i j k m D1 D2 D3 E1 E2 E3 C Z Q Y : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  and2 (okT B m (Nat.add (uH (Nat.add (Nat.add p q) (Nat.shiftRight D1 14)) (Nat.land D1 16383) E1 B.a) (Nat.add (uH (Nat.add (Nat.add q r) (Nat.shiftRight D2 14)) (Nat.land D2 16383) E2 B.b)
     (uH (Nat.add (Nat.add r p) (Nat.shiftRight D3 14)) (Nat.land D3 16383) E3 B.c))))
    (K (Nat.add C (Nat.add (Nat.pow 256 a) (Nat.add (Nat.pow 256 b) (Nat.pow 256 c))))
      (Nat.add Z (Nat.add (Nat.shiftLeft (Nat.add 268435456 D1) (Nat.mul 40 i)) (Nat.add (Nat.shiftLeft (Nat.add 268435456 D2) (Nat.mul 40 j)) (Nat.shiftLeft (Nat.add 268435456 D3) (Nat.mul 40 k)))))
      (Nat.add Q (Nat.add (Nat.shiftLeft (Nat.add 268435456 E1) (Nat.mul 40 i)) (Nat.add (Nat.shiftLeft (Nat.add 268435456 E2) (Nat.mul 40 j)) (Nat.shiftLeft (Nat.add 268435456 E3) (Nat.mul 40 k))))) (Nat.add Y m))
def lJ2 (B : Bk) (V x y u a b c m D1 D2 D3 E1 E2 E3 C Z Q Y : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  lJ3 B (Nat.land (Nat.shiftRight V (Nat.mul 16 a)) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 b)) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 c)) 65535) a b c (cd x y a b) (cd y u b c) (cd u x c a) m D1 D2 D3 E1 E2 E3 C Z Q Y K
def lJ1 (B : Bk) (V x y u W C Z Q Y : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  lJ2 B V x y u (Nat.shiftRight x 1) (Nat.shiftRight y 1) (Nat.shiftRight u 1) (Nat.land W 1099511627775) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W 68) 268435455)
    (Nat.land (Nat.shiftRight W 96) 268435455) (Nat.land (Nat.shiftRight W 124) 268435455) (Nat.land (Nat.shiftRight W 152) 268435455) (Nat.land (Nat.shiftRight W 180) 268435455) C Z Q Y K
/-- the triangles, as `lpH`; `Q`: the lanes with `n`, `q` -/
def lpJ (B : Bk) (V : Nat) (K : Nat → Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ C Z Q Y => K C Z Q Y) (fun _ ih w W C Z Q Y =>
    lJ1 B V (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) W C Z Q Y (ih (Nat.shiftRight w 18) (Nat.shiftRight W 208))) r

/-! ### The edges -/
def edQ1 (c E O P R : Nat) : Bool := Nat.beq (Nat.add (Nat.land E Ml) (Nat.mul R c)) (Nat.add (Nat.land O Ml) (Nat.mul P c))
/-- the two darts of an edge have the same `n`, `q`; if there is only one, the value is `c` -/
def edQ (Q c : Nat) : Bool := edQ1 c Q (opp Q) (pre Q) (pre (opp Q))

/-! ### The row -/
def rH3 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns z h0 nq cw wd gd Wm V Wp Ws wf : Nat) : Bool :=
  lpJ B V (fun C Z Q U => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun _ X Y E U1 V1 =>
    lpQ pr.path np Wp 0 0 0 fun S G T => lpR pr.star C D r wf ns Ws S G T fun S G T => and2 (Nat.blt T 1048576) (and2 (edT Z S z (Nat.shiftLeft h0 14)) (and2 (edQ Q nq)
     (lpVG mnF bs lo hi cw N C D Z (fun X0 => tot pr.budget r n z G U X0 (tt I X Y E U1 V1)) n V 0 0))))) r wf Wm 0 0 0 0
def rH2 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e r n np ns wd gd Wm V Wp wf : Nat) : Bool :=
  rH3 B mnF bs pr lo hi I ds r n np ns (Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 16383) (Nat.land (Nat.shiftRight e 30) 268435455) (Nat.shiftRight e 58) wd gd
    Wm V Wp (Nat.shiftRight Wp (Nat.mul 56 np)) wf
def rH1 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W r n np ns Wm V : Nat) : Bool :=
  rH2 B mnF bs pr lo hi I ds e r n np ns (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255) Wm V (Nat.shiftRight V (Nat.mul 16 n)) (Nat.shiftRight w 24)
/-- **The test of a row** -/
def rowH (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) (Nat.land w 255)) (and2 (Nat.ble (Nat.land w 255) 80)
    (rH1 B mnF bs pr lo hi I ds e w W (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) (Nat.shiftRight W 48)
      (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 208 (Nat.land w 255)))))

/-! ### Blocks -/
def oneH (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (rowH B mnF bs pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W)) (exF I ds w) (Nat.beq W 0)
def rowsH (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneH B mnF bs pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws
/-- all tests of a block, `B` the table with the additional lane -/
def blkH (B : Bk) (tq : Tq) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k L _ => List.rec (motive := fun _ => Bool) false (fun PT L _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsG B tq b E k) (rowsH B mnF bs pr lo hi I ds b E k PT Ws 0)) L) L) L
end Lines.Forbid.G.Pe
