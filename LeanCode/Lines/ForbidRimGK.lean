module
public import Lines.ForbidRimVK
public import Lines.ForbidHK

/-! # Small forbidden maps with the rim layer: the packed test of a row, Init only

As `rowH` of `Lines/ForbidHK.lean` (every side with its own `h`, `n`, `q`) with the vertices in lanes; the readable form of the same test is `rimOK` of `Lines/ForbidRimK.lean`. A row has behind its stars: for every
vertex the payment `+ 2^39` (40 bits) of a marked corner; for every rim side 108 bits: the two labels `x`, `y` of its missing dart `x → y` (6 bits each), charge `+ 2^13` and `h` (14 bits each) of this dart, `n`, `q`
(14 bits each), payment `+ 2^34` (40 bits). The number of the rim sides is the byte 3 of the row. The missing darts go into the same lanes as the darts of the triangles, so `edT` and `edQ` compare both sides of every edge.
At most two gaps at a vertex. -/

@[expose] public noncomputable section
namespace Lines.Forbid.G.Rr
open Lines.Forbid.G.Pe (uH lpJ edQ)
open Lines.Forbid.V18 (one spr eN Vl)
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-! ### The rim sides -/
def rI1 (c D E m Z Q P Y : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  K (Nat.add Z (Nat.shiftLeft (Nat.add 268435456 D) (Nat.mul 40 c))) (Nat.add Q (Nat.shiftLeft (Nat.add 268435456 E) (Nat.mul 40 c))) (Nat.add P (Nat.shiftLeft m (Nat.mul 40 c))) (Nat.add Y m)
def rI0 (x y W Z Q P Y : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  rI1 (cd x y (Nat.shiftRight x 1) (Nat.shiftRight y 1)) (Nat.land (Nat.shiftRight W 12) 268435455) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W 68) 1099511627775) Z Q P Y K
/-- `Z`, `Q`: the lanes of the missing darts, `P`: their payments, `Y`: the sum of the payments -/
def lpI (K : Nat → Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ Z Q P Y => K Z Q P Y) (fun _ ih W Z Q P Y => rI0 (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) W Z Q P Y (ih (Nat.shiftRight W 108))) r
/-- `a` is contained in `b` -/
def sub (a b : Nat) : Bool := Nat.beq (Nat.lor a b) b
/-- every dart of `Z` has its opposite dart, and the opposite dart of a dart of `R` is a dart of `T`; `Z = T + R` -/
def rimT (Z T R : Nat) : Bool := and2 (Nat.beq (pre Z) (pre (opp Z))) (and2 (sub (pre R) (pre (opp T))) (sub (pre (opp R)) (pre T)))

/-! ### The missing triangles -/
/-- a triangle: weights `p q r` of its corners, `h` and charge `D1 D2 D3`, `n` and `q` `E1 E2 E3` of its sides, bound `m + 2^34` -/
def tl (B : Bk) (m p q r D1 D2 D3 E1 E2 E3 : Nat) : Bool :=
  okT B m (Nat.add (uH (Nat.add (Nat.add p q) (Nat.shiftRight D1 14)) (Nat.land D1 16383) E1 B.a) (Nat.add (uH (Nat.add (Nat.add q r) (Nat.shiftRight D2 14)) (Nat.land D2 16383) E2 B.b)
     (uH (Nat.add (Nat.add r p) (Nat.shiftRight D3 14)) (Nat.land D3 16383) E3 B.c)))
def wt (V v : Nat) : Nat := Nat.land (Nat.shiftRight V (Nat.mul 16 v)) 65535
def rt (R v : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 40 v)) 1099511627775
/-- (R1): the third corner has any degree; `M` the payments of the side and its ends -/
def lA (B : Bk) (D0 E0 cw p q D E M : Nat) (ds : List Dg) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ _ ih j => and2 (force (wV cw j) fun r => force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) fun m => tl B m p q r D D0 D0 E E0 E0) (ih (Nat.succ j))) ds
/-- (R1) for one rim side, `c` the vertices that close -/
def l1b (B : Bk) (D0 E0 cw V R c a b W : Nat) (ds : List Dg) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (force (wt V a) fun p => force (wt V b) fun q => force (Nat.land (Nat.shiftRight W 12) 268435455) fun D => force (Nat.land (Nat.shiftRight W 40) 268435455) fun E =>
    force (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.add (rt R a) (rt R b))) fun M => lA B D0 E0 cw p q D E M ds 0) true (bit c b)) true (bit c a)
def lp1 (B : Bk) (D0 E0 cw V R c : Nat) (ds : List Dg) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih W => and2 (l1b B D0 E0 cw V R c (Nat.land (Nat.shiftRight W 1) 31) (Nat.land (Nat.shiftRight W 7) 31) W ds) (ih (Nat.shiftRight W 108))) r
/-- the third side `a → b` of a missing triangle with two rim sides: not there / the missing dart of a rim side / the dart of a known triangle; `k` its lane in the known triangles, `e`, `f` its lanes in `Z`, `Q`, `o` the lane of the edge with the other sign -/
def l2d (B : Bk) (D0 E0 p q r D1 D3 E1 E3 M k e f m o : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (tl B (Nat.sub (Nat.add M m) 1683627180032) p q r D1 (Nat.land e 268435455) D3 E1 (Nat.land f 268435455) E3) (Bool.rec (motive := fun _ => Bool) true (tl B (Nat.sub M 1666447310848) p q r D1 D0 D3 E1 E0 E3) (Nat.beq o 0))
    (Nat.beq e 0)) (Nat.beq k 0)
def l2c (B : Bk) (D0 E0 T Z Q P p q r W W' M c c' : Nat) : Bool :=
  l2d B D0 E0 p q r (Nat.land (Nat.shiftRight W 12) 268435455) (Nat.land (Nat.shiftRight W' 12) 268435455) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W' 40) 268435455) M
    (dig 40 1099511627775 T c) (dig 40 1099511627775 Z c) (dig 40 1099511627775 Q c) (dig 40 1099511627775 P c) (dig 40 1099511627775 Z c')
/-- the triangle `v a b`, `v → a` and `b → v` missing darts of rim sides, `W`, `W'` their numbers -/
def l2b (B : Bk) (D0 E0 T Z Q P V R v a b W W' : Nat) : Bool :=
  l2c B D0 E0 T Z Q P (wt V (Nat.shiftRight v 1)) (wt V (Nat.shiftRight a 1)) (wt V (Nat.shiftRight b 1)) W W' (Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775))
     (Nat.add (rt R (Nat.shiftRight v 1)) (Nat.add (rt R (Nat.shiftRight a 1)) (rt R (Nat.shiftRight b 1))))) (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1)) (cd a (Nat.xor b 1) (Nat.shiftRight a 1) (Nat.shiftRight b 1))
/-- the inner loop: all missing darts `b → v` on both sheets -/
def l2i (B : Bk) (D0 E0 T Z Q P V R v a W : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih W' =>
    and2 (Bool.rec (motive := fun _ => Bool) true (l2b B D0 E0 T Z Q P V R v a (Nat.land W' 63) W W') (Nat.beq (Nat.land (Nat.shiftRight W' 6) 63) v))
     (and2 (Bool.rec (motive := fun _ => Bool) true (l2b B D0 E0 T Z Q P V R v a (Nat.xor (Nat.land (Nat.shiftRight W' 6) 63) 1) W W') (Nat.beq (Nat.land W' 63) (Nat.xor v 1))) (ih (Nat.shiftRight W' 108)))) r
/-- the missing dart `v → a`, `c` the vertices that do not close with one corner -/
def l2o (B : Bk) (D0 E0 T Z Q P V R c v a W r W0 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (l2i B D0 E0 T Z Q P V R v a W r W0) true (bit c (Nat.shiftRight v 1))) true (Nat.beq (Nat.land v 1) 1)
/-- (R2), (R3) -/
def lp2 (B : Bk) (D0 E0 T Z Q P V R c n W0 : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih W => and2 (force (Nat.land W 63) fun x => force (Nat.land (Nat.shiftRight W 6) 63) fun y => and2 (l2o B D0 E0 T Z Q P V R c x y W n W0)
    (l2o B D0 E0 T Z Q P V R c (Nat.xor y 1) (Nat.xor x 1) W n W0)) (ih (Nat.shiftRight W 108))) r

/-! ### The row -/
/-- `m` rim sides, `Wr` the payments of the marked corners, then the rim sides `Wi`; `T`, `Tq` the lanes of the known triangles -/
def rR4 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns m z h0 nq cw wd gd V Wp Ws Wr Wi wf C T Tq U : Nat) : Bool :=
  lpI (fun R Rq P U => force (Nat.add T R) fun Z => force (Nat.add Tq Rq) fun Q => lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun _ X Y E U1 V1 =>
    lpQ pr.path np Wp 0 0 0 fun S G t => lpR pr.star C D r wf ns Ws S G t fun S G t => and2 (Nat.blt t 1048576) (and2 (edT Z S z (Nat.shiftLeft h0 14)) (and2 (edQ Q nq) (and2 (rimT Z T R)
     (vR fd lo hi cw N C D Z n V Wr fun c w X0 => and2 (tot pr.budget (Nat.add r m) n z G U X0 (tt I X Y E U1 V1))
       (force (Nat.add (Nat.shiftLeft h0 14) (Nat.sub 8192 z)) fun D0 => and2 (lp1 B D0 nq cw V Wr c ds m Wi) (lp2 B D0 nq T Z Q P V Wr w m Wi m Wi))))))) m Wi 0 0 0 U
def rR3 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns m z h0 nq cw wd gd Wm V Wp Ws Wr wf : Nat) : Bool :=
  lpJ B V (fun C T Tq U => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (rR4 B fd pr lo hi I ds r n np ns m z h0 nq cw wd gd V Wp Ws Wr (Nat.shiftRight Wr (Nat.mul 40 n)) wf C T Tq U)) r wf Wm 0 0 0 0
def rR2 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e r n np ns m wd gd Wm V Wp Ws wf : Nat) : Bool :=
  rR3 B fd pr lo hi I ds r n np ns m (Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 16383) (Nat.land (Nat.shiftRight e 30) 268435455) (Nat.shiftRight e 58) wd gd
    Wm V Wp Ws (Nat.shiftRight Ws (Nat.mul 24 ns)) wf
def rR1 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w r n np ns m Wm V Wp : Nat) : Bool :=
  rR2 B fd pr lo hi I ds e r n np ns m (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255) Wm V Wp (Nat.shiftRight Wp (Nat.mul 56 np)) (Nat.shiftRight w 24)
def rR0 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w r n np ns m Wm V : Nat) : Bool := rR1 B fd pr lo hi I ds e w r n np ns m Wm V (Nat.shiftRight V (Nat.mul 16 n))
/-- **The test of a row with rim layer** -/
def rowR (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) (Nat.land w 255)) (and2 (Nat.ble (Nat.land w 255) 80)
    (rR0 B fd pr lo hi I ds e w (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) (Nat.land (Nat.shiftRight W 24) 255) (Nat.shiftRight W 48)
      (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 208 (Nat.land w 255)))))
end Lines.Forbid.G.Rr
