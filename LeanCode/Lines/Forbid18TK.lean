module
public import Lines.RimBlkK

/-! # A cheaper form of the packed rows with rim layer, Init only

`blkT` gives `true` only if `blkR` of `Lines/RimBlkK.lean` does (`Lines/Forbid18T.lean`); the format of the blocks is the same. It accepts only rows in which every side has the same slope and curvature `nq`
(all rows of our tables). Differences: this common part of all triangles is computed once for a row (`nQ`, `nT`), a product with the factor 0 is not formed (`u1`), no lanes for the slopes, (R1) with one degree if all degrees
have the same weight and price (`ds1`), and (R2), (R3) find the rim sides that end in a vertex by one comparison of all labels at the same time (`fnd`). -/

@[expose] public noncomputable section
namespace Lines.Forbid.G.Rt
open Lines.Forbid.G.Rr
open Lines.Forbid.V18 (one spr eN Vl)
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-- the lowest bits of the lanes of 108 bits -/
def I108 (n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 108 n)) 1) 324518553658426726783156020576255
def fn2 (I D : Nat) : Nat := Nat.land (Nat.xor (Nat.lor (Nat.lor D (Nat.shiftRight D 2)) (Nat.shiftRight D 4)) I) I
def fnd (I E v : Nat) : Nat := fn2 I (Nat.lor (Nat.xor E (Nat.mul I v)) (Nat.shiftRight (Nat.xor E (Nat.mul I v)) 1))
def lan (W M : Nat) : Nat := Nat.div (Nat.land W (Nat.mul M 324518553658426726783156020576255)) M
/-- `(v - c) U` or `(c - v) L` -/
def u1 (c v U L : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.mul (Nat.sub c v) L) (Nat.mul (Nat.sub v c) U) (Nat.ble c v)
/-- the test of a triangle, `NQ` the common part -/
def tT (B : Bk) (NQ m p q r D1 D2 D3 : Nat) : Bool :=
  okT B m (Nat.add NQ (Nat.add (Nat.add (u1 65536 (Nat.add (Nat.add p q) (Nat.shiftRight D1 14)) B.a.AU B.a.AL) (u1 8192 (Nat.land D1 16383) B.a.XU B.a.XL))
    (Nat.add (Nat.add (u1 65536 (Nat.add (Nat.add q r) (Nat.shiftRight D2 14)) B.b.AU B.b.AL) (u1 8192 (Nat.land D2 16383) B.b.XU B.b.XL))
      (Nat.add (u1 65536 (Nat.add (Nat.add r p) (Nat.shiftRight D3 14)) B.c.AU B.c.AL) (u1 8192 (Nat.land D3 16383) B.c.XU B.c.XL)))))
/-- the common part of a missing triangle at one rim side -/
def nT (B : Bk) (NQ D0 : Nat) : Nat := Nat.add NQ (Nat.add (u1 8192 (Nat.land D0 16383) B.b.XU B.b.XL) (u1 8192 (Nat.land D0 16383) B.c.XU B.c.XL))
def tT1 (B : Bk) (N2 h m p q r D : Nat) : Bool :=
  okT B m (Nat.add N2 (Nat.add (Nat.add (u1 65536 (Nat.add (Nat.add p q) (Nat.shiftRight D 14)) B.a.AU B.a.AL) (u1 8192 (Nat.land D 16383) B.a.XU B.a.XL))
    (Nat.add (u1 65536 (Nat.add (Nat.add q r) h) B.b.AU B.b.AL) (u1 65536 (Nat.add (Nat.add r p) h) B.c.AU B.c.AL))))

def q3 (nq : Nat) : Nat := Nat.add nq (Nat.add (Nat.shiftLeft nq 28) (Nat.shiftLeft nq 56))
def tJ3 (B : Bk) (NQ p q r a b c i j k m D1 D2 D3 C Z Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (tT B NQ m p q r D1 D2 D3)
    (K (Nat.add C (Nat.add (Nat.pow 256 a) (Nat.add (Nat.pow 256 b) (Nat.pow 256 c))))
      (Nat.add Z (Nat.add (Nat.shiftLeft (Nat.add 268435456 D1) (Nat.mul 40 i)) (Nat.add (Nat.shiftLeft (Nat.add 268435456 D2) (Nat.mul 40 j)) (Nat.shiftLeft (Nat.add 268435456 D3) (Nat.mul 40 k)))))
      (Nat.add Y m))
def tJ1 (B : Bk) (NQ n3 V x y u W C Z Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 124) 19342813113834066795298815) n3)
  (tJ3 B NQ (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight x 1))) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight y 1))) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight u 1))) 65535)
    (Nat.shiftRight x 1) (Nat.shiftRight y 1) (Nat.shiftRight u 1) (cd x y (Nat.shiftRight x 1) (Nat.shiftRight y 1)) (cd y u (Nat.shiftRight y 1) (Nat.shiftRight u 1)) (cd u x (Nat.shiftRight u 1) (Nat.shiftRight x 1))
    (Nat.land W 1099511627775) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W 68) 268435455)
    (Nat.land (Nat.shiftRight W 96) 268435455) C Z Y K)
def tpJ (B : Bk) (NQ n3 V : Nat) (K : Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ C Z Y => K C Z Y) (fun _ ih w W C Z Y =>
    tJ1 B NQ n3 V (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) W C Z Y (ih (Nat.shiftRight w 18) (Nat.shiftRight W 208))) r
/-! rim sides -/
def tI1 (c D m Z P Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  K (Nat.add Z (Nat.shiftLeft (Nat.add 268435456 D) (Nat.mul 40 c))) (Nat.add P (Nat.shiftLeft m (Nat.mul 40 c))) (Nat.add Y m)
def tI0 (nq x y W Z P Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 40) 268435455) nq) (tI1 (cd x y (Nat.shiftRight x 1) (Nat.shiftRight y 1)) (Nat.land (Nat.shiftRight W 12) 268435455) (Nat.land (Nat.shiftRight W 68) 1099511627775) Z P Y K)
def tpI (nq : Nat) (K : Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ Z P Y => K Z P Y) (fun _ ih W Z P Y => tI0 nq (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) W Z P Y (ih (Nat.shiftRight W 108))) r
/-- weight and price of the degree number `j` in one number -/
def fld (cw j : Nat) : Nat := Nat.land (Nat.shiftRight cw (Nat.mul 56 j)) 72057594037927935
/-- all degrees have the same weight and price; then one degree is enough for (R1) -/
def alq (cw : Nat) (ds : List Dg) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ _ ih j => and2 (Nat.beq (fld cw j) (fld cw 0)) (ih (Nat.succ j))) ds
def ds1 (cw : Nat) (ds : List Dg) : List Dg := Bool.rec (motive := fun _ => List Dg) ds (List.rec (motive := fun _ => List Dg) [] (fun d _ _ => [d]) ds) (alq cw ds 0)

def tA (B : Bk) (N2 h cw p q D M : Nat) (ds : List Dg) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ _ ih j => and2 (force (wV cw j) fun r => force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) fun m => tT1 B N2 h m p q r D) (ih (Nat.succ j))) ds
def t1b (B : Bk) (N2 h cw V R c a b W : Nat) (ds : List Dg) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (force (Rr.wt V a) fun p => force (Rr.wt V b) fun q => force (Nat.land (Nat.shiftRight W 12) 268435455) fun D =>
    force (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.add (rt R a) (rt R b))) fun M => tA B N2 h cw p q D M ds 0) true (bit c b)) true (bit c a)
def tp1 (B : Bk) (N2 h cw V R c : Nat) (ds : List Dg) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih W => and2 (t1b B N2 h cw V R c (Nat.land (Nat.shiftRight W 1) 31) (Nat.land (Nat.shiftRight W 7) 31) W ds) (ih (Nat.shiftRight W 108))) r
/-! (R2), (R3) -/
def t2d (B : Bk) (NQ D0 p q r D1 D3 M k e m o : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (tT B NQ (Nat.sub (Nat.add M m) 1683627180032) p q r D1 (Nat.land e 268435455) D3) (Bool.rec (motive := fun _ => Bool) true (tT B NQ (Nat.sub M 1666447310848) p q r D1 D0 D3) (Nat.beq o 0))
    (Nat.beq e 0)) (Nat.beq k 0)
def t2b (B : Bk) (NQ D0 T Z P V R v a b W W' : Nat) : Bool :=
  t2d B NQ D0 (Rr.wt V (Nat.shiftRight v 1)) (Rr.wt V (Nat.shiftRight a 1)) (Rr.wt V (Nat.shiftRight b 1)) (Nat.land (Nat.shiftRight W 12) 268435455) (Nat.land (Nat.shiftRight W' 12) 268435455)
    (Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775)) (Nat.add (rt R (Nat.shiftRight v 1)) (Nat.add (rt R (Nat.shiftRight a 1)) (rt R (Nat.shiftRight b 1)))))
    (dig 40 1099511627775 T (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1))) (dig 40 1099511627775 Z (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1)))
    (dig 40 1099511627775 P (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1))) (dig 40 1099511627775 Z (cd a (Nat.xor b 1) (Nat.shiftRight a 1) (Nat.shiftRight b 1)))
/-- the lowest bit of `M` -/
def low (M : Nat) : Nat := Nat.sub M (Nat.land M (Nat.sub M 1))
/-- the rim sides with a bit in `M`, at most `f` of them; `g` the label of the other end -/
def t2n (B : Bk) (NQ D0 T Z P V R v a W W0 : Nat) (g : Nat → Nat) (f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun M => Nat.beq M 0) (fun _ ih M => Bool.rec (motive := fun _ => Bool)
    (force (low M) fun l => and2 (force (lan W0 l) fun W' => force (g W') fun b => t2b B NQ D0 T Z P V R v a b W W') (ih (Nat.sub M l))) true (Nat.beq M 0)) f
/-- (R2), (R3) for the missing dart `v → a`, `c` the vertices that do not close with one corner -/
def t2o (B : Bk) (NQ D0 T Z P V R c v a W r W0 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (and2 (t2n B NQ D0 T Z P V R v a W W0 (fun W' => Nat.land W' 63) 8 (fnd (I108 r) (Nat.shiftRight W0 6) v))
    (t2n B NQ D0 T Z P V R v a W W0 (fun W' => Nat.xor (Nat.land (Nat.shiftRight W' 6) 63) 1) 8 (fnd (I108 r) W0 (Nat.xor v 1)))) true (bit c (Nat.shiftRight v 1))) true (Nat.beq (Nat.land v 1) 1)
def tp2 (B : Bk) (NQ D0 T Z P V R c n W0 : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih W => and2 (force (Nat.land W 63) fun x => force (Nat.land (Nat.shiftRight W 6) 63) fun y => and2 (t2o B NQ D0 T Z P V R c x y W n W0)
    (t2o B NQ D0 T Z P V R c (Nat.xor y 1) (Nat.xor x 1) W n W0)) (ih (Nat.shiftRight W 108))) r

def rT4 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns m z h0 nq cw wd gd NQ V Wp Ws Wr Wi wf C T U : Nat) : Bool :=
  tpI nq (fun R P U => force (Nat.add T R) fun Z => lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun _ X Y E U1 V1 =>
    lpQ pr.path np Wp 0 0 0 fun S G t => lpR pr.star C D r wf ns Ws S G t fun S G t => and2 (Nat.blt t 1048576) (and2 (edT Z S z (Nat.shiftLeft h0 14)) (and2 (rimT Z T R)
     (vR fd lo hi cw N C D Z n V Wr fun c w X0 => and2 (tot pr.budget (Nat.add r m) n z G U X0 (tt I X Y E U1 V1))
       (force (Nat.add (Nat.shiftLeft h0 14) (Nat.sub 8192 z)) fun D0 => and2 (tp1 B (nT B NQ D0) h0 cw V Wr c (ds1 cw ds) m Wi) (tp2 B NQ D0 T Z P V Wr w m Wi m Wi)))))) m Wi 0 0 U
def rT3 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns m z h0 nq cw wd gd Wm V Wp Ws Wr wf : Nat) : Bool :=
  force (q3 nq) fun n3 => tpJ B (nQ B (Nat.land nq 16383) (Nat.shiftRight nq 14)) n3 V (fun C T U => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (rT4 B fd pr lo hi I ds r n np ns m z h0 nq cw wd gd (nQ B (Nat.land nq 16383) (Nat.shiftRight nq 14)) V Wp Ws Wr (Nat.shiftRight Wr (Nat.mul 40 n)) wf C T U)) r wf Wm 0 0 0
def rT2 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e r n np ns m wd gd Wm V Wp Ws wf : Nat) : Bool :=
  force (Nat.land (Nat.shiftRight e 30) 268435455) fun nq => force (Nat.land (Nat.shiftRight e 16) 16383) fun h0 =>
  rT3 B fd pr lo hi I ds r n np ns m (Nat.land e 65535) h0 nq (Nat.shiftRight e 58) wd gd
    Wm V Wp Ws (Nat.shiftRight Ws (Nat.mul 24 ns)) wf
def rT1 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w r n np ns m Wm V Wp : Nat) : Bool :=
  rT2 B fd pr lo hi I ds e r n np ns m (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255) Wm V Wp (Nat.shiftRight Wp (Nat.mul 56 np)) (Nat.shiftRight w 24)
def rT0 (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w r n np ns m Wm V : Nat) : Bool := rT1 B fd pr lo hi I ds e w r n np ns m Wm V (Nat.shiftRight V (Nat.mul 16 n))
def rowT (B : Bk) (fd : Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) (Nat.land w 255)) (and2 (Nat.ble (Nat.land w 255) 80)
    (rT0 B fd pr lo hi I ds e w (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) (Nat.land (Nat.shiftRight W 24) 255) (Nat.shiftRight W 48)
      (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 208 (Nat.land w 255)))))
def oneT (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (and2 (Nat.blt 0 (Nat.land (Nat.shiftRight W 24) 255)) (rowT B fd pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W))) (exF I ds w) (Nat.beq W 0)
def rowsT (B : Bk) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneT B fd pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws
def blkT (B : Bk) (tq : Tq) (fd : V18.Vl) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k L _ => List.rec (motive := fun _ => Bool) false (fun PT L _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsG B tq b E k) (rowsT B fd pr lo hi I ds b E k PT Ws 0)) L) L) L
end Lines.Forbid.G.Rt
