module
public import Lines.ForbidBK

/-! # Small forbidden maps: rows with one slope and one curvature, Init only

A cheaper test for the rows whose sides all have the linear and quadratic coefficient of the sides outside the pattern (only the constant coefficient `h` of an edge with two triangles is free).

A row: 48 bits as in `Lines/ForbidFK.lean`; for every triangle 124 bits: bound `+ 2^34` (40 bits), then for its three sides 28 bits each: charge `+ 2^13` (14 bits), `h` (14 bits); weights of the vertices `+ 2^15` (16);
paths and stars as before. There is no list of edges: every side writes `2^28 +` its 28 bits into the lane of its dart (lanes of 40 bits in one long number `Z`), and `edT` compares all edges at the same time. One loop over
the triangles does all work of a triangle. The linear and quadratic part `NQ` is the same number for all triangles of a row. Every long number of the table has one more lane with the value 1 (`blT`), so the sum of the absolute
values of the coefficients can be read from the sum. Weights and prices are forced to numerals, so equal tests are done once (the kernel keeps the value of closed terms). -/

@[expose] public noncomputable section
namespace Lines.Forbid.G
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-! ### The table with one more lane -/
/-- `2^93636`, the additional lane, and a bound of the numbers of the table -/
def lT : Nat := Nat.shiftLeft 1 93636
def lU : Nat := Nat.shiftLeft 1 93619
/-- one more lane, with the value 1 -/
def tp (x : Nat) : Nat := Nat.add x lT
def sdT (k : Sd) : Sd := ⟨tp k.AU, tp k.AL, tp k.XU, tp k.XL, tp k.NU, tp k.QU, k.QL, k.R⟩
def blT (B : Bk) : Bk := ⟨sdT B.a, sdT B.b, sdT B.c, B.one, B.hi, B.fu⟩
/-- all numbers of the block are small enough -/
def tpS (k : Sd) : Bool :=
  let c := fun x => Nat.ble x lU
  c k.AU && (c k.AL && (c k.XU && (c k.XL && (c k.NU && c k.QU))))
def tpOK (B : Bk) : Bool := tpS B.a && (tpS B.b && (tpS B.c && Nat.blt (Tammes.CertK.Blk.ins 12582912 12582912 12582912 B) lT))
def okT1 (B : Bk) (S A M : Nat) : Bool :=
  and2 (Nat.ble A 65535) (and2 (Nat.ble 17179869184 M) (Nat.beq (Nat.land (Nat.add S (Nat.mul (Nat.sub 51539607551 M) B.one)) (Tammes.CertK.Blk.ins 12582912 12582912 12582912 B)) 0))
/-- the test of a triangle: `m` the bound, `S` the sum with the additional lane -/
def okT (B : Bk) (m S : Nat) : Bool := okT1 B S (Nat.shiftRight S 93636) (Nat.add m (Nat.mul 262144 (Nat.shiftRight S 93636)))
/-- weight and charge of a side, `v = W + 2^16`, `x = b + 2^13` -/
def wR (v : Nat) (k : Sd) : Nat := Nat.add (Nat.mul (Nat.sub v 65536) k.AU) (Nat.mul (Nat.sub 65536 v) k.AL)
def xR (x : Nat) (k : Sd) : Nat := Nat.add (Nat.mul (Nat.sub x 8192) k.XU) (Nat.mul (Nat.sub 8192 x) k.XL)
def nR (n q : Nat) (k : Sd) : Nat := Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU)
/-- the linear and quadratic part of a triangle -/
def nQ (B : Bk) (n q : Nat) : Nat := Nat.add (nR n q B.a) (Nat.add (nR n q B.b) (nR n q B.c))
/-- the charges of a triangle outside the pattern -/
def nX (B : Bk) (x : Nat) : Nat := Nat.add (xR x B.a) (Nat.add (xR x B.b) (xR x B.c))

/-! ### The triangles of the pattern

Everything is written out: one definition less is one step less for the kernel. -/
/-- a side: `v = W + 2^16` and `x = b + 2^13` -/
def uR (v x : Nat) (k : Sd) : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.sub v 65536) k.AU) (Nat.mul (Nat.sub 65536 v) k.AL)) (Nat.add (Nat.mul (Nat.sub x 8192) k.XU) (Nat.mul (Nat.sub 8192 x) k.XL))
def lH3 (B : Bk) (NQ p q r a b c i j k m D1 D2 D3 C Z Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (okT B m (Nat.add NQ (Nat.add (uR (Nat.add (Nat.add p q) (Nat.shiftRight D1 14)) (Nat.land D1 16383) B.a) (Nat.add (uR (Nat.add (Nat.add q r) (Nat.shiftRight D2 14)) (Nat.land D2 16383) B.b)
     (uR (Nat.add (Nat.add r p) (Nat.shiftRight D3 14)) (Nat.land D3 16383) B.c)))))
    (K (Nat.add C (Nat.add (Nat.pow 256 a) (Nat.add (Nat.pow 256 b) (Nat.pow 256 c))))
      (Nat.add Z (Nat.add (Nat.shiftLeft (Nat.add 268435456 D1) (Nat.mul 40 i)) (Nat.add (Nat.shiftLeft (Nat.add 268435456 D2) (Nat.mul 40 j)) (Nat.shiftLeft (Nat.add 268435456 D3) (Nat.mul 40 k))))) (Nat.add Y m))
def lH2 (B : Bk) (NQ V x y u a b c m D1 D2 D3 C Z Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  lH3 B NQ (Nat.land (Nat.shiftRight V (Nat.mul 16 a)) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 b)) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 c)) 65535) a b c (cd x y a b) (cd y u b c) (cd u x c a) m D1 D2 D3 C Z Y K
def lH1 (B : Bk) (NQ V x y u W C Z Y : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  lH2 B NQ V x y u (Nat.shiftRight x 1) (Nat.shiftRight y 1) (Nat.shiftRight u 1) (Nat.land W 1099511627775) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W 68) 268435455)
    (Nat.land (Nat.shiftRight W 96) 268435455) C Z Y K
/-- the triangles; `w` the pattern, `W` the row; `C`: number of corners at every vertex, `Z`: the lanes of the darts, `Y`: the sum of the bounds -/
def lpH (B : Bk) (NQ V : Nat) (K : Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ C Z Y => K C Z Y) (fun _ ih w W C Z Y =>
    lH1 B NQ V (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) W C Z Y (ih (Nat.shiftRight w 18) (Nat.shiftRight W 124))) r

/-! ### Paths and stars, multipliers in lanes of 40 bits -/
def lP0 (m c b S : Nat) (K : Nat → Nat → Bool) : Bool := K b (Nat.add S (put 40 m (ky c)))
/-- the steps of a path from `x` to its antipode -/
def lpP (m x r : Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Bool) → Bool) (fun _ a S K => and2 (Nat.beq a (Nat.xor x 1)) (K S))
    (fun _ ih W a S K => lP0 m (cd a (Nat.land W 63) (Nat.shiftRight a 1) (Nat.shiftRight (Nat.land W 63) 1)) (Nat.land W 63) S fun b S => ih (Nat.shiftRight W 6) b S K) r
def lQ2 (W S G Z m n f x : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble 2 n) (and2 (Nat.blt 0 (Nat.mul m f)) (lpP m x n (Nat.shiftRight W 26) x S fun S => K S (Nat.add G (Nat.mul m f)) (Nat.add Z (Nat.mul m n))))
def lQ1 (pa : Nat → Nat) (W S G Z m n : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lQ2 W S G Z m n (pa n) (Nat.land (Nat.shiftRight W 20) 63) K
/-- the paths; `S`: the multipliers of the edges (40 bits), `G`: the gain, `Z`: the sum of all multipliers -/
def lpQ (pa : Nat → Nat) (r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool) (fun _ S G Z K => K S G Z) (fun _ ih W S G Z K =>
    lQ1 pa W S G Z (Nat.land W 65535) (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) fun S G Z => ih (Nat.shiftRight W 56) S G Z K) r
/-- the edge of the star of `v` at a corner: `x` its label, `i j k` the sides of the triangle, `i` starts and `k` ends in the corner -/
def st (m v x a i j k : Nat) (rim : Bool) (S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) S (Nat.add S (put 40 m (ky (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) i k (Nat.beq (Nat.land x 1) 0)) j rim)))) (Nat.beq a v)
def sF1 (m v : Nat) (rim : Bool) (x y u a b c S : Nat) : Nat :=
  st m v u c (cd u x c a) (cd x y a b) (cd y u b c) rim (st m v y b (cd y u b c) (cd u x c a) (cd x y a b) rim (st m v x a (cd x y a b) (cd y u b c) (cd u x c a) rim S))
def sF0 (m v : Nat) (rim : Bool) (x y u S : Nat) : Nat := sF1 m v rim x y u (Nat.shiftRight x 1) (Nat.shiftRight y 1) (Nat.shiftRight u 1) S
/-- the star of `v`: all triangles of the pattern `w` -/
def lpS (m v : Nat) (rim : Bool) (r : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ S => S) (fun _ ih w S => ih (Nat.shiftRight w 18) (sF0 m v rim (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) S)) r
def lR2 (r w : Nat) (S G Z m v d f c : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble 1 d) (and2 (Nat.beq c d) (and2 (Nat.blt 0 f) (K (lpS m v (Nat.ble d 5) r w S) (Nat.add G (Nat.mul m f)) (Nat.add Z (Nat.mul m d)))))
def lR1 (sa : Nat → Nat) (C r w : Nat) (S G Z m v d : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lR2 r w S G Z m v d (sa d) (dig 8 255 C v) K
def lR0 (sa : Nat → Nat) (C D r w : Nat) (S G Z m v : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lR1 sa C r w S G Z m v (dig 8 255 D v) K
def lpR (sa : Nat → Nat) (C D rf w : Nat) (r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool) (fun _ S G Z K => K S G Z) (fun _ ih W S G Z K =>
    lR0 sa C D rf w S G Z (Nat.land W 65535) (Nat.land (Nat.shiftRight W 16) 255) fun S G Z => ih (Nat.shiftRight W 24) S G Z K) r

/-! ### All edges at the same time

Lanes of 40 bits, one for every code `64 x + y` of a dart; an edge has the lane `k` of its dart with an even first label; the lane of the opposite dart is `k xor 65`, that is `k + 65` for even `k` and `k + 63` for odd `k`. -/
/-- `1` in the lanes `k < 4096` with bit 6 zero, bit 0 zero -/
def J0 : Nat := Nat.mul (Nat.div (Nat.sub (Nat.pow 2 2560) 1) (Nat.sub (Nat.pow 2 80) 1)) (Nat.div (Nat.sub (Nat.pow 2 163840) 1) (Nat.sub (Nat.pow 2 5120) 1))
/-- `1` in all lanes `k < 4096` with bit 6 zero -/
def J : Nat := Nat.mul J0 1099511627777
def Mx : Nat := Nat.mul J 16383
def Mh : Nat := Nat.mul J 268419072
def Ml : Nat := Nat.mul J 268435455
def Mb : Nat := Nat.mul J 268435456
def M0 : Nat := Nat.mul J0 536870911
/-- the bits 29 to 39 of all lanes, and the lanes of the codes whose two labels belong to the same vertex -/
def Mt : Nat := Nat.lor (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 163840) 1) 1099511627775) 1098974756864)
  (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 166400) 1) (Nat.sub (Nat.pow 2 5200) 1)) (Nat.mul (Nat.sub (Nat.pow 2 80) 1) (Nat.add (Nat.pow 2 2560) 1)))
/-- the lanes of the opposite darts -/
def opp (Z : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight Z 2600) M0) (Nat.shiftLeft (Nat.land (Nat.shiftRight Z 2560) M0) 40)
/-- presence of the darts -/
def pre (E : Nat) : Nat := Nat.land (Nat.shiftRight E 28) J
/-- `S` the multipliers, `z` the charge, `h` the constant coefficient of an edge with one triangle; `P`, `Q` the presence of the darts `E`, `O` -/
def edT2 (S z h E O P Q : Nat) : Bool :=
  and2 (Nat.beq (Nat.add (Nat.land E Mh) (Nat.mul Q h)) (Nat.add (Nat.land O Mh) (Nat.mul P h)))
   (Nat.beq (Nat.land (Nat.add (Nat.add (Nat.add (Nat.land E Mx) (Nat.land O Mx)) (Nat.mul z (Nat.add P Q))) (Nat.add J (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add P Q)))))) Mb) Mb)
def edT1 (Z S z h : Nat) : Bool := edT2 S z h Z (opp Z) (pre Z) (pre (opp Z))
def edT (Z S z h : Nat) : Bool := and2 (Nat.beq (Nat.land Z Mt) 0) (edT1 Z S z h)
/-- the edges -/
def edE (Z : Nat) : Nat := Nat.lor (pre Z) (pre (opp Z))
/-- the sums over all rows of 128 lanes -/
def edC (Z : Nat) : Nat := Nat.mod (edE Z) (Nat.sub (Nat.pow 2 5120) 1)
/-- a number of edges at the vertex `v` -/
def edN (Z v : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.land (Nat.shiftRight (edE Z) (Nat.mul 5120 v)) (Nat.sub (Nat.pow 2 2560) 1)) 1099511627775) (Nat.mod (Nat.land (Nat.shiftRight (edC Z) (Nat.mul 80 v)) (Nat.sub (Nat.pow 2 80) 1)) 1099511627775)

/-! ### The vertices -/
/-- weight and price of the degree number `j` -/
def wV (cw j : Nat) : Nat := Nat.land (Nat.shiftRight cw (Nat.mul 56 j)) 65535
def pV (cw j : Nat) : Nat := Nat.mul (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775) 10000000000
/-- the ends of the angle of `k` corners at a vertex of degree `d` -/
def e1V (lo hi k d : Nat) : Nat := mx (Nat.mul k lo) (Nat.sub 4117748322795520 (Nat.mul (Nat.sub d k) hi))
def e2V (lo hi k d : Nat) : Nat := mn (Nat.mul k hi) (Nat.sub 4117748322926592 (Nat.mul (Nat.sub d k) lo))
/-- price of `k` corners -/
def aV (cw k j : Nat) : Nat := Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul k (pV cw j))) (Nat.mul k c39)
/-- `cor` without a case distinction -/
def cV (lo hi cw k s j d : Nat) : Nat := Nat.sub (Nat.add (aV cw k j) (Nat.mul (Nat.sub s (wV cw j)) (e1V lo hi k d))) (Nat.mul (Nat.sub (wV cw j) s) (e2V lo hi k d))
/-- `2 ^ 200` -/
def b200 : Nat := 1606938044258990275541962092341162602522202993782792835301376
/-- a penalty if no vertex of this degree is free -/
def qV (N d m : Nat) : Nat := Nat.mul b200 (Nat.sub 1 (Nat.sub m (dig 8 255 N d)))
/-- the degree of the vertex is not known: at least `b`, and a vertex of this degree is free -/
def uV (lo hi cw N b k s j d m : Nat) : Nat := Nat.add (cV lo hi cw k s j d) (Nat.add (Nat.mul b200 (Nat.sub b d)) (qV N d m))
abbrev Vr := (Nat → Nat → Nat → Nat) → Nat
/-- the smallest value over a list of degrees: number, degree, largest number of lines -/
def mnL (l : List (Nat × Nat × Nat)) (f : Nat → Nat → Nat → Nat) : Nat := List.rec (motive := fun _ => Nat) big (fun t _ ih => mn (f t.1 t.2.1 t.2.2) ih) l
def vrL (ds : List Dg) (i : Nat) : List (Nat × Nat × Nat) := List.rec (motive := fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => []) (fun e _ ih i => (i, e.d, e.m) :: ih (Nat.succ i)) ds i
/-- `b` edges, `k` corners, the known degree `d0` or 0 (the degrees are `bs`, `bs + 1`, …), weight `s` -/
def lVG (mnF : Vr) (bs lo hi cw N b d0 : Nat) (K : Nat → Bool) (k s : Nat) : Bool :=
  and2 (Nat.ble 1 k) (Bool.rec (motive := fun _ => Bool) (and2 (Nat.ble k d0) (K (cV lo hi cw k s (Nat.sub d0 bs) d0))) (force b fun b => and2 (Nat.ble k b) (K (mnF (uV lo hi cw N b k s)))) (Nat.beq d0 0))
/-- `X`: the sum over the vertices -/
def lpVG (mnF : Vr) (bs : Nat) (lo hi cw N C D Z : Nat) (K : Nat → Bool) (r : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ X => K X) (fun _ ih W i X =>
    force (dig 8 255 C i) fun k => force (Nat.land W 65535) fun s => lVG mnF bs lo hi cw N (edN Z i) (dig 8 255 D i) (fun v => ih (Nat.shiftRight W 16) (Nat.succ i) (Nat.add X v)) k s) r

/-! ### The row -/
/-- `K1`: the vertices, then the total -/
def rG3 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n np ns z h0 NQ cw wd gd Wm V Wp Ws wf : Nat) : Bool :=
  lpH B NQ V (fun C Z U => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun _ X Y E U1 V1 =>
    lpQ pr.path np Wp 0 0 0 fun S G T => lpR pr.star C D r wf ns Ws S G T fun S G T => and2 (Nat.blt T 1048576) (and2 (edT Z S z (Nat.shiftLeft h0 14))
     (lpVG mnF bs lo hi cw N C D Z (fun X0 => tot pr.budget r n z G U X0 (tt I X Y E U1 V1)) n V 0 0)))) r wf Wm 0 0 0
def rG2 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e r n np ns wd gd Wm V Wp wf : Nat) : Bool :=
  rG3 B mnF bs pr lo hi I ds r n np ns (Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 16383) (nQ B (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383)) (Nat.shiftRight e 58) wd gd
    Wm V Wp (Nat.shiftRight Wp (Nat.mul 56 np)) wf
def rG1 (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W r n np ns Wm V : Nat) : Bool :=
  rG2 B mnF bs pr lo hi I ds e r n np ns (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255) Wm V (Nat.shiftRight V (Nat.mul 16 n)) (Nat.shiftRight w 24)
/-- **The test of a row** -/
def rowG (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) (Nat.land w 255)) (and2 (Nat.ble (Nat.land w 255) 80)
    (rG1 B mnF bs pr lo hi I ds e w W (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) (Nat.shiftRight W 48)
      (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 124 (Nat.land w 255)))))

/-! ### The triangles outside the pattern -/
def tO2 (B : Bk) (NX u v w P : Nat) : Bool := okT B (Nat.sub P 1632087572480) (Nat.add NX (Nat.add (wR u B.a) (Nat.add (wR v B.b) (wR w B.c))))
/-- a triangle: `h` the constant coefficient, `NX` the common part, then weights and prices of the three degrees -/
def tO (B : Bk) (h NX a b c p q r : Nat) : Bool := tO2 B NX (Nat.add (Nat.add a b) h) (Nat.add (Nat.add b c) h) (Nat.add (Nat.add a c) h) (Nat.add p (Nat.add q r))
/-- the test for all triples of degrees, from weights and prices; the family gives one long formula that forces them -/
abbrev Tq := (Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
def comG (B : Bk) (tq : Tq) (e : Nat) : Bool :=
  and2 (Nat.ble (Nat.land e 65535) 8192) (tq (wO e) (pO e) (tO B (Nat.land (Nat.shiftRight e 16) 16383) (Nat.add (nQ B (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383)) (nX B (Nat.sub 8192 (Nat.land e 65535))))))
def comsG (B : Bk) (tq : Tq) (b E k : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and2 (comG B tq (dig b (Nat.sub (Nat.pow 2 b) 1) E i)) ih) k

/-! ### Blocks -/
def oneG (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (rowG B mnF bs pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W)) (exF I ds w) (Nat.beq W 0)
def rowsG (B : Bk) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneG B mnF bs pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws
/-- all tests of a block, `B` the table with the additional lane -/
def blkG (B : Bk) (tq : Tq) (mnF : Vr) (bs : Nat) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k L _ => List.rec (motive := fun _ => Bool) false (fun PT L _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsG B tq b E k) (rowsG B mnF bs pr lo hi I ds b E k PT Ws 0)) L) L) L
end Lines.Forbid.G
