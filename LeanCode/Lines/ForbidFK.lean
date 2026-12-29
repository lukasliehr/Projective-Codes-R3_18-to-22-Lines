module
public import Lines.ForbidK

/-! # Small forbidden maps: the fast test of one row, Init only

The same test as `rowOK` of `Lines/ForbidK.lean` with packed numbers. All numbers are natural numbers, with an offset where they can be negative; the sums over the corners, the edges and the length inequalities are
digits of one long number (`dig`, `put`). Nothing is forced: the kernel keeps the value of every closed term that it has evaluated, and one step of a function with many arguments is much cheaper than
a chain of `force`. `Lines/ForbidF.lean`: a row that passes this test passes `rowOK`.

A row: 48 bits (number of the shared numbers, numbers of the triangles, vertices, edges, paths, stars, 8 bits each); bounds of the triangles `+ 2^34` (40 bits), weights of the vertices `+ 2^15` (16), edges (84: key 12,
convexity 3 x 14, charges `+ 2^14` 2 x 15), paths (56: multiplier 16, length 4, labels 6 each), stars (24: multiplier 16, vertex). The shared numbers: charge (16), convexity (3 x 14), for every degree
weight `+ 2^15` (16) and price `+ 2^39` (40). -/

@[expose] public noncomputable section
namespace Lines.Forbid
open Tammes.FaceK (and2)
open Tammes.CertK.Blk (Bk Sd)
set_option linter.unusedVariables false

/-- the digit `k` of `T`: `w` bits, `m = 2^w - 1` -/
def dig (w m T k : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul w k)) m
/-- `x` times `2^(w k)` -/
def put (w x k : Nat) : Nat := Nat.shiftLeft x (Nat.mul w k)

/-! ### One triangle

The kernel needs about 30 us for one step of `List.rec` and 5 us for one step of `Bool.rec`, but only 1 to 2 us for an operation with small numbers and about 5 us for one with the long numbers of a block (22 KB). So the
test of a triangle is one closed formula: no list of blocks (the table has one block `B`), no case distinction for the signs (`a - b` is `0` for `a < b`). `sF`, `fin1`, `sT`, `tF2`, `cT` are the same test in the form of
the library; they are used in the proofs only. -/
/-- a side: `|W|`, `|b|`, `n`, `q`; the functions for the signs of `W` and `b` -/
def g1 (w x n q : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul w k.AU) (Nat.mul x k.XU)) (Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU))
def g2 (w x n q : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul w k.AU) (Nat.mul x k.XL)) (Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU))
def g3 (w x n q : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul w k.AL) (Nat.mul x k.XU)) (Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU))
def g4 (w x n q : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul w k.AL) (Nat.mul x k.XL)) (Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU))
def su (w x n q : Nat) : Nat := Nat.add (Nat.add w x) (Nat.add n q)
/-- a side with `v = W + 2^16`, `x = b + 2^14` -/
def sF (v x n q : Nat) (f : Nat → (Sd → Nat) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (f (su (Nat.sub 65536 v) (Nat.sub 16384 x) n q) (g4 (Nat.sub 65536 v) (Nat.sub 16384 x) n q)) (f (su (Nat.sub 65536 v) (Nat.sub x 16384) n q) (g3 (Nat.sub 65536 v) (Nat.sub x 16384) n q)) (Nat.ble 16384 x))
    (Bool.rec (motive := fun _ => Bool) (f (su (Nat.sub v 65536) (Nat.sub 16384 x) n q) (g2 (Nat.sub v 65536) (Nat.sub 16384 x) n q)) (f (su (Nat.sub v 65536) (Nat.sub x 16384) n q) (g1 (Nat.sub v 65536) (Nat.sub x 16384) n q)) (Nat.ble 16384 x))
    (Nat.ble 65536 v)
def fin2 (L : List Bk) (A B : Nat) (f g h : Sd → Nat) : Bool :=
  and2 (Nat.ble A 65535) (and2 (Nat.ble 17179869184 B) (Tammes.CertK.Row.loop f g h (Nat.sub 51539607551 B) 12582912 12582912 12582912 L))
def fin1 (L : List Bk) (m A : Nat) (f g h : Sd → Nat) : Bool := fin2 L A (Nat.add m (Nat.mul 262144 A)) f g h
/-- a side of the pattern: `i` its entry in the table of the sides (convexity, charge), `v` the sum of the weights -/
def sT (i v : Nat) (f : Nat → (Sd → Nat) → Bool) : Bool :=
  sF (Nat.add v (Nat.land i 16383)) (Nat.land (Nat.shiftRight i 42) 32767) (Nat.land (Nat.shiftRight i 14) 16383) (Nat.land (Nat.shiftRight i 28) 16383) f
/-- a side with `v = W + 2^16`, `x = b + 2^14`: the packed function -/
def sR (v x n q : Nat) (k : Sd) : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.sub v 65536) k.AU) (Nat.mul (Nat.sub 65536 v) k.AL)) (Nat.add (Nat.add (Nat.mul (Nat.sub x 16384) k.XU) (Nat.mul (Nat.sub 16384 x) k.XL)) (Nat.add (Nat.mul n k.NU) (Nat.mul q k.QU)))
/-- the sum of the absolute values -/
def aR (v x n q : Nat) : Nat := Nat.add (Nat.add (Nat.sub v 65536) (Nat.sub 65536 v)) (Nat.add (Nat.add (Nat.sub x 16384) (Nat.sub 16384 x)) (Nat.add n q))
/-- the nodes of the block: `A` the sum of the absolute values, `M` the bound with the error, `S` the packed function -/
def okO (B : Bk) (A M S : Nat) : Bool :=
  and2 (Nat.ble A 65535) (and2 (Nat.ble 17179869184 M) (Nat.beq (Nat.land (Nat.add S (Nat.mul (Nat.sub 51539607551 M) B.one)) (Tammes.CertK.Blk.ins 12582912 12582912 12582912 B)) 0))
def tR1 (B : Bk) (m A S : Nat) : Bool := okO B A (Nat.add m (Nat.mul 262144 A)) S
/-- a side of the pattern -/
def eB (i v : Nat) (k : Sd) : Nat := sR (Nat.add v (Nat.land i 16383)) (Nat.land (Nat.shiftRight i 42) 32767) (Nat.land (Nat.shiftRight i 14) 16383) (Nat.land (Nat.shiftRight i 28) 16383) k
def eC (i v : Nat) : Nat := aR (Nat.add v (Nat.land i 16383)) (Nat.land (Nat.shiftRight i 42) 32767) (Nat.land (Nat.shiftRight i 14) 16383) (Nat.land (Nat.shiftRight i 28) 16383)
def tR (B : Bk) (i j k a b c m : Nat) : Bool :=
  and2 (Nat.ble 4611686018427387904 (Nat.land i (Nat.land j k)))
    (tR1 B m (Nat.add (eC i (Nat.add a b)) (Nat.add (eC j (Nat.add b c)) (eC k (Nat.add c a)))) (Nat.add (eB i (Nat.add a b) B.a) (Nat.add (eB j (Nat.add b c) B.b) (eB k (Nat.add c a) B.c))))
/-- a triangle of the pattern, `m` the bound `+ 2^34` -/
def tF2 (L : List Bk) (i j k a b c m : Nat) : Bool :=
  and2 (Nat.ble 4611686018427387904 (Nat.land i (Nat.land j k)))
    (sT i (Nat.add a b) fun A f => sT j (Nat.add b c) fun B g => sT k (Nat.add c a) fun C h => fin1 L m (Nat.add A (Nat.add B C)) f g h)

/-! ### The triangles of the pattern -/
/-- a triangle: labels, vertices, codes of its three sides -/
structure Fc where
  (x y u a b c i j k : Nat)
def cd (x y a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.mul 64 (Nat.xor y 1)) (Nat.xor x 1)) (Nat.add (Nat.mul 64 x) y) (Nat.blt a b)
def lF3 (f : Fc) (M p C : Nat) (K : Fc → Nat → Nat → Bool) : Bool :=
  and2 (Nat.blt 0 (Nat.mul (Nat.xor f.a f.b) (Nat.mul (Nat.xor f.b f.c) (Nat.xor f.c f.a)))) (and2 (Nat.beq (Nat.land M p) 0) (K f (Nat.add C (Nat.add (put 8 1 f.a) (Nat.add (put 8 1 f.b) (put 8 1 f.c)))) (Nat.lor M p)))
def lF2 (x y u a b c i j k M C : Nat) (K : Fc → Nat → Nat → Bool) : Bool := lF3 ⟨x, y, u, a, b, c, i, j, k⟩ M (Nat.lor (Nat.shiftLeft 1 i) (Nat.lor (Nat.shiftLeft 1 j) (Nat.shiftLeft 1 k))) C K
def lF1 (x y u a b c M C : Nat) (K : Fc → Nat → Nat → Bool) : Bool := lF2 x y u a b c (cd x y a b) (cd y u b c) (cd u x c a) M C K
def lF0 (x y u M C : Nat) (K : Fc → Nat → Nat → Bool) : Bool := lF1 x y u (Nat.shiftRight x 1) (Nat.shiftRight y 1) (Nat.shiftRight u 1) M C K
/-- the triangles; `C`: number of corners at every vertex (8 bits), `M`: the codes -/
def lpF (r : Nat) : Nat → Nat → Nat → (List Fc → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (List Fc → Nat → Nat → Bool) → Bool) (fun _ C M K => K [] C M) (fun _ ih W C M K =>
    lF0 (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) (Nat.land (Nat.shiftRight W 12) 63) M C fun f C M => ih (Nat.shiftRight W 18) C M fun l => K (f :: l)) r

/-! ### The known degrees -/
def lG1 (C W V D N v d : Nat) (K : Nat → Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.blt 0 (Nat.mul d (dig 8 255 C v))) (and2 (Nat.beq (Nat.land V (Nat.shiftLeft 1 v)) 0) (K (Nat.shiftRight W 10) (Nat.lor V (Nat.shiftLeft 1 v)) (Nat.add D (put 8 d v)) (Nat.add N (put 8 1 d))))
/-- `D`: known degree of every vertex, `N`: number of the known vertices of every degree (8 bits) -/
def lpG (C r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool) (fun _ _ D N K => K D N) (fun _ ih W V D N K =>
    lG1 C W V D N (Nat.land (Nat.shiftRight W 1) 31) (Nat.land (Nat.shiftRight W 6) 15) fun W V D N => ih W V D N K) r

/-! ### The degrees -/
/-- degree, number of the vertices whose degree is not known, weight `+ 2^15`, (price `+ 2^39`) `· 10^10` -/
structure CF where
  (d r w P : Nat)
def c39 : Nat := 5497558138880000000000
def ps (w : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (Nat.sub w 32768) 4117748322795520) (Nat.ble 32768 w)
def ng (w : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.mul (Nat.sub 32768 w) 4117748322926592) 0 (Nat.ble 32768 w)
/-- a degree of a family of classes: degree, largest number of points `x` up to sign, the numbers of all classes (128 bits each) -/
structure Dg where
  (d m A : Nat)
/-- `2^127` -/
def b127 : Nat := 170141183460469231731687303715884105728
def lC0 (I X Y E U V d m A w P n x y : Nat) (K : CF → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  K ⟨d, Nat.sub m n, w, P⟩ (Nat.add X (Nat.mul A x)) (Nat.add Y (Nat.mul A y)) (Nat.land E (Nat.add A (Nat.mul I (Nat.sub b127 n)))) (Nat.add U (Nat.mul m x)) (Nat.add V (Nat.mul m y))
def lC1 (lo hi I N X Y E U V d m A w P : Nat) (K : CF → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble (Nat.mul d lo) 4117748322926592) (and2 (Nat.ble 4117748322795520 (Nat.mul d hi))
    (lC0 I X Y E U V d m A w P (dig 8 255 N d) (Nat.add (ps w) (Nat.mul d c39)) (Nat.add (ng w) (Nat.mul d P)) K))
/-- `X - Y`: the prices of the degrees, for all classes at the same time; `E`: bit 127 of the classes with enough points of every degree; `U`, `V`: `X` and `Y` for the largest numbers -/
def lpC (lo hi I N : Nat) (ds : List Dg) : Nat → Nat → Nat → Nat → Nat → Nat → (List CF → Nat → Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → (List CF → Nat → Nat → Nat → Nat → Nat → Bool) → Bool) (fun _ X Y E U V K => K [] X Y E U V) (fun e _ ih W X Y E U V K =>
    lC1 lo hi I N X Y E U V e.d e.m e.A (Nat.land W 65535) (Nat.mul (Nat.land (Nat.shiftRight W 16) 1099511627775) 10000000000) fun c X Y E U V => ih (Nat.shiftRight W 56) X Y E U V fun l => K (c :: l)) ds

/-! ### Paths and stars -/
/-- the key of the edge of the side `c` -/
def ky (c : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.xor c 65) c (Nat.beq (Nat.land c 64) 0)
/-- one of the two directions of `c` is a side of the pattern -/
def sn (M c : Nat) : Nat := Nat.land (Nat.lor (Nat.shiftRight M c) (Nat.shiftRight M (Nat.xor c 65))) 1
def lP1 (M m b c S : Nat) (K : Nat → Nat → Bool) : Bool := and2 (Nat.beq (sn M c) 1) (K b (Nat.add S (put 20 m (ky c))))
def lP0 (M m a b S : Nat) (K : Nat → Nat → Bool) : Bool := lP1 M m b (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1)) S K
/-- the steps of a path from `x` to its antipode -/
def lpP (M m x r : Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Bool) → Bool) (fun _ a S K => and2 (Nat.beq a (Nat.xor x 1)) (K S))
    (fun _ ih W a S K => lP0 M m a (Nat.land W 63) S fun b S => ih (Nat.shiftRight W 6) b S K) r
def lQ2 (M W S G Z m n f x : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble 2 n) (and2 (Nat.blt 0 f) (lpP M m x n (Nat.shiftRight W 26) x S fun S => K S (Nat.add G (Nat.mul m f)) (Nat.add Z (Nat.mul m n))))
def lQ1 (pa : Nat → Nat) (M W S G Z m n : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lQ2 M W S G Z m n (pa n) (Nat.land (Nat.shiftRight W 20) 63) K
/-- the paths; `S`: the multipliers of the edges (20 bits), `G`: the gain, `Z`: the sum of all multipliers -/
def lpQ (pa : Nat → Nat) (M r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool) (fun _ S G Z K => K S G Z) (fun _ ih W S G Z K =>
    lQ1 pa M W S G Z (Nat.land W 65535) (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) fun S G Z => ih (Nat.shiftRight W 56) S G Z K) r
/-- the edge of the star of `v` at a corner: `x` its label, `i j k` the sides of the triangle, `i` starts and `k` ends in the corner -/
def st (m v x a i j k : Nat) (rim : Bool) (S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) S (Nat.add S (put 20 m (ky (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) i k (Nat.beq (Nat.land x 1) 0)) j rim)))) (Nat.beq a v)
def lpS (m v : Nat) (rim : Bool) (Q : List Fc) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun S => S) (fun f _ ih S => ih (st m v f.u f.c f.k f.i f.j rim (st m v f.y f.b f.j f.k f.i rim (st m v f.x f.a f.i f.j f.k rim S)))) Q
def lR2 (Q : List Fc) (S G Z m v d f c : Nat) (K : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble 1 d) (and2 (Nat.beq c d) (and2 (Nat.blt 0 f) (K (lpS m v (Nat.ble d 5) Q S) (Nat.add G (Nat.mul m f)) (Nat.add Z (Nat.mul m d)))))
def lR1 (sa : Nat → Nat) (C : Nat) (Q : List Fc) (S G Z m v d : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lR2 Q S G Z m v d (sa d) (dig 8 255 C v) K
def lR0 (sa : Nat → Nat) (C D : Nat) (Q : List Fc) (S G Z m v : Nat) (K : Nat → Nat → Nat → Bool) : Bool := lR1 sa C Q S G Z m v (dig 8 255 D v) K
def lpR (sa : Nat → Nat) (C D : Nat) (Q : List Fc) (r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool) (fun _ S G Z K => K S G Z) (fun _ ih W S G Z K =>
    lR0 sa C D Q S G Z (Nat.land W 65535) (Nat.land (Nat.shiftRight W 16) 255) fun S G Z => ih (Nat.shiftRight W 24) S G Z K) r

/-! ### The edges -/
/-- convexity and length inequalities: `m` the multipliers, `s`, `t`: the edge has the first, the second direction in the pattern -/
def bl (z p0 p x y m s t : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.add s t) 1) (and2 (Nat.beq p p0) (Nat.ble (Nat.add m 16384) (Nat.add (Nat.add (Nat.mul s x) (Nat.mul t y)) z))))
    (Nat.ble (Nat.add m 32768) (Nat.add (Nat.add x y) (Nat.mul 2 z))) (Nat.beq (Nat.add s t) 2)
def lE2 (M S p0 z o T B k p x y k' : Nat) (K : Nat → Nat → Bool) : Bool :=
  and2 (Nat.blt (Nat.add o (Nat.mul 4096 (Nat.add (Nat.land k 64) (Nat.sub 1 (Nat.mul x y))))) k) (and2 (bl z p0 p x y (dig 20 1048575 S k) (Nat.land (Nat.shiftRight M k) 1) (Nat.land (Nat.shiftRight M k') 1))
    (K (Nat.add T (Nat.add (put 64 (Nat.add p (Nat.add (Nat.mul 4398046511104 x) 4611686018427387904)) k) (put 64 (Nat.add p (Nat.add (Nat.mul 4398046511104 y) 4611686018427387904)) k')))
      (Nat.add B (Nat.add (put 8 1 (Nat.shiftRight k 7)) (put 8 1 (Nat.land (Nat.shiftRight k 1) 31))))))
def lE1 (M S p0 z o T B k e : Nat) (K : Nat → Nat → Bool) : Bool :=
  lE2 M S p0 z o T B k (Nat.land (Nat.shiftRight e 12) 4398046511103) (Nat.land (Nat.shiftRight e 54) 32767) (Nat.land (Nat.shiftRight e 69) 32767) (Nat.xor k 65) K
/-- `T`: the sides (64 bits), `B`: number of edges at every vertex (8 bits) -/
def lpE (M S p0 z r : Nat) : Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool) (fun _ _ T B K => K T B) (fun _ ih e o T B K =>
    lE1 M S p0 z o T B (Nat.land e 4095) e fun T B => ih (Nat.shiftRight e 84) (Nat.land e 4095) T B K) r

/-! ### The vertices -/
def mx (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) x y (Nat.ble x y)
def mn (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) y x (Nat.ble x y)
/-- `corr + 2^90`; `lo`, `hi` with the factor `10^10`, `r = d - k` -/
def cor (lo hi k r w P s : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul k P)) (Nat.add (Nat.mul k c39) (Nat.mul (Nat.sub w s) (mn (Nat.mul k hi) (Nat.sub 4117748322926592 (Nat.mul r lo))))))
    (Nat.sub (Nat.add 1237940039285380274899124224 (Nat.add (Nat.mul k P) (Nat.mul (Nat.sub s w) (mx (Nat.mul k lo) (Nat.sub 4117748322795520 (Nat.mul r hi)))))) (Nat.mul k c39)) (Nat.ble w s)
/-- the smallest value over the degrees with `t` -/
def lpK (lo hi k s : Nat) (t : CF → Bool) (l : List CF) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun v K => K v) (fun c _ ih v K =>
    Bool.rec (motive := fun _ => Bool) (ih v K) (and2 (Nat.ble k c.d) (ih (mn v (cor lo hi k (Nat.sub c.d k) c.w c.P s)) K)) (t c)) l
def tK (d : Nat) (c : CF) : Bool := Nat.beq d c.d
def tU (b : Nat) (c : CF) : Bool := and2 (Nat.blt 0 c.r) (Nat.ble b c.d)
/-- `10^60 + 2^90` -/
def big : Nat := 1000000000000000000000000000000001237940039285380274899124224
def lV1 (lo hi : Nat) (cl : List CF) (k d b s : Nat) (K : Nat → Bool) : Bool :=
  and2 (Nat.ble 1 k) (lpK lo hi k s (Bool.rec (motive := fun _ => CF → Bool) (tK d) (tU b) (Nat.beq d 0)) cl big K)
/-- `X`: the sum over the vertices -/
def lpV (lo hi C D B : Nat) (cl : List CF) (r : Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Bool) → Bool) (fun _ _ X K => K X) (fun _ ih W i X K =>
    lV1 lo hi cl (dig 8 255 C i) (dig 8 255 D i) (dig 8 255 B i) (Nat.land W 65535) fun v => ih (Nat.shiftRight W 16) (Nat.succ i) (Nat.add X v) K) r

/-! ### The triangles with their bounds -/
def lT1 (B : Bk) (T V : Nat) (f : Fc) (m : Nat) : Bool :=
  tR B (dig 64 18446744073709551615 T f.i) (dig 64 18446744073709551615 T f.j) (dig 64 18446744073709551615 T f.k) (dig 16 65535 V f.a) (dig 16 65535 V f.b) (dig 16 65535 V f.c) m
/-- all triangles; `W` the bounds `+ 2^34`, `Y` their sum -/
def lpT (B : Bk) (T V : Nat) (Q : List Fc) : Nat → Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ Y K => K Y) (fun f _ ih W Y K =>
    and2 (lT1 B T V f (Nat.land W 1099511627775)) (ih (Nat.shiftRight W 40) (Nat.add Y (Nat.land W 1099511627775)) K)) Q

/-! ### The row -/
/-- `y c + y < x c + x` for the classes `c` of `E` -/
def tt (I X Y E U V x y : Nat) : Bool :=
  and2 (Nat.blt (Nat.add U x) b127) (and2 (Nat.blt (Nat.add V y) b127) (Nat.beq (Nat.land E (Nat.sub (Nat.add X (Nat.mul I (Nat.add x 170141183460469231731687303715884105727))) (Nat.add Y (Nat.mul I y)))) E))
/-- the final number is positive -/
def tot (bu r n z G U X : Nat) (K : Nat → Nat → Bool) : Bool :=
  K (Nat.add X (Nat.add (Nat.mul G 655360000) (Nat.mul r 171798691840000000000)))
    (Nat.add (Nat.mul n 1237940039285380274899124224) (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 z) bu) 655360000) (Nat.mul U 10000000000)))
def rF3 (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n g np ns z p0 cw wd gd Wm V We Wp Ws wf : Nat) : Bool :=
  lpF r wf 0 0 fun Q C M => and2 (Nat.blt C (Nat.shiftLeft 1 (Nat.mul 8 n))) (lpG C gd wd 0 0 0 fun D N => lpC lo hi I N ds cw 0 0 (Nat.shiftLeft I 127) 0 0 fun cl X Y E U1 V1 =>
   lpQ pr.path M np Wp 0 0 0 fun S G Z => lpR pr.star C D Q ns Ws S G Z fun S G Z => and2 (Nat.blt Z 1048576) (lpE M S p0 z g We 0 0 0 fun T Bs =>
    lpV lo hi C D Bs cl n V 0 0 fun X0 => lpT B T V Q Wm 0 fun U => tot pr.budget r n z G U X0 (tt I X Y E U1 V1)))
def rF2 (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (r n g np ns z p0 cw wd gd Wm V We Wp wf : Nat) : Bool :=
  rF3 B pr lo hi I ds r n g np ns z p0 cw wd gd Wm V We Wp (Nat.shiftRight Wp (Nat.mul 56 np)) wf
def rF1 (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W r n g np ns Wm V We : Nat) : Bool :=
  rF2 B pr lo hi I ds r n g np ns (Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 4398046511103) (Nat.shiftRight e 58) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) (Nat.land (Nat.shiftRight w 8) 255)
    Wm V We (Nat.shiftRight We (Nat.mul 84 g)) (Nat.shiftRight w 24)
def rF0 (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W r n Wm V : Nat) : Bool :=
  and2 (Nat.beq (Nat.land (Nat.shiftRight W 8) 255) r) (and2 (Nat.ble r 80)
    (rF1 B pr lo hi I ds e w W r n (Nat.land (Nat.shiftRight W 24) 255) (Nat.land (Nat.shiftRight W 32) 255) (Nat.land (Nat.shiftRight W 40) 255) Wm V (Nat.shiftRight V (Nat.mul 16 n))))
/-- **The fast test of a row**: `w` the pattern, `e` the shared numbers, `W` the row -/
def rowF (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (e w W : Nat) : Bool :=
  rF0 B pr lo hi I ds e w W (Nat.land w 255) (Nat.land (Nat.shiftRight W 16) 255) (Nat.shiftRight W 48) (Nat.shiftRight (Nat.shiftRight W 48) (Nat.mul 40 (Nat.land w 255)))

/-! ### The triangles outside the pattern -/
/-- a degree: degree, number, weight `+ 2^15`, price `+ 2^39` -/
structure CO where
  (d q w P : Nat)
def cT (L : List Bk) (b h n q : Nat) (x y z : CO) : Bool :=
  sF (Nat.add (Nat.add x.w y.w) h) b n q fun A f => sF (Nat.add (Nat.add y.w z.w) h) b n q fun B g => sF (Nat.add (Nat.add z.w x.w) h) b n q fun C k =>
    fin1 L (Nat.sub (Nat.add x.P (Nat.add y.P z.P)) 1632087572480) (Nat.add A (Nat.add B C)) f g k
/-- weight and price of the degree number `i` in the shared numbers `e` -/
def wO (e i : Nat) : Nat := Nat.land (Nat.shiftRight e (Nat.add 58 (Nat.mul 56 i))) 65535
def pO (e i : Nat) : Nat := Nat.land (Nat.shiftRight e (Nat.add 74 (Nat.mul 56 i))) 1099511627775
/-- the side between the degrees `i` and `j` -/
def vO (e i j : Nat) : Nat := Nat.add (Nat.add (wO e i) (wO e j)) (Nat.land (Nat.shiftRight e 16) 16383)
def sO (e i j : Nat) (k : Sd) : Nat := sR (vO e i j) (Nat.sub 16384 (Nat.land e 65535)) (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383) k
def aO (e i j : Nat) : Nat := aR (vO e i j) (Nat.sub 16384 (Nat.land e 65535)) (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383)
/-- a triangle with the degrees `i`, `j`, `k` -/
def tO (B : Bk) (e i j k : Nat) : Bool :=
  tR1 B (Nat.sub (Nat.add (pO e i) (Nat.add (pO e j) (pO e k))) 1632087572480) (Nat.add (aO e i j) (Nat.add (aO e j k) (aO e i k))) (Nat.add (sO e i j B.a) (Nat.add (sO e j k B.b) (sO e i k B.c)))
/-- a test for all triples of degrees that fit into the class; the family gives it as one long formula `and2 (f 0 0 0) (and2 (f 0 0 1) …)` -/
abbrev Tr := (Nat → Nat → Nat → Bool) → Bool
def trL (l : List (Nat × Nat × Nat)) (f : Nat → Nat → Nat → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (f t.1 t.2.1 t.2.2) ih) l
def ov (x y : Nat) : Nat := bif Nat.beq x y then 1 else 0
/-- the triple `i j k` fits: enough points of every degree -/
def fit (ds : List Dg) (i j k : Nat) : Bool :=
  let g := fun i => ds.getD i ⟨0, 0, 0⟩
  let e := fun a b => ov (g a).d (g b).d
  Nat.ble (1 + e i j + e i k) (g i).m && (Nat.ble (1 + e j i + e j k) (g j).m && Nat.ble (1 + e k i + e k j) (g k).m)
/-- the list `l` has all triples that fit -/
def trOK (ds : List Dg) (l : List (Nat × Nat × Nat)) : Bool :=
  (List.range ds.length).all fun i => (List.range ds.length).all fun j => (List.range ds.length).all fun k => !(Nat.ble i j && Nat.ble j k && fit ds i j k) || l.contains (i, j, k)
/-- **the shared numbers `e`** -/
def comF (B : Bk) (tr : Tr) (e : Nat) : Bool := and2 (Nat.ble (Nat.land e 65535) 16383) (tr (tO B e))

/-! ### Many rows -/
/-- `k` shared numbers of `b` bits in `E` -/
def comsF (B : Bk) (tr : Tr) (b E k : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and2 (comF B tr (dig b (Nat.sub (Nat.pow 2 b) 1) E i)) ih) k
/-- bit 127 of the classes with at least `N` points of every degree -/
def eF (I N : Nat) (ds : List Dg) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun E => E) (fun e _ ih E => ih (Nat.land E (Nat.add e.A (Nat.mul I (Nat.sub b127 (dig 8 255 N e.d)))))) ds
/-- a small map with more points of some degree than every class has -/
def exF1 (I : Nat) (ds : List Dg) (w r gd : Nat) : Bool :=
  and2 (Nat.ble r 80) (lpF r (Nat.shiftRight w 24) 0 0 fun Q C M => lpG C gd (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 r))) 0 0 0 fun D N => Nat.beq (eF I N ds (Nat.shiftLeft I 127)) 0)
def exF (I : Nat) (ds : List Dg) (w : Nat) : Bool := exF1 I ds w (Nat.land w 255) (Nat.land (Nat.shiftRight w 8) 255)
/-- the row `W` proves the small map `w`; `W = 0`: the numbers of the degrees exclude it -/
def oneF (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k w W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (Nat.blt (Nat.land W 255) k) (rowF B pr lo hi I ds (dig b (Nat.sub (Nat.pow 2 b) 1) E (Nat.land W 255)) w W)) (exF I ds w) (Nat.beq W 0)
/-- the rows `Ws` prove the small maps `j, j + 1, …` of the table `PT` -/
def rowsF (B : Bk) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b E k PT : Nat) (Ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => and2 (oneF B pr lo hi I ds b E k (codeK PT j) W) (ih (Nat.succ j))) Ws

/-! ### The family -/
/-- the number of the class `c` -/
def qf (A c : Nat) : Nat := dig 128 340282366920938463463374607431768211455 A c
/-- `k` classes: `I` has the digit 1 for every class, the number `A` one digit of at most `m` for every class -/
def famOK (I k : Nat) (ds : List Dg) : Bool :=
  and2 (Nat.beq (Nat.add (Nat.mul I 340282366920938463463374607431768211455) 1) (Nat.shiftLeft 1 (Nat.mul 128 k)))
    (List.rec (motive := fun _ => Bool) true (fun e _ ih => and2 (Nat.blt e.A (Nat.shiftLeft 1 (Nat.mul 128 k))) (and2 (Nat.blt e.m 256) (and2 (Nat.rec (motive := fun _ => Bool) true (fun c ih => and2 (Nat.ble (qf e.A c) e.m) ih) k) ih))) ds)
/-- degrees and numbers of the class `c` -/
def dsF (ds : List Dg) (c : Nat) : List (Nat × Nat) := ds.map fun e => (e.d, qf e.A c)
end Lines.Forbid
