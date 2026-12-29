module

public import Tammes.CertBoxK
public import Tammes.CertBlkK
public import Tammes.CertBlkMap

/-! # Box certificates as rows of packed fields, Init only

The successor of `Blk.one` (`Tammes/CertBlkK.lean`), for the same certificates and the same tables. In the old form a third of the time was not arithmetic on long numbers but single steps of the kernel. Here:
(1) a certificate is a row of six numbers: weights of the vertices, `|W|`, `|b|`, `n`, `|q|` of the edges (one lane of 20 bits for an edge, the sign in bit 19, 1 for `≥ 0`), bounds of the faces with the
numbers of their tables (lanes of 48 bits). The sums and the signs of all multipliers of the edges are tested for the whole row at once; only the edges of the list `X` are tested at the ends of their interval;
(2) nothing is forced except the intervals of the edges, whose values come back in other certificates; (3) the box gets other lowest 64 bits in every step (`salt`), because the kernel hashes a numeral by these bits;
(4) the sign pattern of a side is found once for a face, and one of eight functions does the arithmetic; (5) small definitions, because the price of an unfolding grows with the size of the body. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Row
open FaceK (force and2)
open Blk (Sd Bk ins)
set_option linter.unusedVariables false

/-- a certificate: weights, `|W|`, `|b|`, `n`, `|q|`, bounds and tables of the faces, the places `20 e` of the edges that are tested one by one -/
structure Rw where
  (w W b n q M : Nat) (X : List Nat)
/-- a face: places of its edges, directions, places of the edges in the box, place in `M` -/
structure Fr where
  (i j l : Nat) (o p r : Bool) (u v w m : Nat)
/-- the numerals of a triangulation: faces; for every vertex the lanes of its edges; 1 in every edge lane; places of the edges in the box; `2^35 - 1` in every face lane; `2^15 - 1` in every vertex lane -/
structure Mr where
  (G : List Fr) (MU : List Nat) (J PZ K KW n N : Nat)
/-- eight tables -/
structure T8 where
  (a b c d e f g h : List Bk)

/-- the box with other lowest 64 bits -/
def salt (Z s : Nat) : Nat := Nat.add (Nat.shiftLeft Z 64) (Nat.land s 18446744073709551615)
def fs (Y u : Nat) : Nat := Nat.land (Nat.shiftRight Y u) 16777215
def vW (W i : Nat) : Nat := Nat.land (Nat.shiftRight W i) 131071
def vb (W i : Nat) : Nat := Nat.land (Nat.shiftRight W i) 16383
/-- the sign is minus -/
def sg (W i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight W i) 524288) 0

/-! ## A side: the eight sign patterns of `W`, `b` (in the direction of the face), `q` -/
def v0 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b i) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v1 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b i) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v2 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b i) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v3 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b i) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v4 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b i) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v5 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b i) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v6 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b i) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v7 (C : Rw) (i : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b i) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def ub (C : Rw) (i : Nat) (o : Bool) (f : (Sd → Nat) → Bool) (g h : Sd → Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f h) (f g) o) (Bool.rec (motive := fun _ => Bool) (f g) (f h) o) (sg C.b i)
def uP (C : Rw) (i : Nat) (o : Bool) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (ub C i o f (v0 C i) (v2 C i)) (ub C i o f (v1 C i) (v3 C i)) (sg C.q i)
def uN (C : Rw) (i : Nat) (o : Bool) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (ub C i o f (v4 C i) (v6 C i)) (ub C i o f (v5 C i) (v7 C i)) (sg C.q i)
/-- `f` of the function of the side -/
def side (C : Rw) (i : Nat) (o : Bool) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (uP C i o f) (uN C i o f) (sg C.W i)

/-! ## A face -/
def loop (g0 g1 g2 : Sd → Nat) (D f0 f1 f2 : Nat) (L : List Bk) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun k _ ih =>
    Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (Nat.add (Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.mul D k.one)) (ins f0 f1 f2 k)) 0) ih) ih (Nat.beq (ins f0 f1 f2 k) 0)) L
def face (C : Rw) (t : Fr) (D x0 x1 x2 : Nat) (L : List Bk) : Bool :=
  side C t.i t.o fun g0 => side C t.j t.p fun g1 => side C t.l t.r fun g2 => loop g0 g1 g2 D x0 x1 x2 L
def b0 (B p : Nat) : Bool := Nat.beq (Nat.land B p) 0
/-- the table with the number in the bits 40 to 42 of `B` -/
def pick (T : T8) (B : Nat) (f : List Bk → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f T.h) (f T.g) (b0 B 1099511627776)) (Bool.rec (motive := fun _ => Bool) (f T.f) (f T.e) (b0 B 1099511627776)) (b0 B 2199023255552))
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f T.d) (f T.c) (b0 B 1099511627776)) (Bool.rec (motive := fun _ => Bool) (f T.b) (f T.a) (b0 B 1099511627776)) (b0 B 2199023255552)) (b0 B 4398046511104)
/-- the sum of the absolute values at the three sides, from the sums `S` of the edges -/
def Af (S : Nat) (t : Fr) : Nat := Nat.add (Nat.land (Nat.shiftRight S t.i) 1048575) (Nat.add (Nat.land (Nat.shiftRight S t.j) 1048575) (Nat.land (Nat.shiftRight S t.l) 1048575))
def mf (M p : Nat) : Nat := Nat.land (Nat.shiftRight M p) 34359738367
def Tf (S M : Nat) (t : Fr) : Nat := Nat.add (mf M t.m) (Nat.mul 262144 (Af S t))
def fields (T : T8) (Y M : Nat) (t : Fr) (g : Nat → Nat → Nat → List Bk → Bool) : Bool :=
  force (fs Y t.u) fun x0 => force (fs Y t.v) fun x1 => force (fs Y t.w) fun x2 => pick T (Nat.shiftRight M t.m) (g x0 x1 x2)
def stF (T : T8) (C : Rw) (S Y : Nat) (t : Fr) : Bool :=
  and2 (Nat.ble (Af S t) 65535) (and2 (Nat.ble 17179869184 (Tf S C.M t)) (fields T Y C.M t (face C t (Nat.sub 51539607551 (Tf S C.M t)))))
def faces (T : T8) (C : Rw) (Y : Nat) (G : List Fr) (S : Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (stF T C S Y t) ih) G
/-- `|W| + |b| + n + |q|` in every lane -/
def absS (C : Rw) (J : Nat) : Nat :=
  Nat.add (Nat.add (Nat.land C.W (Nat.mul 131071 J)) (Nat.land C.b (Nat.mul 16383 J))) (Nat.add (Nat.land C.n (Nat.mul 16383 J)) (Nat.land C.q (Nat.mul 16383 J)))

/-! ## The edges: `n0 + n x + q x^2 ≥ 0` on the interval, `n0 = W - w u - w v` -/
/-- `w u + w v` in every lane, weights `+ 2^14` -/
def sumV (MU : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun m _ ih w => Nat.add (Nat.mul (Nat.land w 32767) m) (ih (Nat.shiftRight w 20))) MU
/-- `W` where it is positive -/
def posW (W J : Nat) : Nat := Nat.land W (Nat.mul 131071 (Nat.land (Nat.shiftRight W 19) J))
/-- lanes `2^19 + n0` -/
def n0s (C : Rw) (P : Mr) : Nat := Nat.sub (Nat.add (Nat.mul 2 (posW C.W P.J)) (Nat.mul 557056 P.J)) (Nat.add (Nat.land C.W (Nat.mul 131071 P.J)) (sumV P.MU C.w))
/-- the sign of the multiplier at `t / 1024`; `m = 2^19 + n0`, `s`: `q` is negative -/
def pol (m n q t : Nat) (s : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Nat.ble 549755813888 (Nat.add (Nat.mul 1048576 m) (Nat.add (Nat.mul (Nat.mul 1024 n) t) (Nat.mul q (Nat.mul t t)))))
    (Nat.ble (Nat.add 549755813888 (Nat.mul q (Nat.mul t t))) (Nat.add (Nat.mul 1048576 m) (Nat.mul (Nat.mul 1024 n) t))) s
def pol2 (C : Rw) (m f i : Nat) : Bool := and2 (pol m (vb C.n i) (vb C.q i) (Nat.mod f 4096) (sg C.q i)) (pol m (vb C.n i) (vb C.q i) (Nat.div f 4096) (sg C.q i))
/-- one edge at the ends of its interval -/
def endE (C : Rw) (P : Mr) (Y i : Nat) : Bool := pol2 C (Nat.land (Nat.shiftRight (n0s C P) i) 1048575) (fs Y (Nat.land (Nat.shiftRight P.PZ i) 1048575)) i
/-- the sign bits of the edges in the list -/
def bitX (X : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun i _ ih => Nat.lor (Nat.shiftLeft 524288 i) ih) X
def edges (C : Rw) (P : Mr) (Y : Nat) : Bool :=
  and2 (Nat.beq (Nat.lor (Nat.land (Nat.land (n0s C P) C.q) (Nat.mul 524288 P.J)) (bitX C.X)) (Nat.mul 524288 P.J))
    (List.rec (motive := fun _ => Bool) true (fun i _ ih => and2 (endE C P Y i) ih) C.X)

/-! ## The sum: `sum m < 2 pi 2^16 sum w` -/
def tot (n s a b : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Nat.blt (Nat.mul s 10000000000) (Nat.add (Nat.mul n 171798691840000000000) (Nat.mul 4117748322795520 (Nat.sub a b))))
    (Nat.blt (Nat.add (Nat.mul s 10000000000) (Nat.mul 4117748322926592 (Nat.sub b a))) (Nat.mul n 171798691840000000000)) (Nat.ble a b)
/-- the sum of the lanes is the number modulo `2^b - 1` -/
def total (C : Rw) (P : Mr) : Bool := tot P.n (Nat.mod (Nat.land C.M P.K) 281474976710655) (Nat.mod (Nat.land C.w P.KW) 1048575) (Nat.mul P.N 16384)

/-- **the certificate `C` excludes the box `Z`**, `Y = salt Z s` -/
def one (T : T8) (P : Mr) (C : Rw) (Y : Nat) : Bool := and2 (total C P) (and2 (edges C P Y) (force (absS C P.J) (faces T C Y P.G)))

/-! ## The steps, as `Blk.run` -/
structure St where
  (g u v s cut : Nat) (C : Rw)
def run (one : Rw → Nat → Bool) (N n F : Nat) (A : List Nat) (l : List St) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun X X' => Nat.beq X X') (fun st _ ih X X' =>
    force (fld X (ix st.u st.v)) fun f =>
    force (Bool.rec (motive := fun _ => Nat) (high f st.cut) (low f st.cut) (Nat.beq st.s 1)) fun r =>
    force (Bool.rec (motive := fun _ => Nat) (low f st.cut) (high f st.cut) (Nat.beq st.s 1)) fun e =>
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (force (salt (put X (ix st.u st.v) e) (Nat.add st.cut (Nat.mul 4096 (ix st.u st.v)))) fun Y => one st.C Y) (force (putO X n F st.u st.v r A) fun Y => ih Y X'))
      (and2 (force (salt (putO X n F st.u st.v e A) (Nat.add st.cut (Nat.mul 4096 (ix st.u st.v)))) fun Y => one st.C Y) (force (put X (ix st.u st.v) r) fun Y => ih Y X')) (Nat.beq st.g 1))) l

/-! ## The numerals of a triangulation -/
def dirB (x y : Nat) : Bool := Nat.blt x y
def mkFr (EL : List (Nat × Nat)) (k : Nat) (t : Nat × Nat × Nat) : Fr :=
  ⟨Nat.mul 20 (Blk.eid EL t.1 t.2.1), Nat.mul 20 (Blk.eid EL t.2.1 t.2.2), Nat.mul 20 (Blk.eid EL t.2.2 t.1), dirB t.1 t.2.1, dirB t.2.1 t.2.2, dirB t.2.2 t.1,
    Nat.add 64 (Nat.mul 24 (ix t.1 t.2.1)), Nat.add 64 (Nat.mul 24 (ix t.2.1 t.2.2)), Nat.add 64 (Nat.mul 24 (ix t.2.2 t.1)), Nat.mul 48 k⟩
def mkG (EL : List (Nat × Nat)) : Nat → List (Nat × Nat × Nat) → List Fr
  | _, [] => []
  | k, t :: l => mkFr EL k t :: mkG EL (Nat.succ k) l
/-- `n` lanes of `b` bits with the value `c` -/
def lanes (b c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add c (Nat.mul (Nat.pow 2 b) (lanes b c n))
def ind (x u : Nat) : Nat := Bool.rec 0 1 (Nat.beq x u)
/-- the lanes of the edges at the vertex `u` -/
def mu (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => Nat.add (Nat.add (ind p.1 u) (ind p.2 u)) (Nat.mul 1048576 (mu u l))
def mkPZ : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => Nat.add (Nat.add 64 (Nat.mul 24 (ix p.1 p.2))) (Nat.mul 1048576 (mkPZ l))
def mus (EL : List (Nat × Nat)) (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => mu a EL :: mus EL (Nat.succ a) n
def mkMr (N F : Nat) (EL : List (Nat × Nat)) : Mr :=
  ⟨mkG EL 0 (dec (Nat.sub (Nat.mul 2 N) 4) F), mus EL 0 N, lanes 20 1 EL.length, mkPZ EL, lanes 48 34359738367 (Nat.sub (Nat.mul 2 N) 4), lanes 20 32767 N, Nat.sub (Nat.mul 2 N) 4, N⟩
/-- the side `x y` is in the list -/
def sideR (N : Nat) (EL : List (Nat × Nat)) (x y : Nat) : Bool := and2 (Blk.sideOK N EL x y) (Nat.blt (Blk.eid EL x y) EL.length)
/-- at most 32 vertices, the labels of the edges are below `N`, the sides of every face are in the list -/
def mapOK (N F : Nat) (EL : List (Nat × Nat)) : Bool :=
  and2 (Nat.ble N 32) (and2 (EL.all fun p => and2 (Nat.blt p.1 N) (Nat.blt p.2 N))
    ((dec (Nat.sub (Nat.mul 2 N) 4) F).all fun t => and2 (sideR N EL t.1 t.2.1) (and2 (sideR N EL t.2.1 t.2.2) (sideR N EL t.2.2 t.1))))

end Tammes.CertK.Row
