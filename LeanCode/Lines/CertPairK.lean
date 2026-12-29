module

public import Tammes.CertRowK

/-! # Paired certificates for antipodal triangulations, Init only

A triangulation of the sphere that is invariant under the antipodal map is given by one face of each antipodal pair, `F = 2 n - 2` triples with labels below `2 n`; `k + n` is the antipode of `k`.
Antipodal edges have the same length, so a certificate has one multiplier for each of the `E = 3 n - 3` pairs of edges, and one bound for each pair of faces: half of the work of `Tammes/CertRowK.lean`,
whose functions for a side, a face and the edges are used here with other places.

* An edge `e` of the quotient is a pair `(a, c)`, `a < n`, `a < c mod n`. The dart `x u` of a face belongs to the edge `e` and to the side `s = 0` if it is `a → c` or the image of `a → c` under the antipodal
  map, otherwise to `s = 1`. In the list of the faces every pair `(e, s)` occurs once.
* The coefficients `b` of `x` are stored for each `(e, s)`, lane `e + E s`. They need not be opposite: `a e = b (e, 0) + b (e, 1)` multiplies the coordinate `x` of the edge, and on the interval `[lo, hi]` it
  is at least `min (a lo) (a hi)`. So a certificate can use the ends of the intervals directly. The edges with `a e ≠ 0` are listed in `A`.
* A box has one field of 24 bits for each edge of the quotient. -/

@[expose] public noncomputable section
namespace Lines.Pair
open Tammes.FaceK (force and2)
open Tammes.CertK (fld put low high)
open Tammes.CertK.Blk (Sd Bk ins)
open Tammes.CertK.Row (T8 Rw pick fs vW vb sg salt loop mf sumV posW pol pol2 bitX)
set_option linter.unusedVariables false

/-- a certificate: the numbers of `Row.Rw`, with two lanes of `b` for an edge, the list of the edges with `a e ≠ 0` (after the path rows), and the multipliers of the first path rows of the list `PT` -/
structure Rq where
  (R : Rw) (A : List Nat) (Q : List Nat)
/-- a face: places of its edges, places of its sides in `b`, places of the edges in the box, place in `M` -/
structure Fq where
  (i j l bi bj bl u v w m : Nat)
/-- the numerals of a map: faces; for every vertex the lanes of its edges; 1 in every edge lane; places of the edges in the box; `2^35 - 1` in every face lane; `2^15 - 1` in every vertex lane;
`1 + 2^(20 E)`; `2^(20 E)`; numbers of edges, faces, vertices -/
structure Mq where
  (G : List Fq) (MU : List Nat) (J PZ K KW D S E n N : Nat)

/-! ## A side: the eight sign patterns of `W`, `b`, `q` -/
def v0 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b j) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v1 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b j) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v2 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b j) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v3 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AU) (Nat.mul (vb C.b j) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v4 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b j) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v5 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b j) k.XU)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
def v6 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b j) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QU))
def v7 (C : Rw) (i j : Nat) (k : Sd) : Nat := Nat.add (Nat.add (Nat.mul (vW C.W i) k.AL) (Nat.mul (vb C.b j) k.XL)) (Nat.add (Nat.mul (vb C.n i) k.NU) (Nat.mul (vb C.q i) k.QL))
/-- `g` if `b` is positive, `h` if it is negative -/
def ub (C : Rw) (j : Nat) (f : (Sd → Nat) → Bool) (g h : Sd → Nat) : Bool := Bool.rec (motive := fun _ => Bool) (f g) (f h) (sg C.b j)
def uP (C : Rw) (i j : Nat) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (ub C j f (v0 C i j) (v2 C i j)) (ub C j f (v1 C i j) (v3 C i j)) (sg C.q i)
def uN (C : Rw) (i j : Nat) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (ub C j f (v4 C i j) (v6 C i j)) (ub C j f (v5 C i j) (v7 C i j)) (sg C.q i)
/-- `f` of the function of the side -/
def side (C : Rw) (i j : Nat) (f : (Sd → Nat) → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (uP C i j f) (uN C i j f) (sg C.W i)

/-! ## A face -/
def face (C : Rw) (t : Fq) (D x0 x1 x2 : Nat) (L : List Bk) : Bool :=
  side C t.i t.bi fun g0 => side C t.j t.bj fun g1 => side C t.l t.bl fun g2 => loop g0 g1 g2 D x0 x1 x2 L
/-- the sum of the absolute values at the three sides, from the sums `S` of the sides -/
def Af (S : Nat) (t : Fq) : Nat := Nat.add (Nat.land (Nat.shiftRight S t.bi) 1048575) (Nat.add (Nat.land (Nat.shiftRight S t.bj) 1048575) (Nat.land (Nat.shiftRight S t.bl) 1048575))
def Tf (S M : Nat) (t : Fq) : Nat := Nat.add (mf M t.m) (Nat.mul 262144 (Af S t))
def fields (T : T8) (Y M : Nat) (t : Fq) (g : Nat → Nat → Nat → List Bk → Bool) : Bool :=
  force (fs Y t.u) fun x0 => force (fs Y t.v) fun x1 => force (fs Y t.w) fun x2 => pick T (Nat.shiftRight M t.m) (g x0 x1 x2)
def stF (T : T8) (C : Rw) (S Y : Nat) (t : Fq) : Bool :=
  and2 (Nat.ble (Af S t) 65535) (and2 (Nat.ble 17179869184 (Tf S C.M t)) (fields T Y C.M t (face C t (Nat.sub 51539607551 (Tf S C.M t)))))
def faces (T : T8) (C : Rw) (Y : Nat) (G : List Fq) (S : Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (stF T C S Y t) ih) G
/-- `|W| + |b| + n + |q|` in the lane of every side -/
def absS (C : Rw) (P : Mq) : Nat :=
  Nat.add (Nat.land C.b (Nat.mul 16383 (Nat.mul P.J P.D)))
    (Nat.mul P.D (Nat.add (Nat.land C.W (Nat.mul 131071 P.J)) (Nat.add (Nat.land C.n (Nat.mul 16383 P.J)) (Nat.land C.q (Nat.mul 16383 P.J)))))

/-! ## The edges: `n0 + n x + q x^2 ≥ 0` on the interval, `n0 = W - w u - w v` -/
/-- lanes `2^19 + n0` -/
def n0s (C : Rw) (P : Mq) : Nat := Nat.sub (Nat.add (Nat.mul 2 (posW C.W P.J)) (Nat.mul 557056 P.J)) (Nat.add (Nat.land C.W (Nat.mul 131071 P.J)) (sumV P.MU C.w))
/-- one edge at the ends of its interval -/
def endE (C : Rw) (P : Mq) (Y i : Nat) : Bool := pol2 C (Nat.land (Nat.shiftRight (n0s C P) i) 1048575) (fs Y (Nat.land (Nat.shiftRight P.PZ i) 1048575)) i
def edges (C : Rw) (P : Mq) (Y : Nat) : Bool :=
  and2 (Nat.beq (Nat.lor (Nat.land (Nat.land (n0s C P) C.q) (Nat.mul 524288 P.J)) (bitX C.X)) (Nat.mul 524288 P.J))
    (List.rec (motive := fun _ => Bool) true (fun i _ ih => and2 (endE C P Y i) ih) C.X)

/-! ## The terms `a e x` and the sum -/
/-- `b` where it is positive, in the lanes of the sides -/
def posB (b J2 : Nat) : Nat := Nat.land b (Nat.mul 16383 (Nat.land (Nat.shiftRight b 19) J2))
def negB (b J2 : Nat) : Nat := Nat.sub (Nat.land b (Nat.mul 16383 J2)) (posB b J2)
/-- the two lanes of every edge added -/
def two (S x : Nat) : Nat := Nat.add (Nat.mod x (Nat.pow 2 S)) (Nat.shiftRight x S)
/-- The edges `e` of the list, in increasing order. `U - V`: the lanes `a e`; `m`: the lanes that have been read; `p`: the sum of `a lo` for positive `a`, `q`: the sum of `- a hi` for negative `a`. -/
def ends (U V Y E : Nat) (f : Nat → Nat → Nat → Bool) (A : List Nat) : Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ m p q => f m p q) (fun e _ ih k m p q =>
    and2 (and2 (Nat.ble k e) (Nat.blt e E)) (force (fs Y (Nat.add 64 (Nat.mul 24 e))) fun x => force (Nat.land (Nat.shiftRight U (Nat.mul 20 e)) 1048575) fun u =>
      force (Nat.land (Nat.shiftRight V (Nat.mul 20 e)) 1048575) fun v =>
      ih (Nat.succ e) (Nat.lor m (Nat.shiftLeft 1048575 (Nat.mul 20 e))) (Nat.add p (Nat.mul (Nat.sub u v) (Nat.mod x 4096))) (Nat.add q (Nat.mul (Nat.sub v u) (Nat.div x 4096))))) A
/-- `sum m < 2 pi 2^16 sum w + 64 (p - q)`; `s` = sum of the lanes `m + 2^34`, `a` = sum of the `N` lanes `w + 2^14`, `b = 2^14 N` -/
def tot (n s a b p q : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.mul s 10000000000) (Nat.add (Nat.mul 4117748322926592 (Nat.sub b a)) (Nat.mul 640000000000 q)))
    (Nat.add (Nat.mul n 171798691840000000000) (Nat.add (Nat.mul 4117748322795520 (Nat.sub a b)) (Nat.mul 640000000000 p)))
/-- Path rows: an entry `(K, β, m)` of the list `PT` is an inequality `sum c e x e ≥ β / 1024` with integers `0 ≤ c e ≤ m`, `K` has the lanes `c e`. `μ` times the row is subtracted from the terms
`a e x e`: `V` grows by `μ K`, `p` by `μ β`; `s`: the sum of `μ m`. -/
def pth (f : Nat → Nat → Nat → Bool) (Q : List Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool) (fun _ s V p => f s V p) (fun μ _ ih PT s V p =>
    List.rec (motive := fun _ => Bool) false (fun k PT' _ => ih PT' (Nat.add s (Nat.mul μ k.2.2)) (Nat.add V (Nat.mul μ k.1)) (Nat.add p (Nat.mul μ k.2.1))) PT) Q
/-- the last test -/
def lastT (C : Rq) (P : Mq) (U V m p q : Nat) : Bool := and2 (Nat.beq (Nat.lor (Nat.xor U V) m) m)
    (tot P.n (Nat.mod (Nat.land C.R.M P.K) 281474976710655) (Nat.mod (Nat.land C.R.w P.KW) 1048575) (Nat.mul P.N 16384) p q)
def total (PT : List (Nat × Nat × Nat)) (C : Rq) (P : Mq) (Y : Nat) : Bool :=
  force (two P.S (posB C.R.b (Nat.mul P.J P.D))) fun U => force (two P.S (negB C.R.b (Nat.mul P.J P.D))) fun V =>
  pth (fun s V p => and2 (Nat.blt s 524288) (force V fun V => force p fun p => ends U V Y P.E (lastT C P U V) C.A 0 0 p 0)) C.Q PT 0 V 0

/-- **the certificate `C` excludes the box `Z`**, `Y = salt Z s` -/
def one (T : T8) (PT : List (Nat × Nat × Nat)) (P : Mq) (C : Rq) (Y : Nat) : Bool := and2 (total PT C P Y) (and2 (edges C.R P Y) (force (absS C.R P) (faces T C.R Y P.G)))

/-! ## Maps -/
/-- `n` triples, 6 bits for a label -/
def decQ : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, F => (Nat.mod F 64, Nat.mod (Nat.shiftRight F 6) 64, Nat.mod (Nat.shiftRight F 12) 64) :: decQ n (Nat.shiftRight F 18)
/-- the edge of the dart `x u` in the canonical form -/
def canQ (n x u : Nat) : Nat × Nat :=
  let a := Nat.mod x n; let c := Nat.mod u n
  let k := Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) 0 n (Nat.blt u n)) (Bool.rec (motive := fun _ => Nat) n 0 (Nat.blt u n)) (Nat.blt x n)
  Bool.rec (motive := fun _ => Nat × Nat) (c, Nat.add a k) (a, Nat.add c k) (Nat.blt a c)
/-- the side of the dart `x u` -/
def sidQ (n x u : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.blt u n)) (Bool.rec (motive := fun _ => Nat) 1 0 (Nat.blt x n)) (Nat.blt (Nat.mod x n) (Nat.mod u n))
def eidQ (n : Nat) (EL : List (Nat × Nat)) (x u : Nat) : Nat := Tammes.CertK.Blk.pos (canQ n x u).1 (canQ n x u).2 EL
def mkFq (n E : Nat) (EL : List (Nat × Nat)) (k : Nat) (t : Nat × Nat × Nat) : Fq :=
  let i := eidQ n EL t.1 t.2.1; let j := eidQ n EL t.2.1 t.2.2; let l := eidQ n EL t.2.2 t.1
  ⟨Nat.mul 20 i, Nat.mul 20 j, Nat.mul 20 l, Nat.mul 20 (Nat.add i (Nat.mul E (sidQ n t.1 t.2.1))), Nat.mul 20 (Nat.add j (Nat.mul E (sidQ n t.2.1 t.2.2))), Nat.mul 20 (Nat.add l (Nat.mul E (sidQ n t.2.2 t.1))),
    Nat.add 64 (Nat.mul 24 i), Nat.add 64 (Nat.mul 24 j), Nat.add 64 (Nat.mul 24 l), Nat.mul 48 k⟩
def mkG (n E : Nat) (EL : List (Nat × Nat)) : Nat → List (Nat × Nat × Nat) → List Fq
  | _, [] => []
  | k, t :: l => mkFq n E EL k t :: mkG n E EL (Nat.succ k) l
/-- the edges with labels below `n` -/
def absE (n : Nat) (EL : List (Nat × Nat)) : List (Nat × Nat) := EL.map fun p => (p.1, Nat.mod p.2 n)
/-- `n` lanes of 20 bits with the places of the edges in the box -/
def plc (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (Nat.add 64 (Nat.mul 24 k)) (Nat.mul 1048576 (plc (Nat.succ k) n))
def mkMq (n F : Nat) (EL : List (Nat × Nat)) : Mq :=
  let E := EL.length; let f := Nat.sub (Nat.mul 2 n) 2
  ⟨mkG n E EL 0 (decQ f F), Tammes.CertK.Row.mus (absE n EL) 0 n, Tammes.CertK.Row.lanes 20 1 E, plc 0 E, Tammes.CertK.Row.lanes 48 34359738367 f, Tammes.CertK.Row.lanes 20 32767 n,
    Nat.add 1 (Nat.pow 2 (Nat.mul 20 E)), Nat.mul 20 E, E, f, n⟩

/-- the places `(e, s)` of the sides of a list of faces -/
def sidesQ (n E : Nat) (EL : List (Nat × Nat)) : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | t :: l => Nat.add (eidQ n EL t.1 t.2.1) (Nat.mul E (sidQ n t.1 t.2.1)) :: Nat.add (eidQ n EL t.2.1 t.2.2) (Nat.mul E (sidQ n t.2.1 t.2.2)) ::
      Nat.add (eidQ n EL t.2.2 t.1) (Nat.mul E (sidQ n t.2.2 t.1)) :: sidesQ n E EL l
/-- one bit for every number of the list, `none` if a number comes twice -/
def bits (l : List Nat) : Nat → Bool → Nat × Bool :=
  List.rec (motive := fun _ => Nat → Bool → Nat × Bool) (fun m b => (m, b)) (fun i _ ih m b => force (Nat.lor m (Nat.pow 2 i)) fun m' => ih m' (and2 b (Nat.beq (Nat.land m (Nat.pow 2 i)) 0))) l
/-- the dart `x u` is one of an edge of the list -/
def dartQ (n : Nat) (EL : List (Nat × Nat)) (x u : Nat) : Bool :=
  and2 (Nat.blt x (Nat.mul 2 n)) (and2 (Nat.blt u (Nat.mul 2 n)) (and2 (Bool.not (Nat.beq (Nat.mod x n) (Nat.mod u n)))
    (and2 (Nat.blt (eidQ n EL x u) EL.length) (and2 (Nat.beq (Tammes.CertK.Blk.nth (0, 0) EL (eidQ n EL x u)).1 (canQ n x u).1) (Nat.beq (Tammes.CertK.Blk.nth (0, 0) EL (eidQ n EL x u)).2 (canQ n x u).2)))))
end Lines.Pair
