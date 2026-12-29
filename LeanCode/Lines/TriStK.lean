import Tammes.LocFastK

/-! # Rows of triangle functions on a box of inner products: checker (Init only)

State: for every edge the ends of its product, units `2^-30`, between `1/2` and `7/8`. A row `W` holds `n` weights of the lines and `E` numbers of the edges, all plus `h = 2^(m-1)` in fields
of `m` bits; the numbers of the edges are multiplied by `2^s`. All rows of a state are evaluated together, one lane of 160 bits for every row (`pk`, `mn2` as in `Tammes/LocFastK.lean`).

For a triangle with the lines `a b c` and the products `x = <b,c>`, `y = <c,a>`, `z = <a,b>` the sum of weight times angle, plus the parts of the edges, is bounded from below on the box by its smallest
value at the 8 corners, minus a part for the second derivatives (`c_e`): these are `S^3/m^2` times polynomials `Q`, which are evaluated at the corners, too.
Units: angles `2^-32`, `Q` `2^-32`, total `2^-62`. -/

noncomputable section
namespace Lines.TriS
open Tammes.Loc.K Tammes.Loc.K.Ps

/-- a fixed direction `(8+i)^j = C + i S` (`o = true`: `-C + i S`, an obtuse angle), its angle `al` in units `2^-64`; `n0 = 2^60 S`, `d0 = 2^60 C` -/
structure Rf where
  C : Nat
  S : Nat
  al : Nat
  n0 : Nat
  d0 : Nat
  o : Bool
/-- a triangle: lines `a b c`, edges `bc`, `ca`, `ab`; `true`: the first triangle of this edge -/
structure Tr where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  f : Bool
  g : Bool
  h : Bool
structure Iv where
  lo : Nat
  hi : Nat
/-- smallest values of a triangle at the lower and at the upper end of an edge, all lanes -/
structure Rec where
  l : Nat
  u : Nat

/-- what the corners of a triangle have in common: `H`, `ones`, `h`, the lanes of the three weights, the directions -/
structure Env where
  H : Nat
  one : Nat
  h : Nat
  Wa : Nat
  Wb : Nat
  Wc : Nat
  ra : Rf
  rb : Rf
  rc : Rf

/-- one step `c - (u a) 2^-32` of the series of the arctangent -/
def hs (c u a : Nat) : Nat := Nat.sub c (Nat.shiftRight (Nat.mul u a) 32)
/-- `al + y p`; `Y = y + 2^32` -/
def ang4 (al Y p : Nat) (k : Nat → Bool) : Bool := k (Nat.shiftRight (Nat.sub (Nat.add al (Nat.mul Y p)) (Nat.mul 4294967296 p)) 32)
def ang3 (al Y u : Nat) (k : Nat → Bool) : Bool := nd (Nat.ble u 386547056) <|
  ang4 al Y (Nat.sub 4294967296 (Nat.shiftRight (Nat.mul u (Nat.sub 1431655765 (Nat.shiftRight (Nat.mul u (Nat.sub 858993459 (Nat.shiftRight (Nat.mul u (Nat.sub 613566756 (Nat.shiftRight (Nat.mul u
    (Nat.sub 477218588 (Nat.shiftRight (Nat.mul u 390451572) 32))) 32))) 32))) 32))) 32)) k
def ang2 (al Y : Nat) (k : Nat → Bool) : Bool := ang3 al Y (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul Y Y) 18446744073709551616) (Nat.mul 8589934592 Y)) 32) k
/-- the angle of the direction `(t, s)`, `t = T - 2^60`: turned by the fixed direction, then the series of the arctangent; `y = num / den` plus 1 is formed, so there is no sign -/
def angA (r : Rf) (s T : Nat) (k : Nat → Bool) : Bool :=
  let den := Nat.sub (Nat.add (Nat.mul T r.C) (Nat.mul s r.S)) r.d0; ang2 r.al (Nat.div (Nat.mul 4294967296 (Nat.sub (Nat.add (Nat.add (Nat.mul s r.C) r.n0) den) (Nat.mul T r.S))) den) k
/-- the same with `-C` instead of `C` -/
def angO (r : Rf) (s T : Nat) (k : Nat → Bool) : Bool :=
  let den := Nat.sub (Nat.add (Nat.mul s r.S) r.d0) (Nat.mul T r.C); ang2 r.al (Nat.div (Nat.mul 4294967296 (Nat.sub (Nat.add r.n0 den) (Nat.add (Nat.mul T r.S) (Nat.mul s r.C)))) den) k
def ang (r : Rf) (s T : Nat) (k : Nat → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (angA r s T k) (angO r s T k) r.o

/-- square root, four steps from `s`, checked -/
def rt2 (d s q : Nat) (k : Nat → Bool) : Bool := nd (Nat.ble q (Nat.add d (Nat.shiftRight d 30))) <| nd (Nat.ble d (Nat.add q (Nat.shiftRight q 30))) <| k s
def rt1 (d s : Nat) (k : Nat → Bool) : Bool := k (Nat.shiftRight (Nat.add s (Nat.div d s)) 1)
def rt (d s : Nat) (k : Nat → Bool) : Bool := rt1 d s fun s => rt1 d s fun s => rt1 d s fun s => rt1 d s fun s => rt2 d s (Nat.mul s s) k

/-- a linear function of the three weights in all lanes, plus `2^60` -/
def lin3 (e : Env) (a b c : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul a e.Wa) (Nat.mul b e.Wb)) (Nat.mul c e.Wc)) (Nat.mul (Nat.sub 1152921504606846976 (Nat.mul e.h (Nat.add (Nat.add a b) c))) e.one)

/-- minimum and maximum in every lane, as `mn2`, but without forcing: the kernel keeps the values of closed terms, so a number used several times is computed once -/
def lx (H X Y : Nat) : Nat := let d := Nat.sub (Nat.add X H) Y; let c := Nat.land d H; Nat.land d (Nat.sub c (Nat.shiftRight c 159))
def mnN (H X Y : Nat) : Nat := Nat.sub X (lx H X Y)
def mxN (H X Y : Nat) : Nat := Nat.add Y (lx H X Y)

/-- the polynomials of one side `x` (opposite line `a`), units `2^-32`, plus `2^32`. `X Y Z`: `t + 1`, units `2^-32`; `m`: `1 - x^2`; `P1 = X Y + 2^64`, `S1 = 2^32 (X + Y)`, `P2, S2` with `Z`; `Dx Dy Dz`: `D` times the products -/
def qa (X m : Nat) (k : Nat → Bool) : Bool := let mm := Nat.mul m m; k (Nat.shiftRight (Nat.sub (Nat.add 79228162514264337593543950336 (Nat.mul 4294967296 mm)) (Nat.mul X mm)) 64)
def qc (Y m P1 S1 Dx Dz : Nat) (k : Nat → Bool) : Bool :=
  k (Nat.shiftRight (Nat.sub (Nat.add (Nat.add 79228162514264337593543950336 (Nat.mul m P1)) (Nat.mul (Nat.mul 2 Dx) Y)) (Nat.add (Nat.mul m (Nat.add S1 Dz)) (Nat.mul 8589934592 Dx))) 64)
/-- one corner of the box, part 3: the largest values of the polynomials; `X Y Z`, `D` rounded -/
def cor4 (e : Env) (X Y Z mx my mz P1 S1 P2 S2 P3 S3 Dx Dy Dz Ma Mb Mc : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  qa X mx fun a => qc Z mx P2 S2 Dx Dy fun b => qc Y mx P1 S1 Dx Dz fun c => let Ma := mxN e.H Ma (lin3 e a b c)
  qa Y my fun b => qc X my P1 S1 Dy Dz fun c => qc Z my P3 S3 Dy Dx fun a => let Mb := mxN e.H Mb (lin3 e a b c)
  qa Z mz fun c => qc Y mz P3 S3 Dz Dx fun a => qc X mz P2 S2 Dz Dy fun b => let Mc := mxN e.H Mc (lin3 e a b c); k Ma Mb Mc
def cor3 (e : Env) (X Y Z D x y z xx yy zz Ma Mb Mc : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  let X := Nat.shiftRight X 28; let Y := Nat.shiftRight Y 28; let Z := Nat.shiftRight Z 28; let D := Nat.shiftRight D 58; cor4 e X Y Z (Nat.shiftRight (Nat.sub 1152921504606846976 xx) 28) (Nat.shiftRight (Nat.sub 1152921504606846976 yy) 28) (Nat.shiftRight (Nat.sub 1152921504606846976 zz) 28)
    (Nat.add (Nat.mul X Y) 18446744073709551616) (Nat.mul 4294967296 (Nat.add X Y)) (Nat.add (Nat.mul X Z) 18446744073709551616) (Nat.mul 4294967296 (Nat.add X Z))
    (Nat.add (Nat.mul Y Z) 18446744073709551616) (Nat.mul 4294967296 (Nat.add Y Z)) (Nat.mul D (Nat.mul 4 x)) (Nat.mul D (Nat.mul 4 y)) (Nat.mul D (Nat.mul 4 z)) Ma Mb Mc k
/-- part 2: the lane of the row at this corner -/
def cor2 (e : Env) (X Y Z g s : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  ang e.ra s X fun a => ang e.rb s Y fun b => ang e.rc s Z fun c => let v := Nat.add (lin3 e a b c) g; k X Y Z v
/-- the smaller number -/
def mnS (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b)
/-- one corner of the box: the lane of the row at this corner, the square root, the largest values of the polynomials -/
def corner (e : Env) (x y z xx yy zz g s sm Ma Mb Mc : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let D := Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul (Nat.mul 2 x) (Nat.mul y z))) (Nat.mul 1073741824 (Nat.add (Nat.add xx yy) zz)); nd (Nat.blt 0 D) <|
  let d := Nat.mul 1073741824 D; rt d s fun s =>
  cor2 e (Nat.sub (Nat.add (Nat.mul 1073741824 x) 1152921504606846976) (Nat.mul y z)) (Nat.sub (Nat.add (Nat.mul 1073741824 y) 1152921504606846976) (Nat.mul x z))
    (Nat.sub (Nat.add (Nat.mul 1073741824 z) 1152921504606846976) (Nat.mul x y)) g s fun X Y Z v =>
  cor3 e X Y Z D x y z xx yy zz Ma Mb Mc fun Ma Mb Mc => k v s (mnS s sm) Ma Mb Mc

/-- upper bound of the part of the second derivative for the side `x`, all lanes: `M`: largest value over the corners, `Zr`: the value zero, `s3`: bound of `D^(-3/2)`, `ty, tz`: bounds of `|y - x z|`, `|z - x y|` (units `2^-32`) -/
def corr (H AWa AWb AWc M Zr s3 x0 x1 xx1 y0 y1 z0 z1 ty tz : Nat) (k : Nat → Bool) : Bool :=
  let d := Nat.sub x1 x0; let d := Nat.mul d d; let e := Nat.sub y1 y0; let e := Nat.mul (Nat.mul e e) ty; let f := Nat.sub z1 z0; let f := Nat.mul (Nat.mul f f) tz
  let m := Nat.sub 1152921504606846976 xx1; let sg := Nat.add (Nat.div (Nat.mul (Nat.mul 36028797018963968 d) s3) (Nat.mul m m)) 1
  let u := Nat.mul 6 (Nat.add 1 (Nat.shiftRight (Nat.add 1152921504606846976 xx1) 28)); let w := Nat.mul 48 x1; let d2 := Nat.mul 83010348331692982272 d
  let ka := Nat.add 32 (Nat.div (Nat.mul 33 d) 21474836480)
  let kb := Nat.add 32 (Nat.shiftRight (Nat.add d2 (Nat.add (Nat.mul u e) (Nat.mul w f))) 95)
  let kc := Nat.add 32 (Nat.shiftRight (Nat.add d2 (Nat.add (Nat.mul w e) (Nat.mul u f))) 95)
  k (Nat.mul sg (Nat.sub (mxN H (Nat.add M (Nat.add (Nat.add (Nat.mul ka AWa) (Nat.mul kb AWb)) (Nat.mul kc AWc))) Zr) Zr))

/-- largest absolute value of `x - y z` on the box, units `2^-32`, rounded up -/
def tmx (x0 x1 p0 p1 : Nat) (k : Nat → Bool) : Bool :=
  let a := Nat.sub (Nat.mul 1073741824 x1) p0; let b := Nat.sub p1 (Nat.mul 1073741824 x0); k (Nat.add 1 (Nat.shiftRight (Bool.rec (motive := fun _ => Nat) b a (Nat.ble b a)) 28))

/-- smallest values at both ends of the three sides from the 8 corners (order `x y z`) -/
def ends (H v0 v1 v2 v3 v4 v5 v6 v7 : Nat) (k : Rec → Rec → Rec → Nat → Bool) : Bool :=
  let a0 := mnN H v0 v1; let a1 := mnN H v2 v3; let a2 := mnN H v4 v5; let a3 := mnN H v6 v7
  let b0 := mnN H v0 v2; let b1 := mnN H v1 v3; let b2 := mnN H v4 v6; let b3 := mnN H v5 v7
  let x0 := mnN H a0 a1; let x1 := mnN H a2 a3; let y0 := mnN H a0 a2; let y1 := mnN H a1 a3; let z0 := mnN H b0 b2; let z1 := mnN H b1 b3
  let m := mnN H x0 x1; k ⟨x0, x1⟩ ⟨y0, y1⟩ ⟨z0, z1⟩ m

/-- the constants of a state -/
structure Cst where
  H : Nat
  one : Nat
  h : Nat
  H1 : Nat   -- h 2^s in all lanes
  Q0 : Nat   -- 2^60 - 3 h 2^32 in all lanes
  G0 : Nat   -- 3 h 2^s in all lanes

def okI (d : Iv) : Bool := nd (Nat.ble 536870912 d.lo) (nd (Nat.ble d.lo d.hi) (Nat.ble d.hi 939524096))
def side (o : Cst) (f : Bool) (L : Nat) (k : Nat → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (k (Nat.sub (Nat.mul 2 o.H1) L)) (k L) f

def getI (st : List Iv) (i : Nat) (k : Nat → Nat → Bool) : Bool := Iv.rec (motive := fun _ => Bool) (fun a b => fc a fun a => fc b fun b => k a b) (st.getD i ⟨0, 0⟩)
def getR (tab : List Rf) (i : Nat) (k : Rf → Bool) : Bool := Rf.rec (motive := fun _ => Bool) (fun C S al n0 d0 o => k ⟨C, S, al, n0, d0, o⟩) (tab.getD i ⟨0, 0, 0, 0, 0, false⟩)

/-- the 8 corners and what follows from them -/
def tri2 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz; corner ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc⟩ x0 y0 z0 p0 q0 r0 (Nat.add H1 g0) s 1152921504606846976 0 0 0 fun v0 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc'⟩ x0 y0 z1 p0 q0 r1 (Nat.add H1 g1) s sm Ma Mb Mc fun v1 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc'⟩ x0 y1 z1 p0 q1 r1 (Nat.add H1 g3) s sm Ma Mb Mc fun v3 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc⟩ x0 y1 z0 p0 q1 r0 (Nat.add H1 g2) s sm Ma Mb Mc fun v2 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc⟩ x1 y1 z0 p1 q1 r0 (Nat.add Lx g2) s sm Ma Mb Mc fun v6 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc'⟩ x1 y1 z1 p1 q1 r1 (Nat.add Lx g3) s sm Ma Mb Mc fun v7 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc'⟩ x1 y0 z1 p1 q0 r1 (Nat.add Lx g1) s sm Ma Mb Mc fun v5 s sm Ma Mb Mc =>
  corner ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc⟩ x1 y0 z0 p1 q0 r0 (Nat.add Lx g0) s sm Ma Mb Mc fun v4 s sm Ma Mb Mc =>
  nd (Nat.ble 4503599627370496 sm) <|
  let i := Nat.add (Nat.div 4951760157141521099596496896 sm) 2; let s3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul i i) i) 64) 1; tmx x0 x1 (Nat.mul y0 z0) (Nat.mul y1 z1) fun tx => tmx y0 y1 (Nat.mul x0 z0) (Nat.mul x1 z1) fun ty => tmx z0 z1 (Nat.mul x0 y0) (Nat.mul x1 y1) fun tz =>
  corr H Aa Ab Ac Ma Zr s3 x0 x1 p1 y0 y1 z0 z1 ty tz fun c1 => corr H Ab Ac Aa Mb Zr s3 y0 y1 q1 z0 z1 x0 x1 tz tx fun c2 => corr H Ac Aa Ab Mc Zr s3 z0 z1 r1 x0 x1 y0 y1 tx ty fun c3 =>
  ends H v0 v1 v2 v3 v4 v5 v6 v7 fun ex ey ez m =>
  fc (Nat.add P m) fun P => fc (Nat.add N (Nat.add (Nat.add (Nat.add c1 c2) c3) (Nat.mul 85899345920 (Nat.add (Nat.add Aa Ab) Ac)))) fun N => fc s fun s => k ex ey ez s P N

/-- the type of `tri2`; an equal function that the kernel evaluates faster can take its place in `runW` -/
abbrev TriF := Nat → Nat → Nat → Nat → Nat → Rf → Rf → Rf → Rf → Rf → Rf → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Rec → Rec → Rec → Nat → Nat → Nat → Bool) → Bool
/-- a triangle; `j`: the directions for the angles at `a`, `b`, `c` with the opposite product at its lower end, then with the upper end (4 bits each); `P`: sum of the smallest values, `N`: sum of what is subtracted -/
def tri (F : TriF) (o : Cst) (tab : List Rf) (cw ca cl : List Nat) (st : List Iv) (t : Tr) (j s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  getI st t.x fun x0 x1 => getI st t.y fun y0 y1 => getI st t.z fun z0 z1 =>
  nd (okI ⟨x0, x1⟩) <| nd (okI ⟨y0, y1⟩) <| nd (okI ⟨z0, z1⟩) <|
  fc (cw.getD t.a 0) fun Wa => fc (cw.getD t.b 0) fun Wb => fc (cw.getD t.c 0) fun Wc => fc (ca.getD t.a 0) fun Aa => fc (ca.getD t.b 0) fun Ab => fc (ca.getD t.c 0) fun Ac =>
  side o t.f (cl.getD t.x 0) fun Lx => side o t.g (cl.getD t.y 0) fun Ly => side o t.h (cl.getD t.z 0) fun Lz =>
  getR tab (Nat.mod j 16) fun ra => getR tab (Nat.mod (Nat.div j 16) 16) fun rb => getR tab (Nat.mod (Nat.div j 256) 16) fun rc =>
  getR tab (Nat.mod (Nat.div j 4096) 16) fun ra' => getR tab (Nat.mod (Nat.div j 65536) 16) fun rb' => getR tab (Nat.mod (Nat.div j 1048576) 16) fun rc' =>
  F o.one o.h Wa Wb Wc ra rb rc ra' rb' rc' o.H o.H1 o.Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s P N k

def tris (F : TriF) (o : Cst) (tab : List Rf) (cw ca cl : List Nat) (st : List Iv) (T : List Tr) (j s P N : Nat) (k : List Rec → Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (fun _ _ P N k => k [] P N)
    (fun t _ ih j s P N k => tri F o tab cw ca cl st t (Nat.mod j 16777216) s P N fun ex ey ez s P N => fc (Nat.shiftRight j 24) fun j => ih j s P N fun R P N => k (ex :: ey :: ez :: R) P N) T j s P N k

/-! ## the new ends -/
/-- the lane `r` -/
def gt (r X : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 160 r)) B
/-- row `r`: edge `i`, its place `p` in the list of the triangles, upper (`true`) or lower end. New end: `(hi u - lo v) / (u - v)`; `none`: not smaller than the box -/
structure Up where
  p : Nat
  i : Nat
  s : Bool

/-- the two values `u`, `v` at the ends of the edge (units `2^-62`), then the new end -/
def newEnd (R : List Rec) (P N : Nat) (st : List Iv) (r : Nat) (p : Up) (k : Nat → Bool) : Bool :=
  let e := R.getD p.p ⟨0, 0⟩; let d := st.getD p.i ⟨0, 0⟩
  fc (gt r e.l) fun a => fc (gt r e.u) fun b => fc (gt r P) fun P => fc (gt r N) fun N => fc d.lo fun lo => fc d.hi fun hi =>
  match p.s with
  | false => nd (Nat.blt a b |>.not) <| fc (Nat.mul 1073741824 (Nat.sub a b)) fun g => fc (Nat.add P g) fun U => nd (Nat.blt N U) <| fc (Nat.sub U N) fun U => nd (Nat.ble U g) <|
      fc (Nat.add lo (Nat.div (Nat.mul (Nat.sub hi lo) U) g)) k
  | true => nd (Nat.blt b a |>.not) <| fc (Nat.mul 1073741824 (Nat.sub b a)) fun g => fc (Nat.add P g) fun U => nd (Nat.blt N U) <| fc (Nat.sub U N) fun U => nd (Nat.ble U g) <|
      fc (Nat.sub hi (Nat.div (Nat.mul (Nat.sub hi lo) U) g)) k

def setLo (st : List Iv) (i v : Nat) : List Iv := match st, i with | [], _ => [] | d :: l, 0 => ⟨v, d.hi⟩ :: l | d :: l, i + 1 => d :: setLo l i v
def setHi (st : List Iv) (i v : Nat) : List Iv := match st, i with | [], _ => [] | d :: l, 0 => ⟨d.lo, v⟩ :: l | d :: l, i + 1 => d :: setHi l i v
def upd (st : List Iv) (p : Up) (v : Nat) : List Iv := match p.s with | true => setHi st p.i v | false => setLo st p.i v

def newEnds (R : List Rec) (P N : Nat) (st0 : List Iv) : List Up → Nat → List Iv → (List Iv → Bool) → Bool
  | [], _, st, k => k st
  | p :: l, r, st, k => newEnd R P N st0 r p fun v => newEnds R P N st0 l (r + 1) (upd st p v) k

def ivC (d : Iv) (k : Iv → Bool) : Bool := fc d.lo fun a => fc d.hi fun b => k ⟨a, b⟩
def stC : List Iv → (List Iv → Bool) → Bool
  | [], k => k []
  | d :: l, k => ivC d fun d => stC l fun l => k (d :: l)

/-- the absolute values of the weights of a line, all lanes -/
def absW (H h1 W : Nat) (k : Nat → Bool) : Bool := mn2 H W h1 fun a b => fc (Nat.sub b a) k
def cols (H h1 m : Nat) (rows : List Nat) : List Nat → (List Nat → List Nat → Nat → Bool) → Bool
  | [], k => k [] [] 0
  | v :: l, k => fc (col m v rows) fun c => absW H h1 c fun a => cols H h1 m rows l fun cs as S => fc (Nat.add S c) fun S => k (c :: cs) (a :: as) S
def colsL (m s : Nat) (rows : List Nat) : List Nat → (List Nat → Bool) → Bool
  | [], k => k []
  | v :: l, k => fc (Nat.mul s (col m v rows)) fun c => colsL m s rows l fun cs => k (c :: cs)

/-- the geometry: number of lines, edges, triangles -/
structure Geo where
  n : Nat
  E : Nat
  T : List Tr
/-- a step: size of the edge numbers `2^s`, directions, rows, new ends; `dead`: the last row excludes the whole box -/
structure Stp where
  s : Nat
  j : Nat
  rows : List Nat
  ups : List Up
  dead : Bool

/-- the side number `p` (three for every triangle, order `x y z`) is the edge `i` -/
def isSide (T : List Tr) (i p : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun t _ ih p => Bool.rec (motive := fun _ => Bool) (Nat.beq i (Nat.rec t.x (fun q _ => Nat.rec t.y (fun _ _ => t.z) q) p)) (ih (Nat.sub p 3)) (Nat.ble 3 p)) T p
def upsOk (T : List Tr) (l : List Up) : Bool := List.rec (motive := fun _ => Bool) true (fun u _ ih => nd (fc u.p fun p => isSide T u.i p) ih) l

/-- one step from the state `st`: `k` holds for the new state, or the box is empty. `m = 14` bits -/
def Stp.runW (F : TriF) (G : Geo) (tab : List Rf) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.ble p.s 40) <| nd (Nat.ble p.rows.length 256) <| nd (Nat.ble p.ups.length p.rows.length) <| nd (Nat.ble G.n 32) <| nd (Nat.ble G.T.length 64) <| nd (upsOk G.T p.ups) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 8192 one) fun h1 => fc (Nat.pow 2 p.s) fun s2 =>
  cols H h1 14 p.rows (List.range G.n) fun cw ca SF => colsL 14 s2 p.rows (List.range' G.n G.E) fun cl =>
  fc (Nat.mul s2 h1) fun H1 => fc (Nat.mul 1152815951490580480 one) fun Q0 =>
  tris F ⟨H, one, 8192, H1, Q0, 0⟩ tab cw ca cl st G.T p.j 288230376151711744 0 0 fun R P N =>
  fc (Nat.add (Nat.mul 1073741824 P) (Nat.mul (Nat.mul (Nat.mul G.n 8192) 28976077832308491369) one)) fun P =>
  fc (Nat.add (Nat.add N (Nat.mul 28976077832308491370 SF)) (Nat.mul (Nat.mul (Nat.mul G.T.length 1073741824) (Nat.add 1152921504606846976 (Nat.mul 24576 s2))) one)) fun N =>
  match p.dead with
  | true => fc (gt (Nat.sub p.rows.length 1) P) fun a => fc (gt (Nat.sub p.rows.length 1) N) fun b => Nat.blt b a
  | false => newEnds R P N st p.ups 0 st fun st => stC st k
def Stp.run (G : Geo) (tab : List Rf) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool := p.runW tri2 G tab st k

end Lines.TriS
