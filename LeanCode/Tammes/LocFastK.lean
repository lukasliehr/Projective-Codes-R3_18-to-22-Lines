import Tammes.LocPassK

/-! # Contraction steps, packed, with natural numbers only: checker (Init only)

The same bounds as in `Tammes/LocPassK.lean` (three control points in `x`, corners in `y` and `z`), about ten times faster in the kernel: when all products of a
corner are positive, no integer with a sign is needed. The determinant is
evaluated only at the corners of the box where it is smallest and largest. -/

noncomputable section
namespace Tammes.Loc.K.Ps

/-- minimum and maximum in every lane, as `mm`. The kernel finds numbers by their lowest 64 bits, and the comparison bits `Nat.land d H` are nearly always the same there: they are not
given a name, otherwise the time grows with the square of the number of cells. -/
def mn2 (H X Y : Nat) (k : Nat → Nat → Bool) : Bool :=
  fc (Nat.sub (Nat.add X H) Y) fun d => fc (Nat.land d (Nat.sub (Nat.land d H) (Nat.shiftRight (Nat.land d H) 159))) fun e =>
  fc (Nat.sub X e) fun a => fc (Nat.add Y e) fun b => k a b
/-- `n` steps towards `1/√d`; `d` in units `2^-64`, `r` in units `2^-32` -/
def her (d n r : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) k (fun _ ih r => fc (Nat.div (Nat.add r (Nat.div 340282366920938463463374607431768211456 (Nat.mul d r))) 2) ih) n r

/-- the determinant, units `2^-96` -/
def dN (x y z : Nat) : Nat :=
  Nat.sub (Nat.add 79228162514264337593543950336 (Nat.mul 2 (Nat.mul (Nat.mul x y) z))) (Nat.mul 4294967296 (Nat.add (Nat.add (Nat.mul x x) (Nat.mul y y)) (Nat.mul z z)))
/-- where `D` is smallest and largest as a function of `a` on `a1 .. a2`: it decreases when `b c <= a`, increases when `b c >= a` on the whole box; otherwise both ends count
and a part of the square of the width. `k`: one end only, ends for the minimum, ends for the maximum, the square -/
def md (a1 a2 b1 b2 c1 c2 : Nat) (k : Bool → Nat → Nat → Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (fc (Nat.mul (Nat.sub a2 a1) (Nat.sub a2 a1)) fun q => k false a1 a2 q) (k true a1 a2 0) (Nat.ble (Nat.mul 4294967296 a2) (Nat.mul b1 c1)))
    (k true a2 a1 0) (Nat.ble (Nat.mul b2 c2) (Nat.mul 4294967296 a1))
/-- the smaller, the larger value -/
def lsr (a b : Nat) (k : Nat → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (k b) (k a) (Nat.ble a b)
def gtr (a b : Nat) (k : Nat → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (k a) (k b) (Nat.ble a b)
def two (sel : Nat → Nat → (Nat → Bool) → Bool) (one : Bool) (u v : Nat) (f : Nat → (Nat → Bool) → Bool) (k : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (f u fun a => f v fun b => sel a b k) (f u k) one

/-- bounds of `1/√D` on a box; `r`: any positive number, best near the value -/
def dF (x1 x2 y1 y2 z1 z2 s r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  nd (Nat.blt x2 4294967296) <| nd (Nat.blt y2 4294967296) <| nd (Nat.blt z2 4294967296) <|
  md x1 x2 y1 y2 z1 z2 fun ox xu xv qx => md y1 y2 x1 x2 z1 z2 fun oy yu yv qy => md z1 z2 x1 x2 y1 y2 fun oz zu zv qz =>
  two lsr ox xu xv (fun x k => two lsr oy yu yv (fun y k => two lsr oz zu zv (fun z k => fc (dN x y z) k) k) k) fun lo =>
  two gtr ox xv xu (fun x k => two gtr oy yv yu (fun y k => two gtr oz zv zu (fun z k => fc (dN x y z) k) k) k) fun hi =>
  fc (Nat.shiftRight lo 32) fun dl => fc (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 4 hi) (Nat.mul 4294967296 (Nat.add (Nat.add qx qy) qz))) 34) 1) fun dh =>
  nd (Nat.blt 0 dl) <| her (Nat.shiftRight (Nat.add dl dh) 1) s r fun r => her dl 1 r fun r1 => her dh 1 r fun r2 => nd (Nat.blt 0 r1) <|
  fc (Nat.add (Nat.div (Nat.add r1 (Nat.div 340282366920938463463374607431768211456 (Nat.mul dl r1))) 2) 1) fun sh =>
  fc (Nat.shiftRight (Nat.mul r2 (Nat.sub 1020847100762815390390123822295304634368 (Nat.mul dh (Nat.mul r2 r2)))) 129) fun sl =>
  nd (Nat.ble sh 68719476736) <| nd (Nat.ble sl 68719476736) <| k sl sh r

/-- one control point `p, q` in `x`: minimum and maximum of the linear function over the corners in `y, z`, in all lanes, units `2^-68`, plus `2^98` -/
def gF (H one h h2 Wb Wc p q y1 y2 z1 z2 dy dz s : Nat) (k : Nat → Nat → Bool) : Bool :=
  fc (Nat.sub 18446744073709551616 (Nat.mul p q)) fun den => fc (Nat.div 1267650600228229401496703205376 den) fun ka =>
  fc (Nat.div (Nat.mul (Nat.add p q) 147573952589676412928) den) fun si => nd (Nat.ble ka 549755813888) <|
  fc (Nat.mul h (Nat.sub (Nat.mul 3 ka) si)) fun o => fc (Nat.mul (Nat.mul h2 ka) one) fun c =>
  fc (Nat.sub (Nat.add (Nat.mul ka Wb) c) (Nat.mul si Wc)) fun A => fc (Nat.sub (Nat.add (Nat.mul ka Wc) c) (Nat.mul si Wb)) fun B =>
  mn2 H (Nat.add (Nat.mul y1 A) (Nat.mul (Nat.mul o dy) one)) (Nat.mul y2 A) fun a1 a2 =>
  mn2 H (Nat.add (Nat.mul z1 B) (Nat.mul (Nat.mul o dz) one)) (Nat.mul z2 B) fun b1 b2 =>
  fc (Nat.mul (Nat.sub 316912650057057350374175801344 (Nat.mul o s)) one) fun e =>
  fc (Nat.add (Nat.add a1 b1) e) fun lo => fc (Nat.add (Nat.add a2 b2) e) fun hi => k lo hi

/-- a corner on one piece; `WA = 2^68 Wa`, `M`: the low 124 bits of every lane; the result as in `cellL` -/
def cellF (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  dF x1 x2 y1 y2 z1 z2 s r fun sl sh r =>
  fc (Nat.sub y2 y1) fun dy => fc (Nat.sub z2 z1) fun dz => fc (Nat.add y2 z2) fun s =>
  gF H one h h2 Wb Wc x1 x1 y1 y2 z1 z2 dy dz s fun l1 h1 => gF H one h h2 Wb Wc x1 x2 y1 y2 z1 z2 dy dz s fun l2 h2' => gF H one h h2 Wb Wc x2 x2 y1 y2 z1 z2 dy dz s fun l3 h3 =>
  mn2 H l1 l2 fun lo _ => mn2 H lo l3 fun lo _ => mn2 H h1 h2' fun _ hi => mn2 H hi h3 fun _ hi =>
  fc (Nat.land (Nat.shiftRight (Nat.sub (Nat.add lo cl) WA) 36) M) fun lo =>
  fc (Nat.land (Nat.shiftRight (Nat.sub (Nat.add hi ch) WA) 36) M) fun hi =>
  fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sl)) one) fun c1 =>
  fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sh)) one) fun c2 =>
  mn2 H (Nat.add (Nat.mul sl lo) c1) (Nat.add (Nat.mul sh lo) c2) fun lo _ =>
  mn2 H (Nat.add (Nat.mul sl hi) c1) (Nat.add (Nat.mul sh hi) c2) fun _ hi => k lo hi r

/-- an end of the interval of an edge on the pieces: `(p + j a - j b) / n` on the piece `j` -/
structure Lin where
  p : Nat
  a : Nat
  b : Nat
/-- `p + j s` with a sign; it has to be positive up to `j = n` -/
def lin (p s : Int) (n : Nat) (k : Lin → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun p => Int.rec (motive := fun _ => Bool) (fun a => fc p fun p => fc a fun a => k ⟨p, a, 0⟩)
    (fun b => fc p fun p => fc (Nat.add b 1) fun b => nd (Nat.ble (Nat.mul n b) p) (k ⟨p, 0, b⟩)) s) (fun _ => false) p
def neg (a : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) a
def linLo (own : Bool) (x : Int) (c : Int) (d : Int) (n : Nat) (k : Lin → Bool) : Bool :=
  match own with
  | true => (match neg d with
    | true => lin (Int.add (Int.mul (Int.ofNat n) x) d) d n k
    | false => lin (Int.mul (Int.ofNat n) x) d n k)
  | false => lin (Int.mul (Int.ofNat n) (Int.add x c)) 0 n k
def linHi (own : Bool) (x : Int) (c : Int) (d : Int) (n : Nat) (k : Lin → Bool) : Bool :=
  match own with
  | true => (match neg d with
    | true => lin (Int.add (Int.mul (Int.ofNat n) x) (Int.ofNat (Nat.sub n 1))) d n k
    | false => lin (Int.add (Int.add (Int.mul (Int.ofNat n) x) d) (Int.ofNat (Nat.sub n 1))) d n k)
  | false => lin (Int.mul (Int.ofNat n) (Int.add x c)) 0 n k
/-- both ends, see `mvs` -/
def ends2 (k ku : Bool) (x d : Iv) (n : Nat) (f : Lin → Lin → Bool) : Bool :=
  let own := match k with | true => ku | false => (match ku with | true => false | false => true)
  let c : Iv := match k with | true => d | false => ⟨0, 0⟩
  linLo own x.lo c.lo d.lo n fun l => linHi own x.hi c.hi d.hi n fun h => f l h
def Lin.at (l : Lin) (n j : Nat) : Nat := Nat.div (Nat.sub (Nat.add l.p (Nat.mul j l.a)) (Nat.mul j l.b)) n

/-- the pieces `j - 1, ..., 0`. The recursion is written with `Nat.rec`: with the compiled recursion of Lean the time for a piece grows with the number of pieces -/
def piecesF (H one M h h2 cl ch Wb Wc WA n : Nat) (a1 a2 b1 b2 c1 c2 : Lin) (j s r L U : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ L U => k L U)
    (fun j ih s r L U =>
      fc (a1.at n j) fun x1 => fc (a2.at n j) fun x2 => fc (b1.at n j) fun y1 => fc (b2.at n j) fun y2 => fc (c1.at n j) fun z1 => fc (c2.at n j) fun z2 =>
      cellF H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r fun lo hi r => fc (Nat.add L lo) fun L => fc (Nat.add U hi) fun U => ih 2 r L U) j s r L U

/-- a corner, as `cor` -/
def corF (H one M h h2 cl ch : Nat) (cs : List Nat) (t : Tm) (st : List Iv) (n L U : Nat) (k : Nat → Nat → Bool) : Bool :=
  fc (cs.getD t.k.b 0) fun Wb => fc (cs.getD t.k.c 0) fun Wc => fc (Nat.mul 295147905179352825856 (cs.getD t.k.a 0)) fun WA =>
  ivC (st.getD t.ix ⟨0, 0⟩) fun dx => ivC (st.getD t.iy ⟨0, 0⟩) fun dy => ivC (st.getD t.iz ⟨0, 0⟩) fun dz =>
  ends2 t.k.kx t.k.kx t.k.x dx n fun a1 a2 => ends2 t.k.kx t.k.ky t.k.y dy n fun b1 b2 => ends2 t.k.kx t.k.kz t.k.z dz n fun c1 c2 =>
  piecesF H one M h h2 cl ch Wb Wc WA n a1 a2 b1 b2 c1 c2 n 6 8589934592 L U k

def edgesF (H one M h h2 cl ch b : Nat) (cs : List Nat) (st : List Iv) (n : Nat) (es : List (Tm × Tm)) (L U : Nat) (k : List Rec → Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (fun L U k => k [] L U)
    (fun e _ ih L U k =>
      corF H one M h h2 cl ch cs e.1 st n 0 0 fun x y => corF H one M h h2 cl ch cs e.2 st n x y fun jl ju =>
      ivC (st.getD e.1.ix ⟨0, 0⟩) fun d => endL one b jl ju d.lo fun a1 b1 => endL one b jl ju d.hi fun a2 b2 =>
      mn2 H a1 a2 fun pl _ => mn2 H b1 b2 fun _ pu => fc (Nat.add L pl) fun L => fc (Nat.add U pu) fun U =>
      ih L U fun R L U => k (⟨jl, ju, pl, pu⟩ :: R) L U) es L U k

/-- one pass from the state `st`, as `Pass.run` -/
def Pass.runF (N m : Nat) (es : List (Tm × Tm)) (p : Pass) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.blt 0 p.n) <| nd (Nat.ble p.n 16) <| nd (Nat.blt 0 m) <| nd (Nat.ble m 25) <| nd (Nat.ble es.length 256) <| nd (Nat.blt 0 p.rows.length) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 21267647932558653966460912964485513215 one) fun M =>
  fc (Nat.pow 2 (Nat.sub m 1)) fun h => fc (Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376) fun b =>
  fc (Nat.mul (Nat.mul h 295147905162172956672) one) fun cl => fc (Nat.mul (Nat.add (Nat.mul h 295147905196532695040) 68719476735) one) fun ch =>
  colsC m p.rows (List.range N) fun cs => edgesF H one M h (Nat.mul 2 h) cl ch b cs st p.n es 0 0 fun R L U =>
  fc (Nat.mul 1393796574908163946345982392040522594123776 (Nat.sub es.length 1)) fun c =>
  nd (all (upOk R L U b c st p.rows.length) p.ups) <| stC (p.ups.foldl upd st) k
def runsF (N m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) (l : List Pass) (st : List Iv) : Bool :=
  List.rec (motive := fun _ => List Iv → Bool) fin (fun p _ ih st => p.runF N m es st ih) l st

end Ps

/-- all passes from one start state, with natural numbers -/
def Frame.fast (F : Frame) (start : List Iv) (l : List Ps.Pass) (fin : List Iv → Bool) : Bool := subs F.big start && Ps.runsF F.N F.m F.es fin l start

end Tammes.Loc.K
