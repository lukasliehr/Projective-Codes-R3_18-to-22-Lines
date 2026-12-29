/-! # Local uniqueness, part 4: the checker (Init only)

`x, y, z` are inner products of a corner `a` of a face `a b c`: `⟪b,c⟫, ⟪a,b⟫, ⟪a,c⟫`. Unit `1 / sc`. The first derivative of the weighted angle sum with respect to
`x` is `(wb * α + wc * β - wa) / √D`, `α = (y - x z)/(1 - x²)`, `β = (z - x y)/(1 - x²)`. Its range on a box: twelve control points for `(α, β)`, eight for `D`. -/

namespace Tammes.Loc.K

def sc : Int := 4294967296

def le (a b : Int) : Bool := match b - a with | .ofNat _ => true | .negSucc _ => false
def lt (a b : Int) : Bool := le (a + 1) b
def mn (a b : Int) : Int := match le a b with | true => a | false => b
def mx (a b : Int) : Int := match le a b with | true => b | false => a

structure Iv where
  lo : Int
  hi : Int

/-- a corner `a` of the face `a b c`: products at the reference, their possible changes, contacts -/
structure Cor where
  a : Nat
  b : Nat
  c : Nat
  x : Iv
  y : Iv
  z : Iv
  dx : Iv
  dy : Iv
  dz : Iv
  kx : Bool
  ky : Bool
  kz : Bool

/-- an edge with its two corners; `own`: the row in which it is the leading entry (0 for all contacts) -/
structure Edge where
  own : Nat
  c1 : Cor
  c2 : Cor

/-! ## the box of a corner on piece `j` (from 1 to `n`) of its path -/

def time (k ku : Bool) (j n : Nat) : Nat := match k, ku with
  | true, true => j
  | false, false => j
  | true, false => n
  | false, true => 0

def mv (x d : Iv) (t n : Nat) : Iv := ⟨x.lo + (t * d.lo) / n, x.hi - (-(t * d.hi)) / n⟩

/-! ## the determinant and its inverse square root -/

def dval (x y z : Int) : Int := sc * sc * sc + 2 * (x * y * z) - sc * (x * x + y * y + z * z)
def dlo (x y z : Iv) : Int :=
  mn (mn (mn (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mn (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mn (mn (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mn (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))
def sqw (x : Iv) : Int := (x.hi - x.lo) * (x.hi - x.lo)
/-- four times an upper bound -/
def dhi (x y z : Iv) : Int :=
  4 * mx (mx (mx (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mx (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mx (mx (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mx (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))
    + sc * (sqw x + sqw y + sqw z)
def sc5 : Int := sc * sc * sc * sc * sc
def newton (d : Int) : Nat → Int → Int
  | 0, r => r
  | n + 1, r => newton d n ((r + sc5 / (d * r)) / 2)
def shi (d : Int) : Int := newton d 7 (2 * sc) + 2
def slo (d4 : Int) : Int := newton (d4 / 4) 7 (2 * sc) - 2

/-! ## the control points -/

def pt (u v y z : Int) : Int × Int := ((2 * (sc * y) - (u + v) * z) * sc / (2 * (sc * sc - u * v)), (2 * (sc * z) - (u + v) * y) * sc / (2 * (sc * sc - u * v)))
def pts4 (u v : Int) (y z : Iv) (l : List (Int × Int)) : List (Int × Int) :=
  pt u v y.lo z.lo :: pt u v y.lo z.hi :: pt u v y.hi z.lo :: pt u v y.hi z.hi :: l
def pts (x y z : Iv) : List (Int × Int) := pts4 x.lo x.lo y z (pts4 x.lo x.hi y z (pts4 x.hi x.hi y z []))

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  p : List (Int × Int)
  sl : Int
  sh : Int

def inside (x : Iv) : Bool := lt (-sc) x.lo && le x.lo x.hi && lt x.hi sc

/-- the range is admissible and the two bounds of `1/√D` are right -/
def boxOk (x y z : Iv) (sl sh : Int) : Bool :=
  inside x && inside y && inside z && lt 0 (dlo x y z) && lt 0 sh && le sc5 (sh * sh * dlo x y z) && le 0 sl && le (sl * sl * dhi x y z) (4 * sc5)

def mkCell (a b c : Nat) (x y z : Iv) : Cell := ⟨a, b, c, pts x y z, slo (dhi x y z), shi (dlo x y z)⟩

def bx (k : Cor) (j n : Nat) : Iv := mv k.x k.dx (time k.kx k.kx j n) n
def by' (k : Cor) (j n : Nat) : Iv := mv k.y k.dy (time k.kx k.ky j n) n
def bz (k : Cor) (j n : Nat) : Iv := mv k.z k.dz (time k.kx k.kz j n) n
def cell (k : Cor) (j n : Nat) : Cell := mkCell k.a k.b k.c (bx k j n) (by' k j n) (bz k j n)
def cellOk (k : Cor) (j n : Nat) : Bool := boxOk (bx k j n) (by' k j n) (bz k j n) (cell k j n).sl (cell k j n).sh

/-! ## a row on a cell -/

def big : Int := 1000000000000000000000000
def lin (wb wc : Int) (p : Int × Int) : Int := wb * p.1 + wc * p.2
def least (wb wc : Int) : List (Int × Int) → Int
  | [] => big
  | p :: l => mn (lin wb wc p) (least wb wc l)
def most (wb wc : Int) : List (Int × Int) → Int
  | [] => -big
  | p :: l => mx (lin wb wc p) (most wb wc l)
def ab (a : Int) : Int := mx a (-a)
def scaleLo (g sl sh : Int) : Int := match le 0 g with | true => g * sl | false => g * sh
def scaleHi (g sl sh : Int) : Int := match le 0 g with | true => g * sh | false => g * sl
def flo (c : Cell) (wa wb wc : Int) : Int := scaleLo (least wb wc c.p - (ab wb + ab wc) - wa * sc) c.sl c.sh
def fhi (c : Cell) (wa wb wc : Int) : Int := scaleHi (most wb wc c.p + (ab wb + ab wc) - wa * sc) c.sl c.sh

/-- the weight of vertex `v` in a row, `m` bits in two's complement -/
def wt (m W v : Nat) : Int := match Nat.ble (2 ^ (m - 1)) ((W >>> (m * v)) % 2 ^ m) with
  | true => ((W >>> (m * v)) % 2 ^ m : Nat) - (2 ^ m : Nat)
  | false => ((W >>> (m * v)) % 2 ^ m : Nat)

def sumLo (m W : Nat) : List Cell → Int
  | [] => 0
  | c :: l => flo c (wt m W c.a) (wt m W c.b) (wt m W c.c) + sumLo m W l
def sumHi (m W : Nat) : List Cell → Int
  | [] => 0
  | c :: l => fhi c (wt m W c.a) (wt m W c.b) (wt m W c.c) + sumHi m W l

/-! ## an edge: the leading entry is larger than the sum of the others -/

def part (m W : Nat) (l : List Cell) (own r : Nat) : Int := match Nat.beq own r with
  | true => sumLo m W l
  | false => -mx (-sumLo m W l) (sumHi m W l)
def total (m : Nat) (l : List Cell) (own : Nat) : Nat → List Nat → Int
  | _, [] => 0
  | r, W :: Ws => part m W l own r + total m l own (r + 1) Ws

/-- the cells of an edge on the pieces `j, j-1, ..., 1` -/
def cells (e : Edge) (n : Nat) : Nat → List Cell
  | 0 => []
  | j + 1 => cell e.c1 (j + 1) n :: cell e.c2 (j + 1) n :: cells e n j
def cellsOk (e : Edge) (n : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => cellOk e.c1 (j + 1) n && cellOk e.c2 (j + 1) n && cellsOk e n j

def edgeOk (m n : Nat) (Ws : List Nat) (e : Edge) : Bool := cellsOk e n n && lt 0 (total m (cells e n n) e.own 0 Ws)

/-! ## the angle sums: every angle is below 120 degrees on the whole box, except a few that are listed -/

def far (x : Iv) : Int := mx (-x.lo) x.hi
def full (x d : Iv) : Iv := ⟨x.lo + d.lo, x.hi + d.hi⟩
def wide (x y z : Iv) : Bool := match le (far y * far z) (sc * x.lo) with
  | true => true
  | false => lt (4 * ((far y * far z - sc * x.lo) * (far y * far z - sc * x.lo))) ((sc * sc - far y * far y) * (sc * sc - far z * far z))
def zero (d : Iv) : Bool := le d.lo 0 && le 0 d.hi
def cornerOk (k : Cor) : Bool :=
  zero k.dx && zero k.dy && zero k.dz && inside (full k.x k.dx) && inside (full k.y k.dy) && inside (full k.z k.dz)
    && lt 0 (dlo (full k.x k.dx) (full k.y k.dy) (full k.z k.dz))
def wideOk (k : Cor) : Bool := wide (full k.x k.dx) (full k.y k.dy) (full k.z k.dz)

/-! ## combinatorics -/

/-- the leading rows: 0 for contacts, then 1, 2, 3, ... -/
def ownOk : Nat → List Edge → Bool
  | _, [] => true
  | k, e :: l => match e.c1.kx with
    | true => Nat.beq e.own 0 && ownOk k l
    | false => Nat.beq e.own (k + 1) && ownOk (k + 1) l

def same (a b : Iv) : Bool := le a.lo b.lo && le b.lo a.lo && le a.hi b.hi && le b.hi a.hi
def twin (e : Edge) : Bool := Nat.beq e.c2.b e.c1.c && Nat.beq e.c2.c e.c1.b && (e.c1.kx == e.c2.kx)

def all {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && all p l

end Tammes.Loc.K
