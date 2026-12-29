module
public import Lines.ForbidPat
public import Lines.GenEndK
public import Lines.SparseLK
public import Lines.PriceK
public import Lines.GenForbidK
public import Tammes.CertRowK

/-! # Small forbidden maps: the test of one row, Init only

A row `Row` proves that the pattern `p` does not occur in a triangulation with the degrees `ds` (pairs: degree, number of lines). `cls`: weight and price of every degree; `p0`, `z`: convexity and charge of
a side of a triangle outside the pattern; `tab`: the edges of the pattern, sorted by their keys, with their convexity and the charges of their two darts; `s`: weights of the vertices of the pattern (number `v`:
the labels `2 v` and `2 v + 1`); `m`: bounds of the triangles of the pattern; `path`, `star`: multipliers of the length inequalities. All sides are written once, for one of the two sheets. -/

@[expose] public noncomputable section
namespace Lines.Forbid
open Lines.Gen (anti distinct)
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (Bk)
set_option linter.unusedVariables false

/-- convexity of a side: constant, linear and quadratic coefficient -/
abbrev Poly := Int × Int × Int
abbrev Side := Int × Int × Int × Int
def mk (W : Int) (a : Poly) (b : Int) : Side := (W + a.1, a.2.1, a.2.2, b)

/-! ### One triangle: the maximum of the sum of three sides, by a block table -/
def dgt (x : Int) : Nat := Int.rec (motive := fun _ => Nat) (fun n => Nat.add n 524288) (fun n => Nat.succ n) x
def pack (a b c : Int) : Nat := Nat.add (dgt a) (Nat.add (Nat.mul 1048576 (dgt b)) (Nat.mul 1099511627776 (dgt c)))
def nab (f : Side) : Nat := Nat.add (Nat.add f.1.natAbs f.2.2.2.natAbs) (Nat.add f.2.1.natAbs f.2.2.1.natAbs)
def small (f : Side) : Bool := and2 (Nat.blt f.2.2.2.natAbs 16384) (and2 (Nat.blt f.2.2.1.natAbs 16384) (and2 (Nat.blt f.2.1.natAbs 16384) (Int.decLe 0 f.2.1).decide))
def fr : Tammes.CertK.Row.Fr := ⟨0, 20, 40, true, true, true, 0, 0, 0, 0⟩
def tileOK (L : List Bk) (f0 f1 f2 : Side) (m : Int) : Bool :=
  force (Nat.add (nab f0) (Nat.add (nab f1) (nab f2))) fun A => force (m + 17179869184).toNat fun M =>
  and2 (and2 (small f0) (and2 (small f1) (small f2))) (and2 (and2 (Int.decEq (Int.ofNat M) (m + 17179869184)).decide (and2 (Nat.ble A 65535) (Nat.ble 17179869184 (Nat.add M (Nat.mul 262144 A)))))
    (force (pack f0.1 f1.1 f2.1) fun W => force (pack f0.2.2.2 f1.2.2.2 f2.2.2.2) fun b => force (pack f0.2.1 f1.2.1 f2.2.1) fun n => force (pack f0.2.2.1 f1.2.2.1 f2.2.2.1) fun q =>
      force (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 A))) fun D => Tammes.CertK.Row.face ⟨0, W, b, n, q, 0, []⟩ fr D 12582912 12582912 12582912 L))

/-! ### Rows -/
/-- an edge: key, convexity, charges of the dart with an even first label and of the opposite one -/
structure Ed where
  (k : Nat) (p : Poly) (b b' : Int)
/-- a degree: degree, number of lines, weight, price -/
structure Cl where
  (d q : Nat) (w P : Int)
structure Row where
  (cls : List Cl) (p0 : Poly) (z : Int) (tab : List Ed) (s m : List Int) (path : List (Int × List Nat)) (star : List (Int × Nat))

/-- the dart `x → y` or its antipodal image `y' → x'`: the first line has the smaller number -/
def code (x y : Nat) : Nat := bif Nat.blt (Nat.div x 2) (Nat.div y 2) then Nat.add (Nat.mul 64 x) y else Nat.add (Nat.mul 64 (anti y)) (anti x)
def even (c : Nat) : Bool := Nat.beq (Nat.land c 64) 0
/-- the edge of a dart -/
def key (c : Nat) : Nat := bif even c then c else Nat.xor c 65
def find (r : Row) (k : Nat) : Ed := List.rec (motive := fun _ => Ed) ⟨k, r.p0, -r.z, -r.z⟩ (fun e _ ih => bif Nat.beq e.k k then e else ih) r.tab
def pol (r : Row) (c : Nat) : Poly := (find r (key c)).p
def chg (r : Row) (c : Nat) : Int := bif even c then (find r c).b else (find r (Nat.xor c 65)).b'
def wt (r : Row) (a : Nat) : Int := r.s.getD (Nat.div a 2) 0
/-- the side from `x` to `y` -/
def sd (r : Row) (x y : Nat) : Side := mk (wt r x + wt r y) (pol r (code x y)) (chg r (code x y))

def nonneg (a : Poly) : Bool := decide (0 ≤ a.1) && (decide (0 ≤ a.2.1) && decide (0 ≤ a.2.2))

/-- the triangles of the pattern -/
def known (L : List Bk) (r : Row) (F : List (Nat × Nat × Nat)) : Bool :=
  Nat.beq F.length r.m.length && (F.zip r.m).all fun q => tileOK L (sd r q.1.1 q.1.2.1) (sd r q.1.2.1 q.1.2.2) (sd r q.1.2.2 q.1.1) q.2

/-- three vertices of a triangle can have the degrees of `x`, `y`, `z` -/
def fits (x y z : Cl) : Bool :=
  let e := fun a b : Cl => bif Nat.beq a.d b.d then 1 else 0
  Nat.ble (1 + e x y + e x z) x.q && (Nat.ble (1 + e y x + e y z) y.q && Nat.ble (1 + e z x + e z y) z.q)
def side0 (p0 : Poly) (z : Int) (x y : Cl) : Side := mk (x.w + y.w) p0 (-z)
def miss3 (L : List Bk) (p0 : Poly) (z : Int) (x y : Cl) (l : List Cl) : Bool := l.all fun e => !fits x y e || tileOK L (side0 p0 z x y) (side0 p0 z y e) (side0 p0 z e x) (x.P + y.P + e.P)
def miss2 (L : List Bk) (p0 : Poly) (z : Int) (x : Cl) : List Cl → Bool
  | [] => true
  | y :: l => miss3 L p0 z x y (y :: l) && miss2 L p0 z x l
/-- the triangles outside the pattern: all triples of degrees -/
def miss (L : List Bk) (p0 : Poly) (z : Int) : List Cl → Bool
  | [] => true
  | x :: l => miss2 L p0 z x (x :: l) && miss L p0 z l

/-- the corners: `(x, y, u)` for the corner at `x` of the triangle `x y u` -/
def crns (F : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := F.flatMap fun f => [f, (f.2.1, f.2.2, f.1), (f.2.2, f.1, f.2.1)]
def codes (F : List (Nat × Nat × Nat)) : List Nat := (crns F).map fun c => code c.1 c.2.1
def mask (l : List Nat) : Nat := List.rec 0 (fun c _ ih => Nat.lor ih (Nat.shiftLeft 1 c)) l
/-- number of corners at the vertex `i` -/
def nc (F : List (Nat × Nat × Nat)) (i : Nat) : Nat := (crns F).countP fun c => Nat.beq (Nat.div c.1 2) i
/-- number of edges at the vertex `i` -/
def nb (r : Row) (i : Nat) : Nat := r.tab.countP fun e => Nat.beq (Nat.div e.k 128) i || Nat.beq (Nat.div (Nat.mod e.k 64) 2) i
/-- the known degree of the vertex `i`, 0 if it is not known -/
def dgr (D : List (Nat × Nat)) (i : Nat) : Nat := List.rec 0 (fun q _ ih => bif Nat.beq (Nat.div q.1 2) i then q.2 else ih) D
def ndg (D : List (Nat × Nat)) (d : Nat) : Nat := D.countP fun q => Nat.beq q.2 d

/-! ### The numbers: units `1 / (65536 · 10¹⁰)` -/
def scl : Int := 10000000000
def piL : Int := 4117748322795520
def piH : Int := 4117748322926592
def ends (a l h : Int) : Int := min (a * l) (a * h)
/-- `k` corners at a vertex of degree `d`: price and change of the weight -/
def corr (lo hi s : Int) (c : Cl) (k : Nat) : Int :=
  k * c.P * scl + ends (s - c.w) (max (k * lo * scl) (piL - ((c.d : Int) - k) * hi * scl)) (min (k * hi * scl) (piH - ((c.d : Int) - k) * lo * scl))
/-- the vertex `i` can have the degree of `c` -/
def may (p : Pat) (r : Row) (i : Nat) (c : Cl) : Bool :=
  bif Nat.beq (dgr p.degs i) 0 then Nat.ble (nb r i) c.d && Nat.blt (ndg p.degs c.d) c.q else Nat.beq (dgr p.degs i) c.d
def low (lo hi : Int) (p : Pat) (r : Row) (i : Nat) : Int :=
  r.cls.foldr (fun c ih => bif may p r i c then min (corr lo hi (r.s.getD i 0) c (nc p.faces i)) ih else ih) (10 ^ 60)
def base (l : List Cl) : Int := (l.map fun c => (c.q : Int) * (ends c.w piL piH - c.d * c.P * scl)).sum
def isum (f : Nat → Int) (n : Nat) : Int := Nat.rec 0 (fun i ih => ih + f i) n

/-! ### The length inequalities -/
def steps : Nat → List Nat → List Nat
  | _, [] => []
  | a, b :: l => key (code a b) :: steps b l
/-- the edges of the star of `i`: the rim for a degree of at most 5, else the spokes -/
def star (F : List (Nat × Nat × Nat)) (i d : Nat) : List Nat :=
  ((crns F).filter fun c => Nat.beq (Nat.div c.1 2) i).map fun c =>
    bif Nat.ble d 5 then key (code c.2.1 c.2.2) else bif Nat.beq (Nat.land c.1 1) 0 then key (code c.2.2 c.1) else key (code c.1 c.2.1)
def loads (p : Pat) (r : Row) : List (Nat × Int) :=
  (r.path.flatMap fun q => (steps (q.2.headD 0) q.2.tail).map fun k => (k, q.1)) ++ r.star.flatMap fun q => (star p.faces q.2 (dgr p.degs q.2)).map fun k => (k, q.1)
def load (l : List (Nat × Int)) (k : Nat) : Int := List.rec 0 (fun e _ ih => bif Nat.beq e.1 k then e.2 + ih else ih) l
/-- the multipliers are at most the charges -/
def bal (r : Row) (M : Nat) (l : List (Nat × Int)) : Bool :=
  r.tab.all fun e => (Nat.testBit M e.k || Nat.testBit M (Nat.xor e.k 65)) &&
    decide (load l e.k ≤ (bif Nat.testBit M e.k then e.b + r.z else 0) + (bif Nat.testBit M (Nat.xor e.k 65) then e.b' + r.z else 0))
def pathOK (pr : Rows.Sparse.Prices) (q : Int × List Nat) : Bool :=
  q.2.all (Nat.blt · 64) && decide (0 ≤ q.1) && (Nat.ble 3 q.2.length && (Nat.beq (q.2.tail.getLastD (q.2.headD 0)) (anti (q.2.headD 0)) && Nat.blt 0 (pr.path q.2.tail.length)))
def starOK (pr : Rows.Sparse.Prices) (p : Pat) (q : Int × Nat) : Bool :=
  decide (0 ≤ q.1) && (Nat.ble 1 (dgr p.degs q.2) && Nat.beq (nc p.faces q.2) (dgr p.degs q.2) && Nat.blt 0 (pr.star (dgr p.degs q.2)))
def gain (pr : Rows.Sparse.Prices) (p : Pat) (r : Row) : Int := (r.path.map fun q => q.1 * (pr.path q.2.tail.length : Int)).sum + (r.star.map fun q => q.1 * (pr.star (dgr p.degs q.2) : Int)).sum

/-- the keys of the edges are even and grow -/
def grow : Nat → List Ed → Bool
  | _, [] => true
  | a, e :: l => Nat.blt a e.k && (even e.k && grow e.k l)
/-- every convexity different from `p0` belongs to an edge with two triangles -/
def conv (r : Row) (M : Nat) : Bool := r.tab.all fun e => nonneg e.p && (decide (e.p = r.p0) || (Nat.testBit M e.k && Nat.testBit M (Nat.xor e.k 65)))

/-- all tests that need no table: `n` vertices with the numbers `0 … n - 1` -/
def shape (pr : Rows.Sparse.Prices) (ds : List (Nat × Nat)) (p : Pat) (r : Row) : Bool :=
  let n := r.s.length
  decide (r.cls.map (fun c => (c.d, c.q)) = ds) && ((crns p.faces).all (fun c => Nat.blt c.1 64 && (Nat.blt (Nat.div c.1 2) n && !Nat.beq (Nat.div c.1 2) (Nat.div c.2.1 2))) &&
  (((List.range n).all fun i => Nat.ble 1 (nc p.faces i)) && (p.degs.all (fun q => Nat.ble 1 q.2 && Nat.ble 1 (nc p.faces (Nat.div q.1 2))) && (distinct 0 (p.degs.map fun q => Nat.div q.1 2) &&
  (distinct 0 (codes p.faces) && (decide (0 ≤ r.z) && (nonneg r.p0 && (grow 0 r.tab && (r.path.all (pathOK pr) && r.star.all (starOK pr p)))))))))) &&
  force (mask (codes p.faces)) fun M => conv r M && ((loads p r).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) && bal r M (loads p r))

def total (pr : Rows.Sparse.Prices) (lo hi : Int) (p : Pat) (r : Row) : Int :=
  base r.cls + isum (fun i => low lo hi p r i) r.s.length + (gain pr p r - 2 * r.z * pr.budget) * 655360000 - r.m.sum * scl

/-- **The test of a row**, without the triangles outside the pattern -/
def rowOK (L : List Bk) (pr : Rows.Sparse.Prices) (lo hi : Int) (ds : List (Nat × Nat)) (p : Pat) (r : Row) : Bool :=
  shape pr ds p r && (decide (0 < total pr lo hi p r) && known L r p.faces)

/-! ### Packed rows -/
/-- the numbers that many rows share: weights and prices of the degrees, convexity and charge outside the pattern -/
structure Com where
  (w P : List Int) (p0 : Poly) (z : Int)
def clsOf (ds : List (Nat × Nat)) (e : Com) : List Cl := (ds.zip (e.w.zip e.P)).map fun q => ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
def comOK (L : List Bk) (ds : List (Nat × Nat)) (e : Com) : Bool := miss L e.p0 e.z (clsOf ds e)
/-- a number with sign, `x + 2 ^ (b - 1)` in `b` bits -/
def sint (b x : Nat) : Int := Int.sub (Int.ofNat (Nat.land x (Nat.sub (Nat.pow 2 b) 1))) (Int.ofNat (Nat.pow 2 (Nat.pred b)))
def uint (b x : Nat) : Nat := Nat.land x (Nat.sub (Nat.pow 2 b) 1)
/-- `k` items of `b` bits -/
def items {α : Type} (b : Nat) (f : Nat → α) (k : Nat) : Nat → List α :=
  Nat.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun _ ih W => f (uint b W) :: force (Nat.shiftRight W b) ih) k
/-- an edge: key (12), three coefficients (14 each), two charges (16 each) -/
def edK (W : Nat) : Ed := ⟨uint 12 W, (Int.ofNat (uint 14 (Nat.shiftRight W 12)), Int.ofNat (uint 14 (Nat.shiftRight W 26)), Int.ofNat (uint 14 (Nat.shiftRight W 40))), sint 16 (Nat.shiftRight W 54), sint 16 (Nat.shiftRight W 70)⟩
/-- a path: multiplier (16), length (4), labels (6 each) -/
def paK (W : Nat) : Int × List Nat := (Int.ofNat (uint 16 W), items 6 (fun x => x) (uint 4 (Nat.shiftRight W 16)) (Nat.shiftRight W 20))
def stK (W : Nat) : Int × Nat := (Int.ofNat (uint 16 W), Nat.shiftRight W 16)
/-- a row: number of the shared numbers and numbers of the triangles, vertices, edges, paths, stars (8 bits each); bounds of the triangles (40), weights of the vertices (16), edges (86), paths (56), stars (24) -/
def rowK (ds : List (Nat × Nat)) (es : List Com) (W : Nat) : Row :=
  let e := es.getD (uint 8 W) ⟨[], [], (0, 0, 0), 0⟩
  let k := fun i => uint 8 (Nat.shiftRight W (Nat.mul 8 i))
  let a1 := Nat.add 48 (Nat.mul 40 (k 1))
  let a2 := Nat.add a1 (Nat.mul 16 (k 2))
  let a3 := Nat.add a2 (Nat.mul 86 (k 3))
  let a4 := Nat.add a3 (Nat.mul 56 (k 4))
  ⟨clsOf ds e, e.p0, e.z, items 86 edK (k 3) (Nat.shiftRight W a2), items 16 (sint 16) (k 2) (Nat.shiftRight W a1), items 40 (sint 40) (k 1) (Nat.shiftRight W 48),
    items 56 paK (k 4) (Nat.shiftRight W a3), items 24 stK (k 5) (Nat.shiftRight W a4)⟩
/-- the rows `Ws` prove the small maps `j, j + 1, …` of the table `PT` -/
def rowsOK (L : List Bk) (pr : Rows.Sparse.Prices) (lo hi : Int) (ds : List (Nat × Nat)) (es : List Com) (PT : Nat) (j : Nat) (Ws : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun W _ ih j => rowOK L pr lo hi ds (patAt PT j) (rowK ds es W) && ih (Nat.succ j)) Ws j
/-- degrees and numbers of a class -/
def dsOf (c dg q : Nat) : List (Nat × Nat) := (List.range c).map fun i => (Lines.Price.dgr dg i, Lines.Price.cnt q i)
def dsOK (c dg : Nat) : Bool := distinct 0 ((List.range c).map fun i => Lines.Price.dgr dg i)

end Lines.Forbid
