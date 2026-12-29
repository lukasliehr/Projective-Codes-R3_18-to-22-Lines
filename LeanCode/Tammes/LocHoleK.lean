import Tammes.LocInst

/-! # Holes in the triangulation: checker (Init only)

For 20 points the hull of the points without the two free ones has 6 edges (diagonals of two hexagons) that are not edges of the hull of all points. Their
inner products are determined by the angles of the known faces at a vertex of the rim. A step adds the last face `v p q` around the vertex `v`;
`l`: the neighbours of `v` from `q` to `p`. Unit `1 / sc`. -/

namespace Tammes.Loc.K

def imul (a b : Iv) : Iv :=
  ⟨mn (mn (a.lo * b.lo) (a.lo * b.hi)) (mn (a.hi * b.lo) (a.hi * b.hi)), mx (mx (a.lo * b.lo) (a.lo * b.hi)) (mx (a.hi * b.lo) (a.hi * b.hi))⟩
def iadd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- the range of a derivative -/
def slope (x y z : Iv) (wa wb wc : Int) : Iv := let c := mkCell 0 0 0 x y z; ⟨flo c wa wb wc, fhi c wa wb wc⟩
def slopeOk (x y z : Iv) : Bool := let c := mkCell 0 0 0 x y z; boxOk x y z c.sl c.sh

/-- the change of the angle at `a`, unit `1 / sc³` -/
def turn (k : Cor) : Iv :=
  let x := full k.x k.dx; let y := full k.y k.dy; let z := full k.z k.dz
  iadd (imul (slope x y z 1 0 0) k.dx) (iadd (imul (slope y z x 0 1 0) k.dy) (imul (slope z x y 0 0 1) k.dz))
def turnOk (k : Cor) : Bool :=
  let x := full k.x k.dx; let y := full k.y k.dy; let z := full k.z k.dz
  cornerOk k && slopeOk x y z && slopeOk y z x && slopeOk z x y
def turns : List Cor → Iv
  | [] => ⟨0, 0⟩
  | k :: l => iadd (turn k) (turns l)

/-- `k`: the closing corner `v p q`; `l`: the neighbours between `q` and `p`; `ks`: the corners of the known faces at `v`; `ear`: the edge `p q` is new;
`r1, r2`: bounds of the determinant of the reference; `o1, o2`: bounds of the change of the length factor -/
structure Step where
  k : Cor
  l : List Nat
  ks : List Cor
  ear : Bool
  r1 : Int
  r2 : Int
  o1 : Int
  o2 : Int

/-- bounds in the unit `1 / sc` -/
def down (t : Iv) : Iv := ⟨t.lo / (sc * sc), -(-t.hi / (sc * sc))⟩

def sq (a : Int) : Int := sc * sc - a * a

namespace Step
variable (s : Step)
def e : Iv := down (turns s.ks)
/-- the largest turn and a lower bound of its cosine -/
def m : Int := mx (-s.e.lo) s.e.hi
def c0 : Int := sc + (-(s.m * s.m)) / (2 * sc)
/-- `x - y z` of the reference, unit `1 / sc²` -/
def q : Iv := let w := imul s.k.y s.k.z; ⟨s.k.x.lo * sc - w.hi, s.k.x.hi * sc - w.lo⟩
def detOk : Bool := le 0 s.r1 && le (s.r1 * s.r1 * sc) (dlo s.k.x s.k.y s.k.z) && le 0 s.r2 && le (dhi s.k.x s.k.y s.k.z) (4 * (s.r2 * s.r2 * sc))
/-- the new face has the right orientation -/
def signOk : Bool :=
  let y := full s.k.y s.k.dy; let z := full s.k.z s.k.dz
  zero s.k.dy && zero s.k.dz && inside y && inside z && inside s.k.y && inside s.k.z && le 0 s.m && lt 0 s.c0 && lt (mx (-s.q.lo) s.q.hi * s.m) (s.r1 * s.c0 * sc)
def lenOk : Bool :=
  let y := full s.k.y s.k.dy; let z := full s.k.z s.k.dz
  lt 0 s.k.y.lo && lt 0 s.k.z.lo && lt 0 y.lo && lt 0 z.lo && lt 0 s.o1 && lt 0 s.o2 &&
  le (s.o1 * s.o1 * (sq s.k.y.lo * sq s.k.z.lo)) (sc * sc * (sq y.hi * sq z.hi)) && le (sc * sc * (sq y.lo * sq z.lo)) (s.o2 * s.o2 * (sq s.k.y.hi * sq s.k.z.hi))
/-- the change of `x - y z` with length factor 1, unit `1 / sc³` -/
def w : Iv := ⟨mn (s.q.lo * sc) (s.q.lo * s.c0) + s.r2 * mn s.e.lo 0 * sc, mx (s.q.hi * sc) (s.q.hi * s.c0) + s.r2 * mx s.e.hi 0 * sc⟩
/-- the change of the new edge lies in `k.dx` -/
def edgeOk : Bool :=
  let v := imul (full s.k.y s.k.dy) (full s.k.z s.k.dz); let t := imul ⟨s.o1, s.o2⟩ s.w
  le ((s.k.x.hi + s.k.dx.lo) * (sc * sc * sc)) (v.lo * (sc * sc) + t.lo) && le (v.hi * (sc * sc) + t.hi) ((s.k.x.lo + s.k.dx.hi) * (sc * sc * sc))
def ok : Bool := all turnOk s.ks && s.detOk && s.signOk && match s.ear with | true => s.lenOk && s.edgeOk | false => true
end Step

/-- all steps: `A`: edges known so far, `F`: rotated faces known so far -/
structure Holes where
  E0 : List (Nat × Nat)
  M0 : List N3
  steps : List Step

namespace Inst
variable (D : Inst)

def chainOk (A : List (Nat × Nat)) (F : List N3) (k : Cor) : Bool :=
  D.sideA A k.b k.c k.x k.dx k.kx && D.sideA A k.a k.b k.y k.dy k.ky && D.sideA A k.a k.c k.z k.dz k.kz && F.elem (k.a, k.b, k.c)
/-- the box of a new edge is inside its size -/
def fits (i j : Nat) (d : Iv) : Bool :=
  le (-(D.size i j * e12 - 61 * D.q) * sc) (d.lo * (D.q * e12)) && le (d.hi * (D.q * e12)) ((D.size i j * e12 - 61 * D.q) * sc)
def stepOk (A : List (Nat × Nat)) (F : List N3) (s : Step) : Bool :=
  all (D.chainOk A F) s.ks && nearOk D.T s.k.b s.k.c s.k.x && D.sideA A s.k.a s.k.b s.k.y s.k.dy s.k.ky && D.sideA A s.k.a s.k.c s.k.z s.k.dz s.k.kz &&
    decide (s.ks.map (fun k => (k.a, k.b, k.c)) = (arc s.k.b s.k.c s.l).map fun g => (s.k.a, g)) && lt gap (dt D.T s.k.a s.k.b s.k.c) && s.ok &&
    match s.ear with | true => D.fits s.k.b s.k.c s.k.dx | false => true
def addE (A : List (Nat × Nat)) (s : Step) : List (Nat × Nat) := match s.ear with | true => (s.k.b, s.k.c) :: A | false => A
def addF (F : List N3) (s : Step) : List N3 := rot (s.k.a, s.k.b, s.k.c) ++ F
def run : List (Nat × Nat) → List N3 → List Step → Bool
  | A, F, [] => all (fun e => has e.1 e.2 A) D.E && all (fun f => F.elem f) D.M
  | A, F, s :: l => D.stepOk A F s && run (addE A s) (addF F s) l
def holesOk (H : Holes) : Bool := all (fun f => lt gap (dt D.T f.1 f.2.1 f.2.2)) H.M0 && D.run H.E0 (H.M0.flatMap rot) H.steps
end Inst

end Tammes.Loc.K
