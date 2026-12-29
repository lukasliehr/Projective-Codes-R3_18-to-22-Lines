import Tammes.LocHoleK

/-! # A larger neighbourhood by contraction steps: checker (Init only)

A state gives for every edge an interval for the change `δ` of its product (unit `1 / sc`). One weight row gives a linear relation `Σ J δ = 0`; the ranges of the `J`
on the present state give new bounds for all `δ` at once. `cut`: two cases for one edge. At a leaf the state is inside the neighbourhood of the final certificate, or
empty. -/

namespace Tammes.Loc.K

/-- the edge has the change `s δ` with `t0 / n ≤ s ≤ t1 / n` -/
def mvt (x d : Iv) (t0 t1 n : Nat) : Iv := ⟨x.lo + mn (t0 * d.lo) (t1 * d.lo) / n, x.hi - (-(mx (t0 * d.hi) (t1 * d.hi))) / n⟩
/-- the edge `ku` on piece `j + 1` of the part `k` of the path -/
def mvs (k ku : Bool) (x d : Iv) (j n : Nat) : Iv := match k, ku with
  | true, true => mvt x d j (j + 1) n
  | false, false => mvt x d j (j + 1) n
  | true, false => ⟨x.lo + d.lo, x.hi + d.hi⟩
  | false, true => x

/-- a corner (its fields `dx dy dz` are the start state) with the numbers of its three edges -/
structure Tm where
  k : Cor
  ix : Nat
  iy : Nat
  iz : Nat

def cellT (t : Tm) (st : List Iv) (j n : Nat) : Cell :=
  mkCell t.k.a t.k.b t.k.c (mvs t.k.kx t.k.kx t.k.x (st.getD t.ix ⟨0, 0⟩) j n) (mvs t.k.kx t.k.ky t.k.y (st.getD t.iy ⟨0, 0⟩) j n)
    (mvs t.k.kx t.k.kz t.k.z (st.getD t.iz ⟨0, 0⟩) j n)
def cellTOk (t : Tm) (st : List Iv) (j n : Nat) : Bool :=
  boxOk (mvs t.k.kx t.k.kx t.k.x (st.getD t.ix ⟨0, 0⟩) j n) (mvs t.k.kx t.k.ky t.k.y (st.getD t.iy ⟨0, 0⟩) j n)
    (mvs t.k.kx t.k.kz t.k.z (st.getD t.iz ⟨0, 0⟩) j n) (cellT t st j n).sl (cellT t st j n).sh
def rowT (m W : Nat) (c : Cell) : Iv := ⟨flo c (wt m W c.a) (wt m W c.b) (wt m W c.c), fhi c (wt m W c.a) (wt m W c.b) (wt m W c.c)⟩
/-- the coefficient of an edge on the pieces `j, ..., 1` -/
def coef (m W : Nat) (st : List Iv) (e : Tm × Tm) (n : Nat) : Nat → Iv
  | 0 => ⟨0, 0⟩
  | j + 1 => iadd (iadd (rowT m W (cellT e.1 st j n)) (rowT m W (cellT e.2 st j n))) (coef m W st e n j)
def coefOk (st : List Iv) (e : Tm × Tm) (n : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => cellTOk e.1 st j n && cellTOk e.2 st j n && coefOk st e n j

/-- all coefficients, with the present interval of the edge -/
def coefs (m W n : Nat) (st : List Iv) (es : List (Tm × Tm)) : List (Iv × Iv) := es.map fun e => (coef m W st e n n, st.getD e.1.ix ⟨0, 0⟩)
def total2 : List (Iv × Iv) → Iv
  | [] => ⟨0, 0⟩
  | p :: l => iadd (imul p.1 p.2) (total2 l)
/-- the interval `d` of an edge can be replaced by `d'`; `S`: sum of all products -/
def shrink (S J d d' : Iv) : Bool :=
  let R := imul J d; let lo := S.lo - R.lo; let hi := S.hi - R.hi
  let A := imul J ⟨d'.hi, d.hi⟩; let B := imul J ⟨d.lo, d'.lo⟩
  (le d.hi d'.hi || lt 0 (A.lo + lo) || lt (A.hi + hi) 0) && (le d'.lo d.lo || lt 0 (B.lo + lo) || lt (B.hi + hi) 0)
def shrinks (S : Iv) : List (Iv × Iv) → List Iv → Bool
  | [], [] => true
  | p :: l, d :: st => shrink S p.1 p.2 d && shrinks S l st
  | _, _ => false

inductive Tree where
  | done : Tree
  | none (i : Nat) : Tree
  | row (W n : Nat) (st : List Iv) (t : Tree) : Tree
  | cut (i : Nat) (s : Int) (t1 t2 : Tree) : Tree

def setHi : List Iv → Nat → Int → List Iv
  | [], _, _ => []
  | d :: l, 0, s => ⟨d.lo, s⟩ :: l
  | d :: l, i + 1, s => d :: setHi l i s
def setLo : List Iv → Nat → Int → List Iv
  | [], _, _ => []
  | d :: l, 0, s => ⟨s, d.hi⟩ :: l
  | d :: l, i + 1, s => d :: setLo l i s

def Tree.ok (m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) : Tree → List Iv → Bool
  | .done, st => fin st
  | .none i, st => lt (st.getD i ⟨0, 0⟩).hi (st.getD i ⟨0, 0⟩).lo
  | .row W n st' t, st => Nat.blt 0 n && all (fun e => coefOk st e n n) es && (let L := coefs m W n st es; shrinks (total2 L) L st') && Tree.ok m es fin t st'
  | .cut i s t1 t2, st => Tree.ok m es fin t1 (setHi st i s) && Tree.ok m es fin t2 (setLo st i s)

/-- the larger neighbourhood `p / q`, the templates of the edges, start state, tree; `m`: bits of a weight -/
structure Grow where
  p : Nat
  q : Nat
  m : Nat
  es : List (Tm × Tm)
  start : List Iv
  tree : Tree

namespace Inst
variable (D : Inst)

def tmOk (H : Grow) (t : Tm) : Bool :=
  let side := fun (i j : Nat) (x d : Iv) (k : Bool) (n : Nat) => has i j [D.E.getD n (0, 0)] && Nat.blt n D.E.length && (k == has i j D.C) && nearOk D.T i j x &&
    shiftOk H.p H.q k d && le (H.start.getD n ⟨0, 0⟩).lo d.lo && le d.hi (H.start.getD n ⟨0, 0⟩).hi
  side t.k.b t.k.c t.k.x t.k.dx t.k.kx t.ix && side t.k.a t.k.b t.k.y t.k.dy t.k.ky t.iy && side t.k.a t.k.c t.k.z t.k.dz t.k.kz t.iz && cornerOk t.k &&
    (wideOk t.k || D.loose.elem (t.k.a, t.k.b, t.k.c))
def finOk : List (Nat × Nat) → List Iv → Bool
  | [], [] => true
  | e :: E, d :: st => D.fits e.1 e.2 d && finOk E st
  | _, _ => false
/-- corners and combinatorics of the larger neighbourhood -/
def growOk1 (H : Grow) : Bool :=
  Nat.blt 0 H.q && all (fun e => D.tmOk H e.1 && D.tmOk H e.2 && Nat.beq e.2.k.b e.1.k.c && Nat.beq e.2.k.c e.1.k.b) H.es
    && (H.es.flatMap fun e => [(e.1.k.a, e.1.k.b, e.1.k.c), (e.2.k.a, e.2.k.b, e.2.k.c)]).isPerm (D.M.flatMap rot)
    && decide (H.es.map (fun e => e.1.ix) = List.range D.E.length) && Nat.beq H.start.length D.E.length
def growOk2 (H : Grow) : Bool := H.tree.ok H.m H.es (D.finOk D.E) H.start
end Inst

end Tammes.Loc.K
