import Tammes.LocTreeK

/-! # Contraction steps in any box around any centre: checker (Init only)

`Frame`: a centre (table `T`, unit `10⁻¹²`), a triangulation, one large box `big` of changes on which all corners are admissible. For every box of a chain (fields in
units of `1 / 1024`, `Tammes/CertBoxK.lean`) and every relabelling there is a start state and a tree. -/

namespace Tammes.Loc.K

/-- `N` points, weights of `m` bits; table, edges, edges on the second part of the path, faces; closed chains of neighbours; corners that may be wide; templates of the
edges, the large box -/
structure Frame where
  N : Nat
  m : Nat
  T : List (List Int)
  E : List (Nat × Nat)
  C : List (Nat × Nat)
  M : List N3
  chains : List (Nat × Nat × List Nat)
  loose : List N3
  es : List (Tm × Tm)
  big : List Iv

/-- `a` contains `b` -/
def sub (a b : Iv) : Bool := le a.lo b.lo && le b.hi a.hi
def subs : List Iv → List Iv → Bool
  | [], [] => true
  | a :: l, b :: k => sub a b && subs l k
  | _, _ => false

namespace Frame
variable (F : Frame)

def side (i j n : Nat) (x d : Iv) (k : Bool) : Bool :=
  has i j [F.E.getD n (0, 0)] && Nat.blt n F.E.length && (k == has i j F.C) && nearOk F.T i j x && sub d (F.big.getD n ⟨0, 0⟩)
def tmOk (t : Tm) : Bool :=
  F.side t.k.b t.k.c t.ix t.k.x t.k.dx t.k.kx && F.side t.k.a t.k.b t.iy t.k.y t.k.dy t.k.ky && F.side t.k.a t.k.c t.iz t.k.z t.k.dz t.k.kz && cornerOk t.k &&
    (wideOk t.k || F.loose.elem (t.k.a, t.k.b, t.k.c))
/-- the frame: independent of the boxes -/
def ok : Bool :=
  all (fun e => F.tmOk e.1 && F.tmOk e.2 && Nat.beq e.2.k.b e.1.k.c && Nat.beq e.2.k.c e.1.k.b) F.es
    && (F.es.flatMap fun e => [(e.1.k.a, e.1.k.b, e.1.k.c), (e.2.k.a, e.2.k.b, e.2.k.c)]).isPerm (F.M.flatMap Inst.rot)
    && (F.chains.flatMap fun c => (Inst.arc c.2.1 c.2.1 c.2.2).map fun p => (c.1, p)).isPerm (F.M.flatMap Inst.rot)
    && all (fun c => Nat.ble (2 * (c.2.2.length + 1) + ((Inst.arc c.2.1 c.2.1 c.2.2).filter fun p => F.loose.elem (c.1, p)).length) 12) F.chains
    && all (fun f => lt gap (dt F.T f.1 f.2.1 f.2.2)) F.M
    && decide (F.es.map (fun e => e.1.ix) = List.range F.E.length) && Nat.beq F.big.length F.E.length
/-- one start state with its tree -/
def run (start : List Iv) (t : Tree) (fin : List Iv → Bool) : Bool := subs F.big start && t.ok F.m F.es fin start
end Frame

/-- the field `f` of a box (upper end `3072`: no bound) against the start interval of an edge with the product `g / 10²⁴` in the centre; `c0 = cn / cd` -/
def startLo (cn cd g : Int) (f : Nat) (d : Iv) : Bool :=
  !(Nat.beq (f / 4096) 3072) && le (d.lo * (1024 * cd * (e12 * e12))) (((1024 * cn - (cd - cn) * ((f / 4096 : Nat) : Int)) * (e12 * e12) - (g + 61 * e12) * (1024 * cd)) * sc)
def startHi (cn cd g : Int) (f : Nat) (d : Iv) : Bool :=
  le (((1024 * cn - (cd - cn) * ((f % 4096 : Nat) : Int)) * (e12 * e12) - (g - 61 * e12) * (1024 * cd)) * sc) (d.hi * (1024 * cd * (e12 * e12)))
/-- the upper end from the bound `ch / cd` of all products -/
def startCap (ch cd g : Int) (d : Iv) : Bool := le ((ch * (e12 * e12) - (g - 61 * e12) * cd) * sc) (d.hi * (cd * (e12 * e12)))
/-- some interval is empty -/
def void : List Iv → Bool
  | [] => false
  | d :: l => match lt d.hi d.lo with | true => true | false => void l
/-- the last state is within `p / q` of the products of the centre -/
def finB (p q : Nat) : List Iv → Bool := all fun d => le (-(p * e12 - 61 * q) * sc) (d.lo * (q * e12)) && le (d.hi * (q * e12)) ((p * e12 - 61 * q) * sc)
/-- the same for the edges that are marked -/
def finM (p q : Nat) : List Bool → List Iv → Bool
  | b :: m, d :: l => (match b with
    | true => le (-(p * e12 - 61 * q) * sc) (d.lo * (q * e12)) && le (d.hi * (q * e12)) ((p * e12 - 61 * q) * sc)
    | false => true) && finM p q m l
  | [], [] => true
  | _, _ => false
/-- the table has nearly unit vectors -/
def unitOk (T : List (List Int)) (N : Nat) : Bool :=
  all (fun i => le (-(5 * e12)) (gr T i i - e12 * e12) && le (gr T i i - e12 * e12) (5 * e12)) (List.range N)

end Tammes.Loc.K
