import Tammes.LocCheck

/-! # Local uniqueness, part 7: checker for the data of one configuration (Init only)

Links the corners with the table of the reference (unit `10⁻¹²`), the list of edges and faces, and the size `p / q` of the neighbourhood. -/

namespace Tammes.Loc.K

abbrev N3 := Nat × Nat × Nat

/-- `N` points; `m`: bits of a weight; `n`: pieces of each part of the path; `p / q`: size of the neighbourhood; `rows`: weights of the vertices; `corners`: the edges
with two corners; `chains`: a vertex with the closed chain of its neighbours; `f0`, `order`: how the vertices are placed; `T`: table; `E`: edges, `C`: contacts,
`M`: faces;
`loose`: corners whose angle may exceed 120 degrees; `Dg`: edges with the larger size `pd / q` -/
structure Inst where
  N : Nat
  m : Nat
  n : Nat
  p : Nat
  q : Nat
  rows : List Nat
  corners : List Edge
  chains : List (Nat × Nat × List Nat)
  f0 : N3
  order : List N3
  T : List (List Int)
  E : List (Nat × Nat)
  C : List (Nat × Nat)
  M : List N3
  loose : List N3 := []
  Dg : List (Nat × Nat) := []
  pd : Nat := 0

def e12 : Int := 1000000000000
def co (T : List (List Int)) (i m : Nat) : Int := (T.getD i []).getD m 0
def gr (T : List (List Int)) (i j : Nat) : Int := co T i 0 * co T j 0 + co T i 1 * co T j 1 + co T i 2 * co T j 2
def dt (T : List (List Int)) (i j k : Nat) : Int :=
  co T i 0 * (co T j 1 * co T k 2 - co T j 2 * co T k 1) - co T i 1 * (co T j 0 * co T k 2 - co T j 2 * co T k 0) + co T i 2 * (co T j 0 * co T k 1 - co T j 1 * co T k 0)

/-- `2·10⁻¹⁰` in the unit of `dt` -/
def gap : Int := 200000000000000 * e12

/-- the product of the points `i, j` of the reference lies in `x` -/
def nearOk (T : List (List Int)) (i j : Nat) (x : Iv) : Bool :=
  le (x.lo * (e12 * e12)) ((gr T i j - 61 * e12) * sc) && le ((gr T i j + 61 * e12) * sc) (x.hi * (e12 * e12))
/-- the possible changes lie in `d` -/
def shiftOk (p q : Nat) (k : Bool) (d : Iv) : Bool :=
  le (d.lo * (q * e12)) (-(p * e12 + 61 * q) * sc) && match k with
    | true => le 0 d.hi
    | false => le ((p * e12 + 61 * q) * sc) (d.hi * (q * e12))

def has (i j : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | e :: l => (Nat.beq e.1 i && Nat.beq e.2 j) || (Nat.beq e.1 j && Nat.beq e.2 i) || has i j l

namespace Inst
variable (D : Inst)

/-- the size of the neighbourhood of an edge, times `q` -/
def size (i j : Nat) : Nat := match has i j D.Dg with | true => D.pd | false => D.p
/-- `A`: the edges that are known -/
def sideA (A : List (Nat × Nat)) (i j : Nat) (x d : Iv) (k : Bool) : Bool := has i j A && (k == has i j D.C) && nearOk D.T i j x && shiftOk (D.size i j) D.q k d
def side (i j : Nat) (x d : Iv) (k : Bool) : Bool := D.sideA D.E i j x d k
def corOk (k : Cor) : Bool := D.side k.b k.c k.x k.dx k.kx && D.side k.a k.b k.y k.dy k.ky && D.side k.a k.c k.z k.dz k.kz && cornerOk k && (wideOk k || D.loose.elem (k.a, k.b, k.c))

def rot (f : N3) : List N3 := [f, (f.2.1, f.2.2, f.1), (f.2.2, f.1, f.2.1)]
def arc (x0 : Nat) : Nat → List Nat → List (Nat × Nat)
  | x, [] => [(x, x0)]
  | x, y :: l => (x, y) :: arc x0 y l
def trs (e : Edge) : List N3 := [(e.c1.a, e.c1.b, e.c1.c), (e.c2.a, e.c2.b, e.c2.c)]

/-- every vertex can be placed: `w` of the face `u v w`, when `u` and `v` are placed -/
def place (R : List N3) : List N3 → List Nat → List Nat
  | [], S => S
  | f :: l, S => match S.elem f.1 && S.elem f.2.1 && R.elem f with
    | true => place R l (f.2.2 :: S)
    | false => []

/-- the rows -/
def ok1 : Bool := all (edgeOk D.m D.n D.rows) D.corners
/-- the corners -/
def ok2 : Bool := Nat.blt 0 D.n && Nat.blt 0 D.q && all (fun e => D.corOk e.c1 && D.corOk e.c2) D.corners && ownOk 0 D.corners && all twin D.corners
/-- combinatorics and orientation -/
def ok3 : Bool :=
  (D.corners.flatMap trs).isPerm (D.M.flatMap rot) && (D.chains.flatMap fun c => (arc c.2.1 c.2.1 c.2.2).map fun p => (c.1, p)).isPerm (D.M.flatMap rot)
    && all (fun c => Nat.ble (2 * (c.2.2.length + 1) + ((arc c.2.1 c.2.1 c.2.2).filter fun p => D.loose.elem (c.1, p)).length) 12) D.chains && all (fun f => lt gap (dt D.T f.1 f.2.1 f.2.2)) D.M
    && D.M.elem D.f0 && (let S := place (D.M.flatMap rot) D.order [D.f0.1, D.f0.2.1, D.f0.2.2]; all (fun i => S.elem i) (List.range D.N))
end Inst

end Tammes.Loc.K
