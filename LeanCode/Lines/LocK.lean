import Tammes.LocSevenK

/-! # Local uniqueness for lines, part 1: the checks (Init only)

The certificate of `Tammes/LocInst.lean` for the `N = 2 n` points `X, -X`, with one edge of each antipodal pair (`corners`: `3 n - 3` edges). The weights of `v` and of its
antipode are equal, so a row gives a relation between the `3 n - 3` changes of the products; the unknowns are the `n` lines, and the contacts carry signs through the labels. -/

namespace Lines.LocK
open Tammes.Loc.K

/-- the antipode of a label -/
def mate (n v : Nat) : Nat := match Nat.blt v n with | true => v + n | false => v - n
def mateC (n : Nat) (k : Cor) : Cor := ⟨mate n k.a, mate n k.c, mate n k.b, k.x, k.z, k.y, k.dx, k.dz, k.dy, k.kx, k.kz, k.ky⟩
def mateE (n : Nat) (e : Edge) : Edge := ⟨e.own, mateC n e.c1, mateC n e.c2⟩

/-- all edges -/
def full (n : Nat) (D : Inst) : Inst := { D with corners := D.corners ++ D.corners.map (mateE n) }

/-- equal weights at antipodal points -/
def symOk (n m W : Nat) : Bool := all (fun v => wt m W (v + n) == wt m W v) (List.range n)

/-- the rows: `D.ok1`. The corners; `A`: the corners below 90 degrees -/
def ok2 (n : Nat) (D : Inst) (A : List N3) : Bool := Nat.beq D.N (n + n) && all (symOk n D.m) D.rows && ownOk 0 D.corners && Nat.blt 0 D.n && Nat.blt 0 D.q
  && all (fun e => (full n D).corOk7 A e.c1 && (full n D).corOk7 A e.c2 && twin e) (full n D).corners
/-- combinatorics and orientation -/
def ok3 (n : Nat) (D : Inst) (A : List N3) : Bool := (full n D).ok37 A

end Lines.LocK
