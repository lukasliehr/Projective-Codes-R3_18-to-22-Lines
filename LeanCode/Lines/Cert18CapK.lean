import Lines.LocK
import Tammes.LocBoxK

/-! # Corners of a cell whose sides are bounded by the coherence (Init only)

`ok2C` replaces `ok2` of `Lines/LocK.lean` for wide cells: above the reference an edge gets the room `p / q` or the room up to the bound `ch / cd` of all inner products, whichever is smaller; below the reference always `p / q`.
With the room `p / q` on both sides the corners of wide cells may degenerate, although no competitor comes near these values. -/

namespace Lines.LocK
open Tammes.Loc.K

def loC (p q : Nat) (a : Int) : Bool := le (a * (q * e12)) (-(p * e12 + 61 * q) * sc)
def hiC (p q : Nat) (a : Int) : Bool := le ((p * e12 + 61 * q) * sc) (a * (q * e12))
/-- one side of a corner: `x` contains the product of the reference, `d` the possible changes -/
def sideC (D : Inst) (ch cd : Int) (i j : Nat) (x d : Iv) (k : Bool) : Bool :=
  has i j D.E && (k == has i j D.C) && nearOk D.T i j x && loC D.p D.q d.lo
    && ((k && le 0 d.hi) || ((!(has i j D.Dg) && hiC D.p D.q d.hi) || (!(Nat.beq i j) && startCap ch cd (gr D.T i j) d)))
def corC (D : Inst) (ch cd : Int) (A : List N3) (k : Cor) : Bool :=
  sideC D ch cd k.b k.c k.x k.dx k.kx && sideC D ch cd k.a k.b k.y k.dy k.ky && sideC D ch cd k.a k.c k.z k.dz k.kz && cornerOk k && clsOk A D.loose k
/-- the corners; `A`: the corners below 90 degrees -/
def ok2C (n : Nat) (ch cd : Int) (D : Inst) (A : List N3) : Bool := Nat.beq D.N (n + n) && all (symOk n D.m) D.rows && ownOk 0 D.corners && Nat.blt 0 D.n && Nat.blt 0 D.q
  && all (fun e => corC (full n D) ch cd A e.c1 && corC (full n D) ch cd A e.c2 && twin e) (full n D).corners

end Lines.LocK
