import Tammes.LocPassK
import Lines.LocK

/-! # Contraction passes for lines: checks (Init only)

A wide neighbourhood of the reference is made smaller step by step (`Ps.Pass`, `Tammes/LocPassK.lean`). The state has one interval for every pair of antipodal edges; the corners belong to
one edge of each pair, and the place of an edge in the state is the place of this edge or of its antipodal edge. -/

noncomputable section
namespace Lines.LocK
open Tammes.Loc.K

/-- the edges of the certificate without the places in the state; the edges that are not contacts get the numbers `k + 1, k + 2, ...` -/
def edgesT : Nat → List (Tm × Tm) → List Edge
  | _, [] => []
  | k, e :: l => match e.1.k.kx with
    | true => ⟨0, e.1.k, e.2.k⟩ :: edgesT k l
    | false => ⟨k + 1, e.1.k, e.2.k⟩ :: edgesT (k + 1) l
/-- the edges that belong to the state -/
def reps (es : List (Tm × Tm)) : List (Nat × Nat) := es.map fun e => (e.1.k.b, e.1.k.c)
/-- `x` is the place of the edge `i j` -/
def placeOk (n : Nat) (R : List (Nat × Nat)) (i j x : Nat) : Bool := Nat.blt x R.length && (has i j [R.getD x (0, 0)] || has (mate n i) (mate n j) [R.getD x (0, 0)])
def tmOk (n : Nat) (R : List (Nat × Nat)) (t : Tm) : Bool := placeOk n R t.k.b t.k.c t.ix && placeOk n R t.k.a t.k.b t.iy && placeOk n R t.k.a t.k.c t.iz
/-- the places are right, and every edge of `E` has a place -/
def placesOk (n : Nat) (es : List (Tm × Tm)) (E : List (Nat × Nat)) : Bool :=
  all (fun e => tmOk n (reps es) e.1 && tmOk n (reps es) e.2) es && decide (es.map (fun e => e.1.ix) = List.range (reps es).length)
    && all (fun e => (List.range (reps es).length).any fun x => placeOk n (reps es) e.1 e.2 x) E

/-- equal weights at antipodal points -/
def symR (n m W : Nat) : Bool := Nat.beq (W >>> (m * n)) (W % 2 ^ (m * n))

/-- one pass from the state `a` to the state `b` -/
def stepOk (n m : Nat) (es : List (Tm × Tm)) (a b : List Iv) (p : Ps.Pass) : Bool := p.run (n + n) m es a (subs b) && all (symR n m) p.rows

/-- a chain of passes from one state to another -/
inductive Path (n m : Nat) (es : List (Tm × Tm)) : List Iv → List Iv → Prop
  | refl (a : List Iv) : Path n m es a a
  | step {a b c : List Iv} (p : Ps.Pass) (h : stepOk n m es a b p = true) (r : Path n m es b c) : Path n m es a c

end Lines.LocK
