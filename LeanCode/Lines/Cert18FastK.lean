import Lines.Cert18CapK
import Lines.LocPassK

/-! # The static checks of many cells of one triangulation (Init only)

`ok2C`, `ok3`, `placesOk` cost about 16 s in the kernel for 18 lines, most of it for facts about labels that are the same for all cells. Here these facts are checked once, for the list `shp es` of labels and places
(`shapeQ`); a cell checks its numbers once for every edge (`numQ`) and compares the corners with them (`cornerQ`). -/

namespace Lines.LocK
open Tammes.Loc.K

def lb (k : Cor) : N3 := (k.a, k.b, k.c)
def mlb (n : Nat) (f : N3) : N3 := (mate n f.1, mate n f.2.2, mate n f.2.1)
/-- labels and places of a corner -/
def shpT (t : Tm) : N3 × N3 := (lb t.k, (t.ix, t.iy, t.iz))
def shp (es : List (Tm × Tm)) : List ((N3 × N3) × (N3 × N3)) := es.map fun e => (shpT e.1, shpT e.2)

/-! ## once for a triangulation -/

def sideS (n : Nat) (E R : List (Nat × Nat)) (i j x : Nat) : Bool := has i j E && !(Nat.beq i j) && placeOk n R i j x && Nat.blt i (n + n) && Nat.blt j (n + n)
def cornerS (n : Nat) (E R : List (Nat × Nat)) (f g : N3) : Bool := sideS n E R f.2.1 f.2.2 g.1 && sideS n E R f.1 f.2.1 g.2.1 && sideS n E R f.1 f.2.2 g.2.2
def repsS (s : List ((N3 × N3) × (N3 × N3))) : List (Nat × Nat) := s.map fun e => (e.1.1.2.1, e.1.1.2.2)
def shapeQ (n : Nat) (E : List (Nat × Nat)) (s : List ((N3 × N3) × (N3 × N3))) : Bool :=
  all (fun e => cornerS n E (repsS s) e.1.1 e.1.2 && cornerS n E (repsS s) (mlb n e.1.1) (e.1.2.1, e.1.2.2.2, e.1.2.2.1)
    && cornerS n E (repsS s) e.2.1 e.2.2 && cornerS n E (repsS s) (mlb n e.2.1) (e.2.2.1, e.2.2.2.2, e.2.2.2.1)
    && Nat.beq e.2.1.2.1 e.1.1.2.2 && Nat.beq e.2.1.2.2 e.1.1.2.1) s

/-! ## for every cell -/

/-- the numbers of the edges: `x` contains the product of the reference, `d` the possible changes -/
def numQ (T : List (List Int)) (p q : Nat) (ch cd : Int) : List (Nat × Nat) → List Iv → List Iv → Bool
  | [], [], [] => true
  | r :: R, x :: X, d :: Ds => nearOk T r.1 r.2 x && loC p q d.lo && (hiC p q d.hi || startCap ch cd (gr T r.1 r.2) d) && numQ T p q ch cd R X Ds
  | _, _, _ => false
def z0 : Iv := ⟨0, 0⟩
/-- the class of a corner: `b`: below 90 degrees -/
def clsB (b : Bool) (k : Cor) : Bool := match b with | true => acuteOk k | false => wideOk k
def cornerQ (X Ds : List Iv) (t : Tm) (b : Bool) : Bool :=
  same t.k.x (X.getD t.ix z0) && same t.k.y (X.getD t.iy z0) && same t.k.z (X.getD t.iz z0)
    && same t.k.dx (Ds.getD t.ix z0) && same t.k.dy (Ds.getD t.iy z0) && same t.k.dz (Ds.getD t.iz z0)
    && !t.k.kx && !t.k.ky && !t.k.kz && cornerOk t.k && clsB b t.k
def cornersQ (X Ds : List Iv) : List (Tm × Tm) → List (Bool × Bool) → Bool
  | [], [] => true
  | e :: es, b :: fl => cornerQ X Ds e.1 b.1 && cornerQ X Ds e.2 b.2 && cornersQ X Ds es fl
  | _, _ => false
def fastQ (T : List (List Int)) (p q : Nat) (ch cd : Int) (es : List (Tm × Tm)) (fl : List (Bool × Bool)) (X Ds : List Iv) : Bool :=
  numQ T p q ch cd (reps es) X Ds && cornersQ X Ds es fl
/-- once: the classes of the corners and of their antipodal images -/
def flagsQ (n : Nat) (A : List N3) : List ((N3 × N3) × (N3 × N3)) → List (Bool × Bool) → Bool
  | [], [] => true
  | e :: s, b :: fl => (A.elem e.1.1 == b.1) && (A.elem (mlb n e.1.1) == b.1) && (A.elem e.2.1 == b.2) && (A.elem (mlb n e.2.1) == b.2) && flagsQ n A s fl
  | _, _ => false
def posQ (T : List (List Int)) (M : List N3) : Bool := all (fun f => lt gap (dt T f.1 f.2.1 f.2.2)) M

end Lines.LocK
