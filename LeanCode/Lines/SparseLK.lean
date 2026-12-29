module
public import Lines.GenK

/-! Sparse length exits. The witness lists use the live signed labels of GenK.
A checked path ends at the antipode. A star lists all neighbours of its centre.
The checker counts all four darts of each projective edge, including in the
overlap. All lengths are in millionths of normalized excess. -/
@[expose] public noncomputable section
namespace Rows.Sparse
open Lines.Gen
abbrev Dart := Nat × Nat
structure Prices where
  budget : Nat
  cap : Nat
  star : Nat → Nat
  path : Nat → Nat

inductive Demand
  | star (centre : Nat) (neighbours : List Nat)
  | path (start : Nat) (tail : List Nat)
deriving Repr

def turn (H x y : Nat) : Nat :=
  if x < 64 ∧ y < 64 then (H >>> (8 * (64*y+x))) &&& 255 else 0

def seen (H : Nat) (p : Dart) : Bool := turn H p.1 p.2 != 0 || turn H p.2 p.1 != 0

def consecutive : Nat → List Nat → List Dart
  | _, [] => []
  | a, b :: t => (a,b) :: consecutive b t

def orbit (p : Dart) : List Dart :=
  [p, (p.2,p.1), (anti p.1,anti p.2), (anti p.2,anti p.1)]

def Demand.edges (H : Nat) : Demand → List Dart
  | .star a l => if l.length ≤ 5 then l.map (fun b => (turn H b a,b)) else l.map (fun b => (a,b))
  | .path a l => consecutive a l

def Demand.pay (pr : Prices) : Demand → Nat
  | .star _ l => pr.star l.length
  | .path _ l => pr.path l.length

def Demand.shape (H G : Nat) : Demand → Bool
  | .star a l => decide (a < 64 ∧ 3 ≤ l.length ∧ dig G a = l.length ∧ l.Nodup) &&
      l.all (fun b => seen H (a,b) && (decide (5 < l.length) || turn H b a != 0))
  | .path a l => decide (2 ≤ l.length ∧ l.getLastD a = anti a)

def Demand.foot (d : Demand) (H : Nat) : List Dart := (d.edges H).flatMap orbit

def Demand.ok (d : Demand) (H G : Nat) : Bool :=
  d.shape H G && ((d.foot H).all (seen H) && decide (d.foot H).Nodup)

def run (pr : Prices) (H G : Nat) : List Demand → List Dart → Nat → Bool
  | [], _, score => decide (4 * pr.budget < score)
  | d :: ds, used, score =>
    let f := d.foot H
    let debt := pr.cap * (f.filter (fun e => used.contains e)).length
    let price := 4 * d.pay pr
    d.ok H G && (decide (debt < price) && run pr H G ds (f ++ used) (score + (price - debt)))

def okL (pr : Prices) (ds : List Demand) (_K H _Z G : Nat) : Bool := run pr H G ds [] 0
end Rows.Sparse
