module

public import Lines.PriceK

/-! # Lists of degrees that do not occur, by weights that depend on the degree only, Init only

A template has a weight `w` (10 bits of `A`), a corner charge (32 bits of `H`, the field is `2 ^ 30 +` charge) for each of `c` letters, and two coefficients for an edge between two letters (10 + 10 bits of `E`,
index `c * smaller + larger`). `tilesOK`: every tile costs at least the sum of its three charges. Then the sum of the numbers `gain` over the vertices is at most 0, see `Lines/PriceDeg.lean`. -/

@[expose] public noncomputable section
namespace Lines.Price
open Tammes.FaceK (force and2 leI)
open Tammes.CertK (Tb sd le wt)
set_option linter.unusedVariables false

def eD (c E x y : Nat) : Nat := Nat.mod (Nat.shiftRight E (Nat.mul 20 (Bool.rec (Nat.add (Nat.mul c y) x) (Nat.add (Nat.mul c x) y) (Nat.ble x y)))) 1048576
def tile3 (T : Tb) (K c A E H x y z : Nat) : Bool :=
  force (Nat.add (fld H x) (Nat.add (fld H y) (fld H z))) fun p => force (wt A x) fun wx => force (wt A y) fun wy => force (wt A z) fun wz =>
  force (eD c E x y) fun e0 => force (eD c E y z) fun e1 => force (eD c E z x) fun e2 =>
  sd T.a (Nat.add wx wy) e0 0 fun S0 A0 => sd T.b (Nat.add wy wz) e1 0 fun S1 A1 => sd T.c (Nat.add wz wx) e2 0 fun S2 A2 =>
  force (Nat.add A0 (Nat.add A1 A2)) fun N => force (Nat.add (Nat.mul 262144 N) K) fun O => force (Nat.sub O p) fun M =>
  and2 (Nat.ble N 4095) (and2 (Nat.ble p O) (and2 (Nat.ble M 2147483647) (le T.one (Nat.add S0 (Nat.add S1 S2)) M)))
def tilesK (T : Tb) (K c A E H : Nat) : Bool :=
  Tammes.FaceK.all c fun x => Tammes.FaceK.all c fun y => Bool.rec (motive := fun _ => Bool) true
    (Tammes.FaceK.all c fun z => Bool.rec (motive := fun _ => Bool) true (tile3 T K c A E H x y z) (Nat.ble y z)) (Nat.ble x y)
def tilesOK (T : Tb) (c A E H : Nat) : Bool := tilesK T 3221225472 c A E H
/-- `V + d (field - 2 ^ 30)` for the letter `i` of degree `d = lo + i`; `V` is at most `- 2 π w 2 ^ 16` -/
def gain (lo A H i : Nat) : Int :=
  Int.sub (Int.ofNat (Nat.mul (Nat.add lo i) (fld H i))) (Int.ofNat (Nat.add (Nat.mul 1073741824 (Nat.add lo i)) (Nat.succ (Nat.div (Nat.mul 4117748322926592 (wt A i)) 10000000000))))
def gains (lo A H c : Nat) : List Int := (List.range c).map (gain lo A H)
/-- the sum over the vertices is positive: the numbers `l` of the vertices do not occur -/
def dot : List Int → List Nat → Int
  | a :: s, b :: l => a * b + dot s l
  | _, _ => 0

end Lines.Price
