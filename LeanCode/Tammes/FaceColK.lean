module

public import Tammes.CertKernel

/-! # Bounds of the tiles for all colours of the corners and of the opposite vertices, Init only

`c` colours `0, …, c - 1`. `A`: the weights `a = -w ≥ 0` of the colours, 10 bits each. `E`: 31 bits for every edge, in the format of `CertKernel` (`n`, `q`, `|b|` 10 bits each, then 1 if `b ≥ 0`
for inner colour < outer colour); the index has the digits (base `c`) smaller end, larger end, smaller opposite colour, larger opposite colour. If the opposite colours are equal, `b = 0`.
`Q`: 32 bits for every triple of pairs `i, j, k`; a pair is `c * colour of the corner + colour across the opposite side`. The field is `p ≥ 0`, and `-p / 2 ^ 16` bounds the tile. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
set_option linter.unusedVariables false

def mn (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) b a (Nat.blt a b)
def mx (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b (Nat.blt a b)
/-- the field of the edge with the ends `a, b`, the inner colour `s` and the outer colour `t` -/
def cE (c E a b s t : Nat) : Nat :=
  force (Nat.mod (Nat.shiftRight E (Nat.mul 31 (Nat.add (Nat.mul (Nat.mul c c) (Nat.add (Nat.mul c (mn a b)) (mx a b))) (Nat.add (Nat.mul c (mn s t)) (mx s t))))) 2147483648) fun e =>
  Bool.rec (motive := fun _ => Nat) e (Nat.mod e 1048576) (Nat.beq s t)
def cO (s t : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (Nat.blt s t)
/-- the number `p` of the pairs `i, j, k` -/
def cFee (c Q i j k : Nat) : Nat :=
  Nat.mod (Nat.shiftRight Q (Nat.mul 32 (Nat.add (Nat.mul (Nat.mul c c) (Nat.add (Nat.mul (Nat.mul c c) i) j)) k))) 4294967296

/-- one triple of pairs: the six orders have the same number, and the packed comparison -/
def colRow (T : Tb) (c A E Q i j k : Nat) : Bool :=
  force (cFee c Q i j k) fun p =>
  and2 (and2 (Nat.beq (cFee c Q j k i) p) (and2 (Nat.beq (cFee c Q k i j) p) (and2 (Nat.beq (cFee c Q k j i) p) (and2 (Nat.beq (cFee c Q j i k) p) (Nat.beq (cFee c Q i k j) p)))))
  (force (Nat.div i c) fun x => force (Nat.mod i c) fun x' => force (Nat.div j c) fun y => force (Nat.mod j c) fun y' => force (Nat.div k c) fun z => force (Nat.mod k c) fun z' =>
   force (wt A x) fun wx => force (wt A y) fun wy => force (wt A z) fun wz =>
   force (cE c E x y z z') fun e0 => force (cE c E y z x x') fun e1 => force (cE c E z x y y') fun e2 =>
   sd T.a (Nat.add wx wy) e0 (cO z z') fun S0 A0 => sd T.b (Nat.add wy wz) e1 (cO x x') fun S1 A1 => sd T.c (Nat.add wz wx) e2 (cO y y') fun S2 A2 =>
   force (Nat.add A0 (Nat.add A1 A2)) fun N => force (Nat.mul 262144 N) fun O =>
   and2 (Nat.ble N 4095) (and2 (Nat.ble p O) (le T.one (Nat.add S0 (Nat.add S1 S2)) (Nat.sub O p))))

/-- all triples `i ≤ j ≤ k` -/
def colPart (T : Tb) (c A E Q i : Nat) : Bool :=
  FaceK.all (Nat.mul c c) fun j => Bool.rec (motive := fun _ => Bool) true
    (FaceK.all (Nat.mul c c) fun k => Bool.rec (motive := fun _ => Bool) true (colRow T c A E Q i j k) (Nat.ble j k)) (Nat.ble i j)
def colOK (T : Tb) (c A E Q : Nat) : Bool := FaceK.all (Nat.mul c c) fun i => colPart T c A E Q i

end Tammes.CertK
