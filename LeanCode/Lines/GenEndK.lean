module
public import Lines.GenK
public import Tammes.FaceTabK

/-! # The complete states: comparison with the list of triangulations

`M`: the triangulations, `2 n - 2` triples of labels `0 … 2 n - 1` (6 bits each) for one half of the faces, as in `Lines/CertPairK.lean`. `E`: 128 bits for a complete state: the number of its triangulation (12 bits)
and the labels of the state for the points `0 … n - 1` (6 bits each); the points `k` and `k + n` are antipodal. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)

/-- the labels for the points `0 … 2 n - 1` -/
def lbs (n r : Nat) : Nat := Nat.lor r (Nat.shiftLeft (Nat.xor r (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 6 n)) 1) 63)) (Nat.mul 6 n))
def lb (R x : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 6 x)) 63
/-- the set of the labels of the points `0 … k - 1` -/
def cover (R k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.shiftLeft 1 (lb R k))) k
def face0 (H R N x y z : Nat) : Bool :=
  and2 (Nat.blt x N) (and2 (Nat.blt y N) (and2 (Nat.blt z N) (Nat.beq (Nat.land (Nat.shiftRight H (Nat.add (Nat.mul 512 (lb R y)) (Nat.mul 8 (lb R x)))) 255) (lb R z))))
/-- the triples of `F` are known faces -/
def faces (H R N k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih F => and2 (face0 H R N (Nat.mod F 64) (Nat.mod (Nat.shiftRight F 6) 64) (Nat.mod (Nat.shiftRight F 12) 64)) (ih (Nat.shiftRight F 18))) k
/-- the map number `m` -/
def mapF (n M m : Nat) : Nat := Nat.mod (Nat.shiftRight M (Nat.mul (Nat.mul 18 (Nat.sub (Nat.mul 2 n) 2)) m)) (Nat.pow 2 (Nat.mul 18 (Nat.sub (Nat.mul 2 n) 2)))
/-- the state is the map with the number `e % 4096`, less than `len` -/
def isMap (n full M len e H G : Nat) : Bool :=
  and2 (Nat.beq (lab G) full) (and2 (Nat.blt (Nat.mod e 4096) len) (force (lbs n (Nat.mod (Nat.shiftRight e 12) (Nat.pow 2 (Nat.mul 6 n)))) fun R =>
    and2 (Nat.beq (cover R (Nat.mul 2 n)) full) (force (mapF n M (Nat.mod e 4096)) fun F => faces H R (Nat.mul 2 n) (Nat.sub (Nat.mul 2 n) 2) F)))

/-- a state that is handled in another unit -/
structure Cut where
  K : Nat
  H : Nat
  Z : Nat
  G : Nat
  s : Nat
def isCut (c : Cut) (K H Z G s : Nat) : Bool := and2 (Nat.beq K c.K) (and2 (Nat.beq H c.H) (and2 (Nat.beq Z c.Z) (and2 (Nat.beq G c.G) (Nat.beq s c.s))))
/-- one of the states of the list -/
def anyCut (cs : List Cut) (K H Z G s : Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun c _ ih i => Bool.rec (motive := fun _ => Bool) (ih (Nat.pred i)) (isCut c K H Z G s) (Nat.beq i 0)) cs
/-- the test for the end states: even `i`: a complete state, odd `i`: a state of another unit -/
def okE (n full M len E : Nat) (cs : List Cut) (i K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (anyCut cs K H Z G s (Nat.shiftRight i 1)) (isMap n full M len (Nat.mod (Nat.shiftRight E (Nat.mul 128 (Nat.shiftRight i 1))) (Nat.pow 2 128)) H G) (Nat.beq (Nat.mod i 2) 0)
def cutA (c : Cut) : Ag := Ag.cons c.K c.H c.Z c.G c.s Ag.nil

/-- the numbers are different and not in `M` -/
def distinct (M : Nat) (l : List Nat) : Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun c _ ih M => and2 (Nat.beq (Nat.land (Nat.shiftRight M c) 1) 0) (ih (Nat.lor M (Nat.shiftLeft 1 c)))) l M

end Lines.Gen
