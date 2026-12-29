module
public import Lines.GenK
public import Tammes.FaceTabK

/-! # The start words of a search, Init only

A word is a numeral with 16 for each letter, the first letter is the highest digit. `B`: the set of the start words as bits. `everyK`: every word that is possible at the start is in `B`, or a rotation of the word
or of its reflection is smaller. -/

@[expose] public noncomputable section
namespace Lines.Gen
open Tammes.FaceK (force)
def orB (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
/-- the first letter goes to the end; `p`: 16 to the number of the other letters -/
def rot (p v : Nat) : Nat := Nat.add (Nat.mul 16 (Nat.mod v p)) (Nat.div v p)
def less (p v : Nat) (i : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun _ ih a b => orB (Nat.blt a v) (orB (Nat.blt b v) (force (rot p a) fun a => force (rot p b) fun b => ih a b))) i
def leafK (B n p v r : Nat) : Bool := orB (Nat.beq (Nat.mod (Nat.shiftRight B v) 2) 1) (less p v n v r)
def allK (l : List Nat) (f : Nat → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun d _ ih => Bool.rec (motive := fun _ => Bool) false ih (f d)) l
/-- all words with `m` more letters; `v`: the word, `r`: the reflected word, `q`: 16 to the number of its letters -/
def everyK (D : Nat) (ds : List Nat) (B n p : Nat) (m : Nat) : Nat → Ag → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Ag → Nat → Nat → Nat → Bool) (fun _ A v r _ => orB (isNil A) (leafK B n p v r))
    (fun _ ih x A v r q => orB (isNil A) (allK ds fun d => force (Nat.add (Nat.mul 16 v) d) fun v => force (Nat.add (Nat.mul d q) r) fun r => ih (Nat.add x 2) (setA D x d A) v r (Nat.mul 16 q))) m
def valK (w : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun k => k) (fun d _ ih k => ih (Nat.add (Nat.mul 16 k) d)) w
def bitsK (l : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (Nat.shiftLeft 1 (valK w 0)) ih) l
def lenK (w : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) w
/-- the test of the start words `Ws` around a point of degree `d` -/
def startWords (D : Nat) (ds : List Nat) (Ws : List (List Nat)) (d Z0 G0 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (force (bitsK Ws) fun B => everyK D ds B d (Nat.pow 16 (Nat.sub d 1)) d 4 (setA D 2 d (start d Z0 G0)) 0 0 1)
      (List.rec (motive := fun _ => Bool) true (fun w _ ih => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false ih (allK w fun a => Nat.blt a 16)) (Nat.beq (lenK w) d)) Ws))
    (allK ds fun a => Nat.blt a 16)
end Lines.Gen
end
