module
public import Lines.GenK
public import Lines.ForbidPat
public import Tammes.FaceTabK

/-! # Exit N of the search, Init only

A state is impossible if it contains a small map that does not occur (Lines/ForbidPat.lean, Lines/Forbid.lean). `PT`: the table, 1024 bits for each small map: 8 bits for the number of the faces, 8 for the number
of the known degrees, 8 for the number of the vertices, then the faces with 18 bits each (three labels), then the degrees with 10 bits each (label, degree). The labels of the vertex `v` are `2 v` and `2 v + 1`.
An exit: 15 bits for the number of the small map, 1 bit for its mirror image, then 6 bits for each vertex `v`: the label in the state that belongs to `2 v`. -/

@[expose] public noncomputable section
namespace Lines.Forbid
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)
open Lines.Gen (dig)

def facesK (r : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => []) (fun _ ih W => (Nat.mod W 64, Nat.mod (Nat.shiftRight W 6) 64, Nat.mod (Nat.shiftRight W 12) 64) :: ih (Nat.shiftRight W 18)) r
def degsK (r : Nat) : Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun _ ih W => (Nat.mod W 64, Nat.mod (Nat.shiftRight W 6) 16) :: ih (Nat.shiftRight W 10)) r
/-- the small map with the code `w` -/
def patK (w : Nat) : Pat := ⟨facesK (Nat.mod w 256) (Nat.shiftRight w 24), degsK (Nat.mod (Nat.shiftRight w 8) 256) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.mod w 256))))⟩
def codeK (PT m : Nat) : Nat := Nat.mod (Nat.shiftRight PT (Nat.mul 1024 m)) (Nat.pow 2 1024)
/-- the small map number `m` of the table -/
def patAt (PT m : Nat) : Pat := patK (codeK PT m)

/-- the label in the state of the label `x` of the small map -/
def img (L x : Nat) : Nat := Nat.xor (Nat.mod (Nat.shiftRight L (Nat.mul 6 (Nat.div x 2))) 64) (Nat.mod x 2)
/-- the first `r` vertices have different images, none of them in `U` -/
def disK (r : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih L U => force (Nat.div (Nat.mod L 64) 2) fun q => and2 (Nat.beq (Nat.mod (Nat.shiftRight U q) 2) 0) (ih (Nat.shiftRight L 6) (Nat.lor U (Nat.shiftLeft 1 q)))) r
/-- the face `a b t` is known in the state -/
def faceK (L H v a b t : Nat) : Bool :=
  and2 (and2 (Nat.blt a v) (and2 (Nat.blt b v) (Nat.blt t v))) (force (Nat.mod (Nat.shiftRight H (Nat.mul 8 (Nat.add (Nat.mul 64 (img L b)) (img L a)))) 256) fun z => and2 (Nat.blt 0 z) (Nat.beq z (img L t)))
def facesOK (L H v m : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih W => force (Nat.mod W 64) fun a => force (Nat.mod (Nat.shiftRight W 6) 64) fun b => force (Nat.mod (Nat.shiftRight W 12) 64) fun t =>
      and2 (Bool.rec (motive := fun _ => Bool) (faceK L H v b a t) (faceK L H v a b t) (Nat.beq m 0)) (ih (Nat.shiftRight W 18))) r
def degsOK (L G v : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih W => and2 (force (Nat.mod W 64) fun x => and2 (Nat.blt x v) (force (Nat.mod (Nat.shiftRight W 6) 16) fun d => and2 (Nat.blt 0 d) (Nat.beq (dig G (img L x)) d))) (ih (Nat.shiftRight W 10))) r
/-- the small map `w` (`m = 1`: its mirror image) is a part of the state, the vertex `v` is the label `L v` -/
def okN (w m L H G : Nat) : Bool :=
  force (Nat.mod (Nat.shiftRight w 16) 256) fun v =>
    and2 (disK v L 0) (and2 (facesOK L H (Nat.mul 2 v) m (Nat.mod w 256) (Nat.shiftRight w 24))
      (degsOK L G (Nat.mul 2 v) (Nat.mod (Nat.shiftRight w 8) 256) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.mod w 256))))))
/-- the exits of a unit with the data `E`: type 3: a small map of the table `PT` (`len` of them); the others: `X` -/
def exitN (PT len : Nat) (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (E t o K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (X E t o K H Z G s)
    (force (Nat.shiftRight E (Nat.mul 8 o)) fun e => force (Nat.mod e 32768) fun j => and2 (Nat.blt j len) (force (codeK PT j) fun w => okN w (Nat.mod (Nat.shiftRight e 15) 2) (Nat.shiftRight e 16) H G)) (Nat.beq t 3)
end Lines.Forbid
