module
public import Lines.GenK
public import Tammes.FaceTabK

/-! # Exit "no class of the family" of the search, Init only

One search for a family of at most 64 classes: a state is impossible if, for every class of the family, some degree has more known lines than the class. `TB`: 64 bits for each degree `d >= lo` and each number
`a < 32` (place `64 (32 (d - lo) + a)`), bit `i` is set when the class number `i` has at least `a` lines of degree `d`. -/

@[expose] public noncomputable section
namespace Lines.Gen
open Tammes.FaceK (force)
/-- the lines among the labels `0, 2, …, 2 r - 2` with each degree, 8 bits for each degree -/
def degN (r : Nat) : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ A => A) (fun _ ih G A => ih (Nat.shiftRight G 8) (Nat.add A (Nat.pow 256 (Nat.mod G 16)))) r
/-- the classes of `S` that have at least the numbers of lines in `A`, for `r` degrees -/
def alive (r : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ S => S) (fun _ ih TB A S => ih (Nat.shiftRight TB 2048) (Nat.div A 256) (Nat.land S (Nat.shiftRight TB (Nat.mul 64 (Nat.mod A 256))))) r
/-- type 4: no class of the family; the others: `X`. `nl`: number of labels / 2, `lo`: least degree, `r`: number of degrees, `S`: the classes, one bit each -/
def exitC (nl lo r TB S : Nat) (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (E t o K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (X E t o K H Z G s) (Nat.beq (alive r TB (Nat.div (degN nl G 0) (Nat.pow 256 lo)) S) 0) (Nat.beq t 4)
end Lines.Gen
end
