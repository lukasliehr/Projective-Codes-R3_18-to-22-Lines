module
public import Lines.GenEndK

/-! # Typed exits of the search, Init only

`E`: the data of a unit. The index of an exit token is `2 j + 1` for the cut number `j`, or `2 (t + 8 o)`: an exit of the type `t` whose data begin at the byte `o` of `E`. Type 0: a complete map: 20 bits for
the number of the map, then the labels of the state for the points `0 … n - 1`, 6 bits each. The other types are given by the function `X`. `okPr`: the state is closed by other prices: the tokens `W` run
from this state with the class `C'`, with no star paid. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)

/-- like `isMap`, with 20 bits for the number of the map -/
def isMapT (n full M len e H G : Nat) : Bool :=
  force (Nat.mod e 1048576) fun m => and2 (Nat.blt m len) (force (mapF n M m) fun F => isMap n full F 1 (Nat.shiftLeft (Nat.shiftRight e 20) 12) H G)
def okT (n full M len E : Nat) (cs : List Cut) (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (i K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (anyCut cs K H Z G s (Nat.shiftRight i 1))
    (Bool.rec (motive := fun _ => Bool) (X (Nat.mod (Nat.shiftRight i 1) 8) (Nat.shiftRight i 4) K H Z G s) (isMapT n full M len (Nat.shiftRight E (Nat.mul 8 (Nat.shiftRight i 4))) H G)
      (Nat.beq (Nat.mod (Nat.shiftRight i 1) 8) 0)) (Nat.beq (Nat.mod i 2) 0)

/-- `G` without the marks of the paid stars -/
def clrG (G : Nat) : Nat := sub G (Nat.shiftLeft 18446744073709551615 320)
/-- `r` numerals with 50 tokens each -/
def chop (r : Nat) : Nat → List Nat := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih W => List.cons (Nat.mod W (Nat.pow 2 3200)) (ih (Nat.shiftRight W 3200))) r
/-- `W`: 8 bits for the number of numerals, then the tokens -/
def okPr (C : Cls) (W K H Z G : Nat) : Bool := unit C (fun _ _ _ _ _ _ => false) (chop (Nat.mod W 256) (Nat.shiftRight W 8)) (Ag.cons K H Z (clrG G) 0 Ag.nil)

end Lines.Gen
