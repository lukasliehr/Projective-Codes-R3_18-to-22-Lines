module
public import Lines.ForbidBK

/-! # Small forbidden maps: the local table of a batch, Init only

`P`: the small maps of a batch of search units. `S`: a list of blocks, each with its small maps `Q`, their number `n` and a list `ps` of numbers `64 j + i`: the small map `j` of `P` is the small map `i` of `Q`. -/

@[expose] public noncomputable section
namespace Lines.Forbid
open Tammes.FaceK (and2)
set_option linter.unusedVariables false
def getF (P Q n : Nat) (ps : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => and2 (and2 (Nat.blt (Nat.land p 63) n) (Nat.beq (codeK P (Nat.shiftRight p 6)) (codeK Q (Nat.land p 63)))) ih) ps
/-- bit `j` for every small map `j` of `P` in the list -/
def mskF (ps : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun M => M) (fun p _ ih M => ih (Nat.lor M (Nat.shiftLeft 1 (Nat.shiftRight p 6)))) ps
def srcF (P len : Nat) (S : List (Nat × Nat × List Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun M => Nat.beq (Nat.succ M) (Nat.shiftLeft 1 len)) (fun e _ ih M => and2 (getF P e.1 e.2.1 e.2.2) (ih (mskF e.2.2 M))) S
end Lines.Forbid
