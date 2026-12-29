module
public import Lines.SrchFitK

/-! # Exit "no class of the family", for more than 64 classes, Init only: `w` bits for each number instead of 64 -/

@[expose] public noncomputable section
namespace Lines.Gen
def aliveW (w r : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ S => S) (fun _ ih TB A S => ih (Nat.shiftRight TB (Nat.mul w 32)) (Nat.div A 256) (Nat.land S (Nat.shiftRight TB (Nat.mul w (Nat.mod A 256))))) r
/-- type 4: no class of the family; the others: `X`. `w`: bits for each number, the rest as in `exitC` -/
def exitF (w nl lo r TB S : Nat) (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (E t o K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (X E t o K H Z G s) (Nat.beq (aliveW w r TB (Nat.div (degN nl G 0) (Nat.pow 256 lo)) S) 0) (Nat.beq t 4)
end Lines.Gen
end
