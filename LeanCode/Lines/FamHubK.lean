module
public import Lines.FamRK

/-! # The rims at the root of a family that starts at a line of large degree, Init only

`RimD F No Ok r l`: all rims of the list `l` are finished with the number `r`; for the join of the batches. -/

@[expose] public section
namespace Lines.Gen
def RimD (F : FamD) (No Ok : Nat → Prop) (r : Nat) (l : List (List Nat)) : Prop := ∀ W, W ∈ l → DvR F No Ok r (.st (root F.D F.Z F.G W))
variable {F : FamD} {No Ok : Nat → Prop} {r : Nat}
theorem RimD.nil : RimD F No Ok r [] := fun _ h => nomatch h
theorem RimD.cons {W : List Nat} {l : List (List Nat)} (d : DvR F No Ok r (.st (root F.D F.Z F.G W))) (h : RimD F No Ok r l) : RimD F No Ok r (W :: l) := fun _ m => match m with
  | .head _ => d
  | .tail _ m => h _ m
theorem RimD.app {l l' : List (List Nat)} (h : RimD F No Ok r l) (h' : RimD F No Ok r l') : RimD F No Ok r (l ++ l') := fun W m => (List.mem_append.mp m).elim (h W) (h' W)
end Lines.Gen
end
