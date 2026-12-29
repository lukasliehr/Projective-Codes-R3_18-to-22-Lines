module
public import Lines.FamRK

/-! # The rims at the root of a family with a dictionary that grows, Init only

`RimE F No Ok l`: every rim of the list `l` is finished, each one with its own number (the level of the dictionary that its units use); for the join of the batches, see Lines/FamLev.lean. -/

@[expose] public section
namespace Lines.Gen
def RimE (F : FamD) (No Ok : Nat → Prop) (l : List (List Nat)) : Prop := ∀ W, W ∈ l → ∃ r, DvR F No Ok r (.st (root F.D F.Z F.G W))
variable {F : FamD} {No Ok : Nat → Prop}
theorem RimE.nil : RimE F No Ok [] := fun _ h => nomatch h
theorem RimE.cons {r : Nat} {W : List Nat} {l : List (List Nat)} (d : DvR F No Ok r (.st (root F.D F.Z F.G W))) (h : RimE F No Ok l) : RimE F No Ok (W :: l) := fun _ m => match m with
  | .head _ => ⟨r, d⟩
  | .tail _ m => h _ m
theorem RimE.app {l l' : List (List Nat)} (h : RimE F No Ok l) (h' : RimE F No Ok l') : RimE F No Ok (l ++ l') := fun W m => (List.mem_append.mp m).elim (h W) (h' W)
end Lines.Gen
end
