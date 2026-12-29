module
public import Lines.FamRK

/-! # Some root stars of a family are finished, Init only

`PartD F No Ok Ws A`: the stars of the order `Ws` with the numbers `A` are finished; for the join of the batches when the other stars are taken from another family (Lines/FamMix.lean, `DvR.searchMix`). -/

@[expose] public section
namespace Lines.Gen
def PartD (F : FamD) (No Ok : Nat → Prop) (Ws : List (List Nat)) (A : List Nat) : Prop := ∀ (r : Nat) (W : List Nat), r ∈ A → Ws[r]? = some W → DvR F No Ok r (.st (root F.D F.Z F.G W))
variable {F : FamD} {No Ok : Nat → Prop} {Ws : List (List Nat)}
theorem PartD.nil : PartD F No Ok Ws [] := fun _ _ h => nomatch h
theorem PartD.cons {a : Nat} {W : List Nat} {A : List Nat} (e : Ws[a]? = some W) (d : DvR F No Ok a (.st (root F.D F.Z F.G W))) (h : PartD F No Ok Ws A) : PartD F No Ok Ws (a :: A) := fun _ V m q => match m with
  | .head _ => (Option.some.inj (e.symm.trans q) : W = V) ▸ d
  | .tail _ m => h _ _ m q
end Lines.Gen
end
