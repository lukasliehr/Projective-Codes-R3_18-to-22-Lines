module
public import Lines.ForbidLK

/-! # Small forbidden maps: the list of blocks of a local table from two lists, Init only

`A`: small maps and their number for every block, `B`: the places (`natss%` reads them at once). -/

@[expose] public noncomputable section
namespace Lines.Forbid
def zipK (A : List (Nat × Nat)) : List (List Nat) → List (Nat × Nat × List Nat) :=
  List.rec (motive := fun _ => List (List Nat) → List (Nat × Nat × List Nat)) (fun _ => []) (fun a _ ih B => List.rec (motive := fun _ => List (Nat × Nat × List Nat)) [] (fun b B _ => (a.1, a.2, b) :: ih B) B) A
end Lines.Forbid
