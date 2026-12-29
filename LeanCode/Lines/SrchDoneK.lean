module
public import Lines.GenForbidK
public import Lines.GenEndK

/-! # A finished state as a small map, Init only

`made`: the state `c` is what the functions of the engine make from the degrees and faces of the small map `p`; the label `x` of `p` is the label `x + 2` of the state. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Lines.Forbid (Pat)

/-- the degrees and the faces of a small map one after the other -/
def putD (D : Nat) (l : List (Nat × Nat)) : Ag → Ag := List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun q _ ih A => ih (setA D (Nat.add q.1 2) q.2 A)) l
def putF (l : List (Nat × Nat × Nat)) : Ag → Ag := List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun f _ ih A => ih (addC (Nat.add f.1 2) (Nat.add f.2.1 2) (Nat.add f.2.2 2) A)) l
/-- the vertices of the faces, one bit each -/
def vs (l : List (Nat × Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.div f.1 2)) (Nat.lor (Nat.shiftLeft 1 (Nat.div f.2.1 2)) (Nat.shiftLeft 1 (Nat.div f.2.2 2)))) ih) l
def small (k : Nat) (l : List (Nat × Nat)) : Bool := List.rec (motive := fun _ => Bool) true (fun q _ ih => Tammes.FaceK.and2 (Nat.blt q.1 k) ih) l
/-- the agenda is the state `c` -/
def isOne (c : Cut) (A : Ag) : Bool := Ag.rec (motive := fun _ => Bool) false (fun K H Z G s r _ => Tammes.FaceK.and2 (isCut c K H Z G s) (isNil r)) A
/-- the state `c` has the vertices `0 … m` (labels `2 … 2 m + 3`), the faces and the degrees of the small map `p` and nothing else -/
def made (D Z0 G0 m : Nat) (p : Pat) (c : Cut) : Bool :=
  Tammes.FaceK.and2 (Nat.beq (vs p.faces) (Nat.sub (Nat.shiftLeft 1 (Nat.add m 1)) 1)) (Tammes.FaceK.and2 (small (Nat.add (Nat.mul 2 m) 2) p.degs) (isOne c (putF p.faces (putD D p.degs (start m Z0 G0)))))
end Lines.Gen
end
