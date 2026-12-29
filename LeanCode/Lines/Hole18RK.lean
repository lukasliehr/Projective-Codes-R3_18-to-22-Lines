module
public import Lines.Hole18K

/-! # The walk around the hole, sharper form, Init only

`holeR` is `Ho.hole` of Lines/Hole18K.lean with fewer candidates as long as the part of `a` and its antipode are not joined: then a label of the OTHER part is a candidate only if it is the antipode of a label of
the walk. (`Ho.hole` keeps all labels of the other part.) -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)
namespace Ho

local notation "sela(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-- the antipodes of the labels of `U` -/
def flp (U : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land U EVEN) 1) (Nat.land (Nat.shiftRight U 1) EVEN)
/-- the labels that may be the third vertex: the walk `U`, and its antipodes if no known face has labels of both parities -/
def hmkR (K U : Nat) : Nat := force U fun U => Nat.lor U (seln(Nat.beq (Nat.land K MIX) 0, flp U, 0))
/-- like `hole` -/
def holeR (K H a b q S : Nat) (f : Ag) (k : Nat → Nat → Ag) : Ag :=
  sela(Nat.beq (Nat.land q 63) 0, k (Nat.shiftRight q 6) S,
    wlk (opn K) H a b f (fun U q => k q (Nat.land S (hmkR K U))) 32 a b (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) q)
end Ho
end Lines.Gen
end
