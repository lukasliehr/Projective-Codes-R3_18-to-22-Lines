module
public import Lines.GenK
public import Tammes.FaceTabK

/-! # The walk around the hole of an open dart, Init only

An open dart `a → b` of a state (the face on its left is not known, the one on its right is) lies on the boundary of a hole. The third vertex of the missing face is inside the hole or on its boundary, so a known
label that is joined to `a` by known edges is a candidate only if it lies on this boundary. The token gives the boundary: the labels `w_2 … w_m` after `a → b`, then a field 0, then the candidates (six bits each);
if the first field is 0, there is no walk and all candidates stay.
* `stp`: at the vertex `y` the walk comes from `u` and goes on to `x`: `x` is the only label with `y → x` open and `x → y` known, or there is one more, and the known faces lead back from `u` to it (`fst`):
  then no known face at `y` lies in the hole.
* `hmk`: the labels that remain: the walk, and the labels of the other parity as long as no known face has labels of both parities (then the part of `a` and its antipode are not joined).
* `connB`: every even label from 4 on has a smaller even neighbour: the state consists of a connected part and its antipode. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)
namespace Ho

local notation "selb(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Bool) e t b
local notation "sela(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-- bit `64 y + x`: the dart `y → x` is open and `x → y` is known -/
def opn (K : Nat) : Nat := sub (Nat.shiftRight K 4096) K
/-- the first label of the known sector at `y` that ends with `u` -/
def fst (H y n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun u => u)
    (fun _ ih u => (fun w => seln(Nat.beq w 0, u, ih w)) (Nat.land (Nat.shiftRight H (Nat.add (Nat.mul 512 u) (Nat.mul 8 y))) 255)) n
/-- the labels `x` with `y → x` open and `x → y` known -/
def row (O y : Nat) : Nat := Nat.land (Nat.shiftRight O (Nat.mul 64 y)) 18446744073709551615
/-- the walk goes from `u` over `y` to `x` -/
def stp (O H u y x : Nat) : Bool :=
  (fun r p => selb(Nat.beq r p, true, Nat.beq r (Nat.lor p (Nat.shiftLeft 1 (fst H y 12 u))))) (row O y) (Nat.shiftLeft 1 x)
/-- the walk: `u → y` is its last dart, `U` its labels, `q` the rest of the fields; `k`: what follows with `U` and the fields after the 0, `f`: what follows if a step is wrong -/
def wlk (O H a b : Nat) (f : Ag) (k : Nat → Nat → Ag) (n : Nat) : Nat → Nat → Nat → Nat → Ag :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Ag) (fun _ _ _ _ => f)
    (fun _ ih u y U q => (fun x =>
      sela(Nat.beq x 0, sela(and2 (stp O H u y a) (stp O H y a b), k U (Nat.shiftRight q 6), f),
        (fun p => sela(and2 (Nat.beq (Nat.land U p) 0) (stp O H u y x), ih y x (Nat.lor U p) (Nat.shiftRight q 6), f)) (Nat.shiftLeft 1 x))) (Nat.land q 63)) n
/-- the bits `64 x + y` with `x + y` odd -/
def MIX : Nat := 0x5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa
/-- the odd labels, the even labels -/
def ODD : Nat := 0xaaaaaaaaaaaaaaaa
def EVEN : Nat := 0x5555555555555555
/-- the labels that may be the third vertex: the walk `U` and the labels that are not joined to `a` -/
def hmk (K a U : Nat) : Nat := Nat.lor U (seln(Nat.beq (Nat.land K MIX) 0, seln(Nat.beq (Nat.land a 1) 0, ODD, EVEN), 0))
/-- the fields `q` of a face token: `k` with the fields of the candidates and the candidates `S` that remain, or `f` -/
def hole (K H a b q S : Nat) (f : Ag) (k : Nat → Nat → Ag) : Ag :=
  sela(Nat.beq (Nat.land q 63) 0, k (Nat.shiftRight q 6) S,
    wlk (opn K) H a b f (fun U q => k q (Nat.land S (hmk K a U))) 32 a b (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) q)

/-- the even label `x` is no label or has a smaller even neighbour, for `x`, `x + 2`, …, `m` labels -/
def cbl (K G m : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih x => and2 (selb(Nat.beq (bit (lab G) x) 0, true, Nat.blt 0 (Nat.land (Nat.land (around K x) EVEN) (Nat.sub (Nat.shiftLeft 1 x) 1)))) (ih (Nat.add x 2))) m
/-- the labels 2, 3, 4 exist, and every even label from 4 on has a smaller even neighbour -/
def connB (K G : Nat) : Bool := and2 (Nat.beq (Nat.land (lab G) 31) 28) (cbl K G 30 4)
end Ho
end Lines.Gen
end
