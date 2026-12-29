module
public import Lines.Gen18K
public import Lines.Hole18K

/-! # The search for up to 25 lines with the walk around the hole, Init only

The engine of Lines/Gen18K.lean with a new token for the third vertex: after the kind and `a`, `b`, `c` (six bits each) comes ONE sequence of fields of six bits, `w_2 … w_m 0 c_1 c_2 …`: the walk around the
hole of the dart `a → b` (Lines/Hole18K.lean), a field 0, the candidates; first field 0: no walk, all candidates stay. 7 fields in the word of the kind 0, 7 + 10 in the two words of the kind 6, ten more in each
further word (`wide`). A new vertex gets the label `(c &&& 62) ||| (a &&& 1)`, so that all labels of one parity stay connected. With `clq = 1` every 3-cycle of the triangulation is a face: if a label other than
the third vertex at `b → a` is adjacent to `a` and `b`, only this label is a candidate. The states are the same (`Ag`), all other tokens mean the same as in Lines/Gen18K.lean. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)

local infixl:65 " +' " => Nat.add
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:60 " &' " => Nat.land
local infixl:55 " |' " => Nat.lor
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-- like `fresh`; the new label has the parity of `a` -/
def freshH (full K H Z G s al a b c fa fb : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit Z (64 +' a)) 0, sel(Nat.beq (bit Z (64 +' b)) 0, sel(Nat.beq al full, r,
    sel(Nat.beq (al &' 3 <<' (c &' 62)) 0, sel(Nat.beq (3 <<' (c &' 62) &' full) 0, f, force (c &' 62 |' a &' 1) fun c' => add K H Z (G |' 3 <<' (256 +' (c &' 62))) s a b c' 0 1 1 r), f)), r), r)
/-- the labels that are adjacent to `a` and `b`, without the third vertex at `b → a`; 0 if `clq = 0` -/
def tri3 (clq K H al a b : Nat) : Nat :=
  seln(Nat.beq clq 0, 0, sub (al &' (around K a &' around K b)) (1 <<' (H >>' (Nat.mul 512 a +' Nat.mul 8 b) &' 255)))
def face3H (p3 full K H Z G s al a b c q : Nat) (na nb fa fb x : Nat) (r f : Ag) : Ag :=
  Ho.hole K H a b q (seln(Nat.beq x 0, cand Z (last Z G a na) (last Z G b nb) fa fb, cand Z (last Z G a na) (last Z G b nb) fa fb &' x)) f fun q S =>
    kidsW (fun c r => sel(Nat.beq (around K c &' opp p3 K al a b) 0, add K H Z G s a b c 0 (Nat.xor 1 (bit nb c)) (Nat.xor 1 (bit na c)) r, r)) (sel(Nat.beq x 0, freshH full K H Z G s al a b c fa fb r f, r)) f 38 q S
def face2H (clq p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  force (tri3 clq K H al a b) fun x => face3H p3 full K H Z G s al a b c q (nearA K al a) (nearB K al b) (far K Z al a) (far K Z al b) x r f
def face1H (clq p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit K (Nat.mul 64 a +' b)) 0, sel(Nat.beq (bit K (Nat.mul 64 b +' a)) 0, f, face2H clq p3 full K H Z G s al a b c q r f), f)
def faceH (clq p3 full S q K H Z G s : Nat) (r : Ag) : Ag :=
  force (S >>' 3 &' 63) fun a => force (S >>' 9 &' 63) fun b => face1H clq p3 full K H Z G s (lab G) a b (S >>' 15 &' 63) q r (Ag.cons K H Z G s r)

def step3H (clq : Nat) (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 5, void C.few K H Z G s r, sel(Nat.beq k 6, force (wide S) fun q => faceH clq C.p3 C.full S q K H Z G s r, Ag.cons K H Z G s r))
def step2H (clq : Nat) (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 1, split C.D C.ds (S >>' 3 &' 63) K H Z G s r, sel(Nat.beq k 3, pay C.rd C.p0 C.dict C.B S K H Z G s r, step3H clq C S k K H Z G s r))
def step1H (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 4, sel(ok (S >>' 3 &' 2305843009213693951) K H Z G s, r, Ag.cons K H Z G s r), sel(Nat.beq k 2, clo C.D (S >>' 3 &' 63) (S >>' 9 &' 63) K H Z G s r, step2H clq C S k K H Z G s r))
def stepH (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (S &' 7) 0, faceH clq C.p3 C.full S (S >>' 21 &' 4398046511103) K H Z G s r, step1H clq C ok S (S &' 7) K H Z G s r)
/-- `f` tokens -/
def goH (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (S >>' 64) (stepH clq C ok (S &' 115792089237316195423570985008687907853269984665640564039457584007913129639935) K H Z G s r)) A) f
def runsH (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (goH clq C ok 50 S (Ag.cons K H Z G s r))) A) L
/-- all states of the agenda are connected -/
def connA (A : Ag) : Bool := Ag.rec (motive := fun _ => Bool) true (fun K _ _ G _ _ ih => and2 (Ho.connB K G) ih) A
/-- a unit: the states of `A` are connected, and the tokens `L` empty the agenda that starts with `A` -/
def unitH (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) (A : Ag) : Bool := and2 (connA A) (isNil (runsH clq C ok L A))
end Lines.Gen
end
