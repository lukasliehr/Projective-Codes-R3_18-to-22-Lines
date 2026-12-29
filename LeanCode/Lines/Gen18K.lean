module
public import Lines.GenExitK

/-! # The search for up to 25 lines: tokens with up to 37 candidates, Init only

The engine of Lines/GenK.lean with one more form of the token for the third vertex: a token of the kind 6 whose bit 63 is set has a third word with ten more candidates, and if also the bit 127 (the last bit of
the second word) is set, a fourth word with again ten more. The kinds of these words are 7 (nothing to do). A stream of tokens of Lines/GenK.lean means the same here. The states are the same (`Ag`), so all
theorems about states, exits and starts of Lines/Gen*.lean stay valid. The labels of a new face are literals (`force`), which saves the kernel some work. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force)

local infixl:65 " +' " => Nat.add
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:60 " &' " => Nat.land
local infixl:55 " |' " => Nat.lor
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-- like `kids`, with literal candidates -/
def kidsW (kid : Nat → Ag → Ag) (e f : Ag) (n : Nat) : Nat → Nat → Ag :=
  Nat.rec (motive := fun _ => Nat → Nat → Ag) (fun _ _ => f)
    (fun _ ih q S => sel(Nat.beq q 0, sel(Nat.beq S 0, e, f), force (q &' 63) fun c => kid c (ih (q >>' 6) (Nat.xor S (1 <<' c))))) n
def face2W (p3 full K H Z G s al a b c q : Nat) (na nb fa fb : Nat) (r f : Ag) : Ag :=
  kidsW (fun c r => sel(Nat.beq (around K c &' opp p3 K al a b) 0, add K H Z G s a b c 0 (Nat.xor 1 (bit nb c)) (Nat.xor 1 (bit na c)) r, r)) (fresh full K H Z G s al a b c fa fb r f) f 38 q (cand Z (last Z G a na) (last Z G b nb) fa fb)
def face1W (p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit K (Nat.mul 64 a +' b)) 0, sel(Nat.beq (bit K (Nat.mul 64 b +' a)) 0, f,
    face2W p3 full K H Z G s al a b c q (nearA K al a) (nearB K al b) (far K Z al a) (far K Z al b) r f), f)
def faceW (p3 full S q K H Z G s : Nat) (r : Ag) : Ag :=
  force (S >>' 3 &' 63) fun a => force (S >>' 9 &' 63) fun b => face1W p3 full K H Z G s (lab G) a b (S >>' 15 &' 63) q r (Ag.cons K H Z G s r)
/-- the candidates of a token of the kind 6: 7 in the first word, 10 in each of the others -/
def wide (S : Nat) : Nat :=
  S >>' 21 &' 4398046511103 |' (S >>' 67 &' 1152921504606846975) <<' 42 |' seln(Nat.beq (bit S 63) 0, 0, (S >>' 131 &' 1152921504606846975) <<' 102 |' seln(Nat.beq (bit S 127) 0, 0, (S >>' 195 &' 1152921504606846975) <<' 162))

def step3W (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 5, void C.few K H Z G s r, sel(Nat.beq k 6, force (wide S) fun q => faceW C.p3 C.full S q K H Z G s r, Ag.cons K H Z G s r))
def step2W (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 1, split C.D C.ds (S >>' 3 &' 63) K H Z G s r, sel(Nat.beq k 3, pay C.rd C.p0 C.dict C.B S K H Z G s r, step3W C S k K H Z G s r))
def step1W (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 4, sel(ok (S >>' 3 &' 2305843009213693951) K H Z G s, r, Ag.cons K H Z G s r), sel(Nat.beq k 2, clo C.D (S >>' 3 &' 63) (S >>' 9 &' 63) K H Z G s r, step2W C S k K H Z G s r))
def stepW (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (S &' 7) 0, faceW C.p3 C.full S (S >>' 21 &' 4398046511103) K H Z G s r, step1W C ok S (S &' 7) K H Z G s r)
/-- `f` tokens -/
def goW (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (S >>' 64) (stepW C ok (S &' 115792089237316195423570985008687907853269984665640564039457584007913129639935) K H Z G s r)) A) f
def runsW (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (goW C ok 50 S (Ag.cons K H Z G s r))) A) L
/-- a unit: the tokens `L` empty the agenda that starts with `A` -/
def unitW (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) (A : Ag) : Bool := isNil (runsW C ok L A)
end Lines.Gen
end
