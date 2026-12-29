module
public import Lines.Gen18HK
public import Lines.Hole18RK

/-! # The search for up to 25 lines with the sharper walk, Init only

The engine of Lines/Gen18HK.lean, same tokens, with `holeR` in the place of `hole`: fewer candidates for the third vertex as long as the known part and its antipode are not joined. -/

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

def face3R (p3 full K H Z G s al a b c q : Nat) (na nb fa fb x : Nat) (r f : Ag) : Ag :=
  Ho.holeR K H a b q (seln(Nat.beq x 0, cand Z (last Z G a na) (last Z G b nb) fa fb, cand Z (last Z G a na) (last Z G b nb) fa fb &' x)) f fun q S =>
    kidsW (fun c r => sel(Nat.beq (around K c &' opp p3 K al a b) 0, add K H Z G s a b c 0 (Nat.xor 1 (bit nb c)) (Nat.xor 1 (bit na c)) r, r)) (sel(Nat.beq x 0, freshH full K H Z G s al a b c fa fb r f, r)) f 38 q S
def face2R (clq p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  force (tri3 clq K H al a b) fun x => face3R p3 full K H Z G s al a b c q (nearA K al a) (nearB K al b) (far K Z al a) (far K Z al b) x r f
def face1R (clq p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit K (Nat.mul 64 a +' b)) 0, sel(Nat.beq (bit K (Nat.mul 64 b +' a)) 0, f, face2R clq p3 full K H Z G s al a b c q r f), f)
def faceR (clq p3 full S q K H Z G s : Nat) (r : Ag) : Ag :=
  force (S >>' 3 &' 63) fun a => force (S >>' 9 &' 63) fun b => face1R clq p3 full K H Z G s (lab G) a b (S >>' 15 &' 63) q r (Ag.cons K H Z G s r)

def step3R (clq : Nat) (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 5, void C.few K H Z G s r, sel(Nat.beq k 6, force (wide S) fun q => faceR clq C.p3 C.full S q K H Z G s r, Ag.cons K H Z G s r))
def step2R (clq : Nat) (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 1, split C.D C.ds (S >>' 3 &' 63) K H Z G s r, sel(Nat.beq k 3, pay C.rd C.p0 C.dict C.B S K H Z G s r, step3R clq C S k K H Z G s r))
def step1R (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 4, sel(ok (S >>' 3 &' 2305843009213693951) K H Z G s, r, Ag.cons K H Z G s r), sel(Nat.beq k 2, clo C.D (S >>' 3 &' 63) (S >>' 9 &' 63) K H Z G s r, step2R clq C S k K H Z G s r))
def stepR (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (S &' 7) 0, faceR clq C.p3 C.full S (S >>' 21 &' 4398046511103) K H Z G s r, step1R clq C ok S (S &' 7) K H Z G s r)
/-- `f` tokens -/
def goR (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (S >>' 64) (stepR clq C ok (S &' 115792089237316195423570985008687907853269984665640564039457584007913129639935) K H Z G s r)) A) f
def runsR (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (goR clq C ok 50 S (Ag.cons K H Z G s r))) A) L
/-- a unit: the states of `A` are connected, and the tokens `L` empty the agenda that starts with `A` -/
def unitR (clq : Nat) (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) (A : Ag) : Bool := and2 (connA A) (isNil (runsR clq C ok L A))
end Lines.Gen
end
