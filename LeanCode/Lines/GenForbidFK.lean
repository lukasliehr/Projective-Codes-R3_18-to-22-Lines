module
public import Lines.GenForbidK

/-! # Exit N of the search, fast form, Init only

The same data as in Lines/GenForbidK.lean: the table `PT` of the small maps and, for an exit, the number `j` of the small map, a bit for the mirror image and six bits for each vertex `v`: the label in the
state that belongs to `2 v`. Here the images of all labels `2 v` and `2 v + 1` are first written into one number (`both`: six bits for each label), so that a face costs three look-ups and no test of ranges:
the labels that the small map does not have get the images 62 and 63, which no state has.

The kernel hashes a numeral by its lowest 64 bits, and these are nearly equal for all small maps (the faces around the first vertex). So the faces are read from a numeral with another number in its lowest
64 bits for each exit (its place in `E`); this makes the exits about five times faster. -/

@[expose] public noncomputable section
namespace Lines.Forbid
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)
namespace Fa

/-- groups of `s` bits with the distance `2 s` (`s = 96, 48, 24, 12, 6`), 384 bits -/
def G4 : Nat := 0xffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffff
def G3 : Nat := 0xffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffff
def G2 : Nat := 0xffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff
def G1 : Nat := 0xfff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff
def G0 : Nat := 0x3f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f03f
/-- 32 fields of 12 bits with the value 1 -/
def O12 : Nat := 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001
/-- 32 fields of 6 bits with the value 62 -/
def F62 : Nat := 0xfbefbefbefbefbefbefbefbefbefbefbefbefbefbefbefbe
def gap (s M x : Nat) : Nat := Nat.land (Nat.lor x (Nat.shiftLeft x s)) M
/-- 32 fields of 6 bits: from the distance 6 to the distance 12 -/
def spread (L : Nat) : Nat := gap 6 G0 (gap 12 G1 (gap 24 G2 (gap 48 G3 (gap 96 G4 L))))
/-- the first `v` fields of `L`, then the value 62 -/
def cut (v L : Nat) : Nat := Nat.mod (Nat.lor (Nat.mod L (Nat.shiftLeft 1 (Nat.mul 6 v))) (Nat.shiftLeft F62 (Nat.mul 6 v))) (Nat.pow 2 192)
/-- the images of all labels: field `2 i`: `L i`, field `2 i + 1`: the opposite label; `S`: the fields `L i` with the distance 12 -/
def both (S : Nat) : Nat := Nat.lor S (Nat.shiftLeft (Nat.xor S O12) 6)
/-- the first `r` vertices have different images, none of them in `U` (bits at the even labels); `M`: the images without their lowest bits -/
def disF (r : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih M U => force (Nat.shiftLeft 1 (Nat.mod M 64)) fun p => and2 (Nat.beq (Nat.land U p) 0) (ih (Nat.shiftRight M 6) (Nat.lor U p))) r
/-- the faces are known in the state; `A`, `B` with the masks `MA`, `MB`: the images of the first two vertices, times 8 and times 512 (mirror image: times 512 and times 8) -/
def facF (A B MA MB L H : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih W => and2 (Nat.beq (Nat.mod (Nat.shiftRight H (Nat.add (Nat.land (Nat.shiftRight A (Nat.mul 6 (Nat.mod W 64))) MA) (Nat.land (Nat.shiftRight B (Nat.mul 6 (Nat.mod (Nat.shiftRight W 6) 64))) MB))) 256)
      (Nat.mod (Nat.shiftRight L (Nat.mul 6 (Nat.mod (Nat.shiftRight W 12) 64))) 64)) (ih (Nat.shiftRight W 18))) r
/-- the degrees are known in the state; `Q`: the images times 4 -/
def degF (Q G : Nat) (r : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih W => and2 (Nat.blt 0 (Nat.mod (Nat.shiftRight W 6) 16)) (and2 (Nat.beq (Nat.land (Nat.shiftRight G (Nat.land (Nat.shiftRight Q (Nat.mul 6 (Nat.mod W 64))) 252)) 15) (Nat.mod (Nat.shiftRight W 6) 16)) (ih (Nat.shiftRight W 10)))) r
/-- the faces and degrees of the small map `w`, above the number `j` -/
def salt (w j : Nat) : Nat := Nat.add (Nat.mul (Nat.shiftRight w 24) 18446744073709551616) j
/-- the small map `w` (`j`: any number; `m = 1`: its mirror image) is a part of the state, the vertex `v` is the label `L v` -/
def okF (j w m L H G : Nat) : Bool :=
  force (Nat.mod w 256) fun f => force (Nat.mod (Nat.shiftRight w 16) 256) fun v => force (cut v L) fun L => and2 (disF v (Nat.land L F62) 1)
    (force (salt w j) fun W => force (both (spread L)) fun L => and2
      (Bool.rec (motive := fun _ => Bool) (facF (Nat.mul 512 L) (Nat.mul 8 L) 32256 504 L H f (Nat.shiftRight W 64)) (facF (Nat.mul 8 L) (Nat.mul 512 L) 504 32256 L H f (Nat.shiftRight W 64)) (Nat.beq m 0))
      (degF (Nat.mul 4 L) G (Nat.mod (Nat.shiftRight w 8) 256) (Nat.shiftRight W (Nat.add 64 (Nat.mul 18 f)))))
end Fa
/-- the exits of a unit with the data `E`: type 3: a small map of the table `PT` (`len` of them); the others: `X` -/
def exitNF (PT len : Nat) (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (E t o K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (X E t o K H Z G s)
    (force (Nat.shiftRight E (Nat.mul 8 o)) fun e => force (Nat.mod e 32768) fun j => and2 (Nat.blt j len) (force (codeK PT j) fun w => Fa.okF (Nat.mod (Nat.add o 1) 18446744073709551616) w (Nat.mod (Nat.shiftRight e 15) 2) (Nat.shiftRight e 16) H G)) (Nat.beq t 3)
end Lines.Forbid
end
