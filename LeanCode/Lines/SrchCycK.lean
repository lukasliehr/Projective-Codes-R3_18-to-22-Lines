module
public import Lines.GenEndK

/-! # Exit J of the search: the surface is a sphere, Init only

A state is impossible if it contains a closed route `A` through known edges and a path `B` of known edges that leaves `A` on one side and comes back to `A` on the other side, without meeting `A` in between.
The data of an exit: `m` (5 bits) and `k` (5 bits): `A` has `m + 1` vertices, `B` has `k` vertices between its ends; `j` (5 bits): `B` ends at the vertex number `j` of `A`; two numbers of 7 bits that say how
the sides are seen; from the bit 32 on the labels, six bits each: `A`, starting with the first vertex of `B`, then `B` without its first vertex. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force and2)
namespace Cy

/-- the bits 0 and 4096 -/
def M2 : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
/-- the edge `x y` is known: a face at one of its two sides is known -/
def kn (K x y : Nat) : Bool := Nat.ble 1 (Nat.land (Nat.shiftRight K (Nat.add (Nat.mul 64 x) y)) M2)
/-- field number `q` -/
def fi (V q : Nat) : Nat := Nat.mod (Nat.shiftRight V (Nat.mul 6 q)) 64
/-- a path of `r` known edges from `x` through the labels `W`, all new and different (`U`: the labels that have been met) -/
def path (K : Nat) (cont : Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) cont (fun _ ih x U W => force (Nat.mod W 64) fun y => force (Nat.shiftLeft 1 y) fun p =>
    and2 (Nat.beq (Nat.land U p) 0) (and2 (kn K x y) (ih y (Nat.lor U p) (Nat.shiftRight W 6)))) r
def ne (x y : Nat) (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b false (Nat.beq x y)
/-- `n` known faces around a vertex (`R`: its third vertices) lead from `x` to `e`, not over `a` -/
def walk (R a e n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.beq x e) (fun _ ih x => force (Nat.land (Nat.shiftRight R (Nat.mul 8 x)) 255) fun y => ne y a (ih y)) n
/-- around the vertex `w` the neighbours come in the order `s`, `u`, `t`: known faces lead from one of them to the next -/
def side (H w c s u t : Nat) : Bool :=
  force (Nat.mod (Nat.shiftRight H (Nat.mul 512 w)) (Nat.pow 2 512)) fun R => force (Nat.shiftRight c 2) fun n => ne u s (ne u t
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (walk R u s n t) (walk R s t n u) (Nat.beq (Nat.mod c 4) 1)) (walk R t u n s) (Nat.beq (Nat.mod c 4) 0)))
def nx (m j : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.succ j) 0 (Nat.beq j m)
def pv (m j : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.pred j) m (Nat.beq j 0)
def fin (K H m V j c x y : Nat) : Bool := and2 (kn K x y) (and2 (Nat.beq y (fi V j)) (side H y c (fi V (nx m j)) x (fi V (pv m j))))
def body (K H m k j c1 c2 V a : Nat) : Bool :=
  and2 (Nat.ble 2 m) (and2 (Nat.ble j m) (path K (fun z U W => and2 (kn K z a) (and2 (side H a c1 z (fi V (Nat.succ m)) (fi V 1))
    (path K (fun x _ W => force (Nat.mod W 64) fun y => fin K H m V j c2 x y) k a U W))) m a (Nat.shiftLeft 1 a) (Nat.shiftRight V 6)))
def okJ (K H e : Nat) : Bool :=
  force (Nat.mod e 32) fun m => force (Nat.mod (Nat.shiftRight e 5) 32) fun k => force (Nat.mod (Nat.shiftRight e 32) (Nat.shiftLeft 1 (Nat.mul 6 (Nat.add (Nat.add m k) 2)))) fun V =>
    force (Nat.mod V 64) fun a => body K H m k (Nat.mod (Nat.shiftRight e 10) 32) (Nat.mod (Nat.shiftRight e 15) 128) (Nat.mod (Nat.shiftRight e 22) 128) V a
end Cy
/-- the exits of a unit with the data `E`: type 6: exit J; the others: `X` -/
def exitJ (X : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (E t o K H Z G s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (X E t o K H Z G s) (Cy.okJ K H (Nat.shiftRight E (Nat.mul 8 o))) (Nat.beq t 6)
end Lines.Gen
end
