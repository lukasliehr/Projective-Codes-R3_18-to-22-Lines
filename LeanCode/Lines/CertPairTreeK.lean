module

public import Lines.CertPairK

/-! # Trees of boxes for paired certificates, Init only

A tree is a certificate for the whole box (`X`), or an exit into one of the boxes of a list (`L`), or a cut (`S`) of the interval of one edge `e` at `cut / 1024` into the part `a` and the part `o`.
The symmetries of the map are used in the cut: if some edge in the orbit of `e` under symmetries that preserve the box lies in the part `a`, it can be moved to `e`; otherwise all edges of the orbit are in
the part `o`. So `a` gets one new bound and `o` one for every edge of the orbit. `s = 1`: `a` is the part above the cut. -/

@[expose] public noncomputable section
namespace Lines.Pair
open Tammes.FaceK (force and2)
open Tammes.CertK (fld put low high)
open Tammes.CertK.Blk (nth)
open Tammes.CertK.Row (T8 salt)
set_option linter.unusedVariables false

inductive Tr where
  | X (C : Rq)
  | S (e s cut : Nat) (J : List Nat) (a o : Tr)
  | L (i : Nat)

/-- the entry `i` of a list of numbers with 8 bits -/
def im (P i : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul 8 i)) 255
/-- the box is preserved by the permutation `P` of the edges -/
def stab (X P E : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and2 (Nat.beq (fld X (im P i)) (fld X i)) ih) E
/-- the images of `e` under the symmetries with the numbers `J` get the interval `r` -/
def putA (X e r E nA : Nat) (AU : List (Nat × Nat)) (k : Nat → Bool) (J : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) k (fun j _ ih Z => and2 (Nat.blt j nA) (force (nth (0, 0) AU j).2 fun P => and2 (stab X P E) (force (put Z (im P e) r) ih))) J
/-- the first `E` fields of `X` lie in those of `Z`, compared one by one -/
def subI (f g : Nat) : Bool :=
  and2 (Nat.ble (Nat.mod g 4096) (Nat.mod f 4096))
    (Bool.rec (motive := fun _ => Bool) (and2 (Nat.ble (Nat.div f 4096) (Nat.div g 4096)) (Nat.blt (Nat.div f 4096) 3072)) true (Nat.beq (Nat.div g 4096) 3072))
def subX (X Z E : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and2 (subI (fld X i) (fld Z i)) ih) E
def run (one : Rq → Nat → Bool) (E nA nL : Nat) (AU : List (Nat × Nat)) (Ls : List Nat) (t : Tr) : Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Bool)
    (fun C X => one C (salt X C.R.M))
    (fun e s cut J _ _ iha iho X => and2 (and2 (Nat.blt cut 4096) (Nat.blt e E)) (force (fld X e) fun f =>
      and2 (force (put X e (Bool.rec (motive := fun _ => Nat) (low f cut) (high f cut) (Nat.beq s 1))) iha)
        (force (Bool.rec (motive := fun _ => Nat) (high f cut) (low f cut) (Nat.beq s 1)) fun r => force (put X e r) fun Z => putA X e r E nA AU iho J Z)))
    (fun i X => and2 (Nat.blt i nL) (force (nth 0 Ls i) fun Z => subX X Z E)) t

/-- the box without bounds -/
def rootQ : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add 12582912 (Nat.mul 16777216 (rootQ n))

/-! ## Symmetries: `V`: the images of the labels below `n`, `P`: the images of the edges -/
def tauN (n x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.sub x n) (Nat.add x n) (Nat.blt x n)
def ap (n V x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (tauN n (im V (Nat.sub x n))) (im V x) (Nat.blt x n)
def cod (x y z : Nat) : Nat := Nat.add x (Nat.add (Nat.mul 64 y) (Nat.mul 4096 z))
def sb1 (S c : Nat) : Nat := Nat.lor S (Nat.pow 2 c)
/-- one bit for each of the triples, their antipodes and all rotations -/
def fset (n : Nat) (l : List (Nat × Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun S => S) (fun t _ ih S =>
    force (sb1 (sb1 (sb1 S (cod t.1 t.2.1 t.2.2)) (cod t.2.1 t.2.2 t.1)) (cod t.2.2 t.1 t.2.1)) fun S =>
    force (tauN n t.2.1) fun x => force (tauN n t.1) fun y => force (tauN n t.2.2) fun z =>
    force (sb1 (sb1 (sb1 S (cod x y z)) (cod y z x)) (cod z x y)) fun S => ih S) l
def tb (S c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight S c) 1) 1
def autQ (n F : Nat) (EL : List (Nat × Nat)) (S V P : Nat) : Bool :=
  and2 (and2 ((List.range n).all fun x => Nat.blt (im V x) (Nat.mul 2 n)) (bits ((List.range n).map fun x => Nat.mod (im V x) n) 0 true).2)
    (and2 ((decQ (Nat.sub (Nat.mul 2 n) 2) F).all fun t => tb S (cod (ap n V t.1) (ap n V t.2.1) (ap n V t.2.2)))
      ((List.range EL.length).all fun i => and2 (Nat.blt (im P i) EL.length)
        ((fun p q => and2 (Nat.beq p.1 q.1) (Nat.beq p.2 q.2)) (nth (0, 0) EL (im P i)) (canQ n (ap n V (nth (0, 0) EL i).1) (ap n V (nth (0, 0) EL i).2)))))
/-- all symmetries of a list -/
def autsQ (n F : Nat) (EL : List (Nat × Nat)) (AU : List (Nat × Nat)) : Bool :=
  force (fset n (decQ (Nat.sub (Nat.mul 2 n) 2) F) 0) fun S => AU.all fun p => autQ n F EL S p.1 p.2
end Lines.Pair
