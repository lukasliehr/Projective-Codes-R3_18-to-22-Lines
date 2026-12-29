module

public import Tammes.FaceTabK

/-! # Packed check of the certificates of single triangulations, Init only

The grid nodes `(k, i, j)`, `i + j ≤ m`, are the lanes (32 bits) of one number. For every table (`AL XU XL NU QU`) and every side `t` of a face there is one packed
number (`Pk`), computed from the rows of a table (`tbOK`). The function of a face is a sum of 12 products small number x packed table; one subtraction and one mask
compare all lanes with the bound of the face. Entries are stored as `off + U` and `off - L`, `off = 2 ^ 18`, so that everything is a natural number.

One certificate is one number: `N` fields of 10 bits (`a = -w`, the weights of the vertices are not positive), then `2 N - 4` fields of 32 bits (bounds of the faces, increased by
`off` times the sum of the absolute values of the coefficients), then for the pair `u < v` the field `v (v - 1) / 2 + u` of 31 bits: `n`, `q`, `|b|` (10 bits each) and 1 if
`b ≥ 0` for the dart `u v`. A triangulation is a number with 15 bits for every triple, first label lowest. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
set_option linter.unusedVariables false

/-! ### Packed tables -/
/-- the packed tables of one side -/
structure Pk where
  (AL XU XL NU QU : Nat)
/-- the packed tables of the three sides, the number with 1 in every lane -/
structure Tb where
  (a b c : Pk)
  one : Nat

/-- entries of a row: `off + U` or `off - L` -/
def up (c r i : Nat) : Nat := Int.toNat (Int.add 262144 (FaceK.nd r i (Nat.add 5 c)))
def lw (c r i : Nat) : Nat := Int.toNat (Int.sub 262144 (FaceK.nd r i (Nat.add 5 c)))
/-- `g 0, …, g (n - 1)` in `n` lanes, `g 0` lowest -/
def asc (g : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i s => Nat.add s (Nat.mul (g i) (Nat.pow 4294967296 i))) n
/-- `g (n - 1), …, g 0`, `g 0` highest -/
def desc (g : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i s => Nat.add (g i) (Nat.mul 4294967296 s)) n
/-- the blocks `i = 0, …, n - 1` of one level (block 0 lowest), block `i` has `n - i` lanes: `h i`, and the lanes after it -/
def blocks (n : Nat) (h : Nat → Nat) (c : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih i => Nat.add (h i) (Nat.mul (Nat.pow 4294967296 (Nat.sub n i)) (ih (Nat.succ i)))) c
/-- one level for the side 0: `g i` in all lanes of block `i`; side 1: `g j`; side 2: `g (m - i - j)` -/
def lev0 (n : Nat) (g : Nat → Nat) : Nat := force (asc (fun _ => 1) n) fun o => blocks n (fun i => Nat.mul (g i) (Nat.mod o (Nat.pow 4294967296 (Nat.sub n i)))) n 0
def lev1 (n : Nat) (g : Nat → Nat) : Nat := force (asc g n) fun o => blocks n (fun i => Nat.mod o (Nat.pow 4294967296 (Nat.sub n i))) n 0
def lev2 (n : Nat) (g : Nat → Nat) : Nat := force (desc g n) fun o => blocks n (fun i => Nat.div o (Nat.pow 4294967296 i)) n 0
/-- all levels, first row lowest; `w = 2 ^ (32 * lanes of a level)` -/
def levs (w : Nat) (h : Nat → Nat) (l : List Nat) : Nat := List.rec 0 (fun r _ ih => Nat.add (h r) (Nat.mul w ih)) l
def pkOf (lv : (Nat → Nat) → Nat) (w : Nat) (l : List Nat) : Pk where
  AL := levs w (fun r => lv (lw 1 r)) l
  XU := levs w (fun r => lv (up 2 r)) l
  XL := levs w (fun r => lv (lw 3 r)) l
  NU := levs w (fun r => lv (up 4 r)) l
  QU := levs w (fun r => lv (up 6 r)) l
/-- lanes of one level -/
def lanes (n : Nat) : Nat := Nat.div (Nat.mul n (Nat.succ n)) 2
def tbOf (n : Nat) (l : List Nat) : Tb :=
  force (Nat.pow 4294967296 (lanes n)) fun w => ⟨pkOf (lev0 n) w l, pkOf (lev1 n) w l, pkOf (lev2 n) w l, levs w (fun _ => lev0 n fun _ => 1) l⟩
def eqP (a b : Pk) : Bool := and2 (Nat.beq a.AL b.AL) (and2 (Nat.beq a.XU b.XU) (and2 (Nat.beq a.XL b.XL) (and2 (Nat.beq a.NU b.NU) (Nat.beq a.QU b.QU))))
/-- `T` consists of the packed tables of the rows `l`, `n = m + 1` -/
def tbOK (n : Nat) (l : List Nat) (T : Tb) : Bool :=
  and2 (eqP (tbOf n l).a T.a) (and2 (eqP (tbOf n l).b T.b) (and2 (eqP (tbOf n l).c T.c) (Nat.beq (tbOf n l).one T.one)))
/-- all entries lie between `-off` and `off` -/
def small (n : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => and2 (FaceK.all n fun i => FaceK.all 8 fun c => Nat.ble (Int.natAbs (FaceK.nd r i (Nat.add 5 c))) 262143) ih) l
/-- a list of 16 numbers as packed tables -/
def tbL (l : List Nat) : Tb :=
  ⟨⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0⟩, ⟨l.getD 5 0, l.getD 6 0, l.getD 7 0, l.getD 8 0, l.getD 9 0⟩,
   ⟨l.getD 10 0, l.getD 11 0, l.getD 12 0, l.getD 13 0, l.getD 14 0⟩, l.getD 15 0⟩

/-! ### One face -/
/-- One side: `W = a u + a v`, `e` the field of the edge, `o` the orientation of the dart; `f` gets the packed function and the sum of the coefficients -/
def sd {α : Type} (P : Pk) (W e o : Nat) (f : Nat → Nat → α) : α :=
  force (Nat.mod e 1024) fun n => force (Nat.mod (Nat.shiftRight e 10) 1024) fun q => force (Nat.mod (Nat.shiftRight e 20) 1024) fun b =>
  f (Nat.add (Nat.add (Nat.mul W P.AL) (Nat.mul n P.NU))
      (Nat.add (Nat.mul q P.QU) (Nat.mul b (Bool.rec (motive := fun _ => Nat) P.XL P.XU (Nat.beq (Nat.shiftRight e 30) o)))))
    (Nat.add (Nat.add W n) (Nat.add q b))

/-- all lanes of `S` are at most `M` -/
def le (one S M : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.mul (Nat.add 2147483648 M) one) S) (Nat.mul 2147483648 one)) (Nat.mul 2147483648 one)

/-! ### One triangulation -/
/-- the triples of a number -/
def dec (n : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => []) (fun _ ih F =>
    (Nat.mod F 32, Nat.mod (Nat.shiftRight F 5) 32, Nat.mod (Nat.shiftRight F 10) 32) :: ih (Nat.shiftRight F 15)) n
/-- the field of the edge `u v` and the orientation of the dart -/
def edge {α : Type} (E u v : Nat) (f : Nat → Nat → α) : α :=
  Bool.rec (motive := fun _ => α)
    (force (Nat.mod (Nat.shiftRight E (Nat.mul 31 (Nat.add (Nat.div (Nat.mul u (Nat.sub u 1)) 2) v))) 2147483648) fun e => f e 0)
    (force (Nat.mod (Nat.shiftRight E (Nat.mul 31 (Nat.add (Nat.div (Nat.mul v (Nat.sub v 1)) 2) u))) 2147483648) fun e => f e 1) (Nat.blt u v)
def wt (C u : Nat) : Nat := Nat.mod (Nat.shiftRight C (Nat.mul 10 u)) 1024

/-- The faces: `F` the rest of the triples, `B` the rest of the bounds, `m`, `a` the sums of the bounds and of the coefficients so far. -/
def faces (T : Tb) (N C E : Nat) (f : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ m a => f m a) (fun _ ih F B m a =>
    force (Nat.mod F 32) fun x => force (Nat.mod (Nat.shiftRight F 5) 32) fun y => force (Nat.mod (Nat.shiftRight F 10) 32) fun z =>
    and2 (and2 (Nat.blt x N) (and2 (Nat.blt y N) (Nat.blt z N))) (force (wt C x) fun wx => force (wt C y) fun wy => force (wt C z) fun wz =>
    edge E x y fun e0 o0 => sd T.a (Nat.add wx wy) e0 o0 fun S0 A0 =>
    edge E y z fun e1 o1 => sd T.b (Nat.add wy wz) e1 o1 fun S1 A1 =>
    edge E z x fun e2 o2 => sd T.c (Nat.add wz wx) e2 o2 fun S2 A2 =>
    force (Nat.mod B 4294967296) fun M => force (Nat.add A0 (Nat.add A1 A2)) fun A =>
    and2 (Nat.ble A 4095) (and2 (Nat.ble M 2147483647) (and2 (le T.one (Nat.add S0 (Nat.add S1 S2)) M)
      (ih (Nat.shiftRight F 15) (Nat.shiftRight B 32) (Nat.add m M) (Nat.add a A)))))) n

/-- sum of the weights -/
def sumW (C N : Nat) : Nat := Nat.rec 0 (fun u a => Nat.add a (wt C u)) N

/-- the certificate `C` excludes the triangulation `F` with `N` vertices: `∑ M - off ∑ A < - 2^17 π ∑ a` -/
def one (T : Tb) (N : Nat) (F C : Nat) : Bool :=
  force (Nat.shiftRight C (Nat.mul 10 N)) fun B => force (Nat.sub (Nat.mul 2 N) 4) fun n =>
  force (Nat.shiftRight B (Nat.mul 32 n)) fun E =>
  faces T N C E (fun m a => Nat.blt (Nat.add (Nat.mul m 10000000000) (Nat.mul 4117748322926592 (sumW C N))) (Nat.mul a 2621440000000000)) n F B 0 0

/-- a list of triangulations with their certificates -/
def alls (T : Tb) (N : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and2 (one T N x.1 x.2) ih) l

end Tammes.CertK
