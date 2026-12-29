module
public import Lines.ForbidGK

/-! # Small forbidden maps: all vertices of a row at the same time, Init only

`lpVG` of `Lines/ForbidGK.lean` takes the vertices one after the other and for every vertex all degrees: about 40 operations for each pair. Here a vertex is a lane of 128 bits, and one operation works on all
vertices. A comparison leaves its result in bit 127 (`pos`: the positive part of a difference), a product with the number of corners (at most 15) takes four steps, one for each binary digit.
`vX`: the sum over the vertices of the smallest value over the possible degrees. -/

@[expose] public noncomputable section
namespace Lines.Forbid.V18
open Tammes.FaceK (and2 force)
open Lines.Forbid.G (wV pV edE edC)
set_option linter.unusedVariables false

/-! ### Lanes -/
/-- `m` digits 1 at the distance `P` -/
def rp (P m : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul P m)) 1) (Nat.sub (Nat.pow 2 P) 1)
/-- the digit 1 for each of `n` vertices -/
def one (n : Nat) : Nat := rp 128 n
/-- the lanes of `t` with bit 127, without this bit -/
def pos (I t : Nat) : Nat := Nat.land t (Nat.mul (Nat.land (Nat.shiftRight t 127) I) 170141183460469231731687303715884105727)
/-- 1 in the lanes with `b ≤ a` -/
def ge (I H a b : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.sub (Nat.add a H) b) 127) I

/-! ### 32 digits of `w` bits, spread to lanes of 128 bits -/
/-- the upper half of every block goes up by `s` places, `M` the lower halves -/
def hf (M s x : Nat) : Nat := Nat.add (Nat.land x M) (Nat.shiftLeft (Nat.sub x (Nat.land x M)) s)
/-- the lower halves of `m` blocks -/
def mL (q P m : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 q) 1) (rp P m)
def spr (w s x : Nat) : Nat :=
  hf (mL w 256 16) s (hf (mL (Nat.mul 2 w) 512 8) (Nat.mul 2 s) (hf (mL (Nat.mul 4 w) 1024 4) (Nat.mul 4 s) (hf (mL (Nat.mul 8 w) 2048 2) (Nat.mul 8 s) (hf (mL (Nat.mul 16 w) 4096 1) (Nat.mul 16 s) x))))

/-! ### The number of edges at every vertex -/
/-- the sums over the rows of 64 lanes -/
def eR (E : Nat) : Nat := Nat.mod (Nat.land (Nat.shiftRight (Nat.mul E (rp 40 64)) 2520) (mL 40 5120 32)) (Nat.sub (Nat.pow 2 4992) 1)
/-- the sums over the columns, two columns for a vertex -/
def eC (E : Nat) : Nat := spr 80 48 (Nat.add (Nat.land E (mL 40 80 32)) (Nat.land (Nat.shiftRight E 40) (mL 40 80 32)))
def eN (Z : Nat) : Nat := Nat.add (eR (edE Z)) (eC (edC Z))

/-! ### One degree -/
/-- the binary digit `j` of the numbers of corners, as a mask of 17 bits -/
def kb (I K j : Nat) : Nat := Nat.mul (Nat.land (Nat.shiftRight K j) I) 131071
/-- the product of `R` and `K` in all lanes -/
def pk (I K R : Nat) : Nat :=
  Nat.add (Nat.land R (kb I K 0)) (Nat.add (Nat.shiftLeft (Nat.land R (kb I K 1)) 1) (Nat.add (Nat.shiftLeft (Nat.land R (kb I K 2)) 2) (Nat.shiftLeft (Nat.land R (kb I K 3)) 3)))
/-- the largest of `a` and `b - c` -/
def mxL (I H a b c : Nat) : Nat := Nat.add a (pos I (Nat.sub (Nat.add b H) (Nat.add a c)))
/-- the smaller one -/
def mnL (I H a b : Nat) : Nat := Nat.sub a (pos I (Nat.sub (Nat.add a H) b))
/-- `s - w` and `w - s`, if positive -/
def rP (I H S w : Nat) : Nat := pos I (Nat.sub (Nat.add S H) (Nat.mul I w))
def rN (I H S w : Nat) : Nat := pos I (Nat.sub (Nat.add (Nat.mul I w) H) S)
def xP (I H K R lo hi x : Nat) : Nat := mxL I H (Nat.mul (pk I K R) lo) (Nat.mul (pk I K R) hi) (Nat.mul R x)
def xN (I H K R lo hi x : Nat) : Nat := mnL I H (Nat.mul (pk I K R) hi) (Nat.add (Nat.mul R x) (Nat.mul (pk I K R) lo))
/-- the value for the degree `d`, `A = 2^90 - 39 bits` -/
def vl (I H K S A lo hi d P w : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add A (Nat.mul K P)) (xP I H K (rP I H S w) lo hi (Nat.sub (Nat.mul d hi) 4117748322795520))) (xN I H K (rN I H S w) lo hi (Nat.sub 4117748322926592 (Nat.mul d lo)))
/-- the vertices that can have the degree `d`: `L` and `U` the smallest and the largest possible degree, `Q` the vertices with a known degree, `f`: a vertex of this degree is free -/
def va (I H L U Q d f : Nat) : Nat := Nat.land (ge I H (Nat.mul I d) L) (Nat.land (ge I H U (Nat.mul I d)) (Nat.lor Q (Nat.mul I f)))
/-- the smaller of `a` and `v`, where `m` allows it -/
def mna (I H a v m : Nat) : Nat := Nat.sub a (Nat.land (pos I (Nat.sub (Nat.add a H) v)) (Nat.mul m 170141183460469231731687303715884105727))
/-- one degree: its number, the degree, the largest number of points -/
def dg1 (I H K S A L U Q lo hi cw N j d m a : Nat) : Nat :=
  force (wV cw j) fun w => mna I H a (vl I H K S A lo hi d (pV cw j) w) (va I H L U Q d (Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 N d)))))
/-- all degrees of a family, written out -/
abbrev Vl := (Nat → Nat → Nat → Nat → Nat) → Nat → Nat

/-! ### All vertices -/
/-- the tests: `1 ≤ K`, `K ≤ 15`, `K ≤ L`; then the sum of the lanes -/
def vX3 (fd : Vl) (lo hi cw N I H K S L U Q : Nat) (KK : Nat → Bool) : Bool :=
  and2 (Nat.beq (ge I H K I) I) (and2 (Nat.beq (Nat.land K (Nat.mul I 15)) K) (and2 (Nat.beq (ge I H L K) I)
    (KK (Nat.mod (fd (dg1 I H K S (Nat.sub (Nat.mul I 1237940039285380274899124224) (Nat.mul K c39)) L U Q lo hi cw N) (Nat.mul I 85070591730234615865843651857942052864)) 340282366920938463463374607431768211455))))
/-- `Q`: 1 for a known degree -/
def vX2 (fd : Vl) (lo hi cw N I H K S D B Q : Nat) (KK : Nat → Bool) : Bool :=
  vX3 fd lo hi cw N I H K S (Nat.add D (Nat.land B (Nat.mul (Nat.sub I Q) 255))) (Nat.add D (Nat.mul (Nat.sub I Q) 255)) Q KK
def vX1 (fd : Vl) (lo hi cw N I H K S D B : Nat) (KK : Nat → Bool) : Bool := vX2 fd lo hi cw N I H K S D B (ge I H D I) KK
/-- the first `n` digits of `w` bits -/
def mk (w n X : Nat) : Nat := Nat.land X (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1)
/-- `n` vertices, `V` their weights (16 bits, more numbers may follow), `C`, `D` the numbers of the corners and the known degrees (8 bits), `Z` the darts -/
def vX (fd : Vl) (lo hi cw N C D Z n V : Nat) (KK : Nat → Bool) : Bool :=
  and2 (Nat.ble n 32) (vX1 fd lo hi cw N (one n) (Nat.mul (one n) 170141183460469231731687303715884105728) (spr 8 120 (mk 8 n C)) (spr 16 112 (mk 16 n V)) (spr 8 120 (mk 8 n D)) (eN Z) KK)
end Lines.Forbid.V18
