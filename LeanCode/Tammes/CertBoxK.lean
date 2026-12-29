module

public import Tammes.CertKernel

/-! # Certificates with bounds for the edges, Init only

A box is a number with 24 bits for every pair `u < v` (field `v (v - 1) / 2 + u`): `lo + 4096 hi`, the coordinate `x` of the edge satisfies `lo ≤ 1024 x ≤ hi`;
`lo = 0` and `hi = 3072` mean no bound. One certificate (format of `CertKernel`) excludes a box: a lane counts only if for all three sides a neighbour of the node reaches the
interval of the side. For this there are two more packed tables per side: `U` the largest value of `x` at the neighbours (`off + U`), `L` the smallest (`off - L`).

A step `T` excludes the part of the box beyond a cut for one edge and improves the bound of all edges that correspond to it under the symmetries of the triangulation that
leave the box unchanged. A step `G` excludes the part where all these edges are beyond the cut and improves the bound of one of them. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
set_option linter.unusedVariables false

/-- packed largest and smallest values of one side -/
structure Dk where
  (U L : Nat)
structure Db where
  (a b c : Dk)
/-- all rows of `D` contain in the columns 7 and 8 the largest and smallest values of the neighbours in the rows of `l` -/
def dilCk (n r : Nat) (U L : Int) (j : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) true (and2 (FaceK.leI (FaceK.nd r j 7) U) (FaceK.leI L (FaceK.nd r j 8))) (Nat.blt j n)
def dilNode (n : Nat) (p r q d i : Nat) : Bool :=
  FaceK.forceI (FaceK.nd d i 7) fun U => FaceK.forceI (FaceK.nd d i 8) fun L =>
  let f := fun j => and2 (dilCk n p U L j) (and2 (dilCk n r U L j) (dilCk n q U L j))
  and2 (f (Nat.sub i 1)) (and2 (f i) (f (Nat.succ i)))
/-- `p` the row before, `l` the other rows; the first and the last row are their own neighbours -/
def dilOK (n : Nat) : Nat → List Nat → List Nat → Bool
  | p, r :: l, d :: D => and2 (FaceK.all n fun i => dilNode n p r (l.headD r) d i) (dilOK n r l D)
  | _, [], [] => true
  | _, _, _ => false

def dkOf (lv : (Nat → Nat) → Nat) (w : Nat) (l : List Nat) : Dk where
  U := levs w (fun r => lv (up 2 r)) l
  L := levs w (fun r => lv (lw 3 r)) l
def dbOf (n : Nat) (l : List Nat) : Db :=
  force (Nat.pow 4294967296 (lanes n)) fun w => ⟨dkOf (lev0 n) w l, dkOf (lev1 n) w l, dkOf (lev2 n) w l⟩
def eqD (a b : Dk) : Bool := and2 (Nat.beq a.U b.U) (Nat.beq a.L b.L)
def dbOK (n : Nat) (l : List Nat) (D : Db) : Bool := and2 (eqD (dbOf n l).a D.a) (and2 (eqD (dbOf n l).b D.b) (eqD (dbOf n l).c D.c))

/-! ### Boxes -/
def ix (u v : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.div (Nat.mul u (Nat.sub u 1)) 2) v) (Nat.add (Nat.div (Nat.mul v (Nat.sub v 1)) 2) u) (Nat.blt u v)
def fld (X j : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 24 j)) 16777216
/-- the field `j` becomes `v` -/
def put (X j v : Nat) : Nat :=
  Nat.add (Nat.mod X (Nat.pow 2 (Nat.mul 24 j))) (Nat.mul (Nat.pow 2 (Nat.mul 24 j)) (Nat.add v (Nat.mul 16777216 (Nat.shiftRight X (Nat.mul 24 (Nat.succ j))))))

/-- the highest bit of a lane is set if it is set in `A` or if the lane of `P` is at most `b` -/
def orLe (one P b A : Nat) : Nat := Nat.lor A (Nat.sub (Nat.mul (Nat.add 2147483648 b) one) P)
def orIf (c : Bool) (one P b A : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (orLe one P b A) A c
/-- the lanes that are left out because of the interval `f` of one side -/
def sMask (one : Nat) (D : Dk) (f A : Nat) : Nat :=
  force (Nat.mod f 4096) fun lo => force (Nat.div f 4096) fun hi =>
  orIf (Nat.beq hi 3072) one D.L (Nat.sub 262143 (Nat.mul 64 hi)) (orIf (Nat.beq lo 0) one D.U (Nat.add 262143 (Nat.mul 64 lo)) A)
/-- every lane of `S` is at most `M` or is left out by `A` -/
def leB (one S M A : Nat) : Bool := Nat.beq (Nat.land (orLe one S M A) (Nat.mul 2147483648 one)) (Nat.mul 2147483648 one)

/-- as `faces`, in the box `Z` -/
def facesB (T : Tb) (D : Db) (N C E Z : Nat) (f : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ m a => f m a) (fun _ ih F B m a =>
    force (Nat.mod F 32) fun x => force (Nat.mod (Nat.shiftRight F 5) 32) fun y => force (Nat.mod (Nat.shiftRight F 10) 32) fun z =>
    and2 (and2 (Nat.blt x N) (and2 (Nat.blt y N) (Nat.blt z N))) (force (wt C x) fun wx => force (wt C y) fun wy => force (wt C z) fun wz =>
    edge E x y fun e0 o0 => sd T.a (Nat.add wx wy) e0 o0 fun S0 A0 =>
    edge E y z fun e1 o1 => sd T.b (Nat.add wy wz) e1 o1 fun S1 A1 =>
    edge E z x fun e2 o2 => sd T.c (Nat.add wz wx) e2 o2 fun S2 A2 =>
    force (Nat.mod B 4294967296) fun M => force (Nat.add A0 (Nat.add A1 A2)) fun A =>
    and2 (Nat.ble A 4095) (and2 (Nat.ble M 2147483647) (and2 (leB T.one (Nat.add S0 (Nat.add S1 S2)) M
        (sMask T.one D.a (fld Z (ix x y)) (sMask T.one D.b (fld Z (ix y z)) (sMask T.one D.c (fld Z (ix z x)) 0))))
      (ih (Nat.shiftRight F 15) (Nat.shiftRight B 32) (Nat.add m M) (Nat.add a A)))))) n

/-- the certificate `C` excludes the box `Z` for the triangulation `F` -/
def oneB (T : Tb) (D : Db) (N : Nat) (F C Z : Nat) : Bool :=
  force (Nat.shiftRight C (Nat.mul 10 N)) fun B => force (Nat.sub (Nat.mul 2 N) 4) fun n =>
  force (Nat.shiftRight B (Nat.mul 32 n)) fun E =>
  facesB T D N C E Z (fun m a => Nat.blt (Nat.add (Nat.mul m 10000000000) (Nat.mul 4117748322926592 (sumW C N))) (Nat.mul a 2621440000000000)) n F B 0 0

/-! ### Symmetries -/
/-- the image of a label; 5 bits each -/
def pm (p u : Nat) : Nat := Nat.mod (Nat.shiftRight p (Nat.mul 5 u)) 32
/-- the permutation `p` leaves the box unchanged -/
def stab (X p : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih F =>
    force (Nat.mod F 32) fun x => force (Nat.mod (Nat.shiftRight F 5) 32) fun y => force (Nat.mod (Nat.shiftRight F 10) 32) fun z =>
    force (pm p x) fun px => force (pm p y) fun py => force (pm p z) fun pz =>
    and2 (Nat.beq (fld X (ix px py)) (fld X (ix x y))) (and2 (Nat.beq (fld X (ix py pz)) (fld X (ix y z)))
      (and2 (Nat.beq (fld X (ix pz px)) (fld X (ix z x))) (ih (Nat.shiftRight F 15))))) n
/-- the value `r` for the edge `u v` and for its images under the symmetries `A` that leave the box `X` unchanged -/
def putO (X n F u v r : Nat) (A : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (put X (ix u v) r) (fun p _ ih => Bool.rec (motive := fun _ => Nat) ih (put ih (ix (pm p u) (pm p v)) r) (stab X p n F)) A

/-- all labels are less than `N` -/
def labOK (N n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih F =>
    and2 (Nat.blt (Nat.mod F 32) N) (and2 (Nat.blt (Nat.mod (Nat.shiftRight F 5) 32) N) (and2 (Nat.blt (Nat.mod (Nat.shiftRight F 10) 32) N) (ih (Nat.shiftRight F 15))))) n
/-- `u v` is a side of one of the triples -/
def dartF (u v n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ ih F =>
    force (Nat.mod F 32) fun a => force (Nat.mod (Nat.shiftRight F 5) 32) fun b => force (Nat.mod (Nat.shiftRight F 10) 32) fun c =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (Nat.shiftRight F 15)) true
      (and2 (Nat.beq u c) (Nat.beq v a))) true (and2 (Nat.beq u b) (Nat.beq v c))) true (and2 (Nat.beq u a) (Nat.beq v b))) n
/-- the box without bounds -/
def rootOK (N X : Nat) : Bool := FaceK.all (Nat.div (Nat.mul N (Nat.sub N 1)) 2) fun j => Nat.beq (fld X j) 12582912

/-- `g = 1`: step `G`, otherwise `T`; the edge `u v`; `s = 1`: the part `≤ cut` is retained, otherwise the part `≥ cut`; the certificate -/
structure Stp where
  (g u v s cut C : Nat)
def low (f cut : Nat) : Nat := Nat.add (Nat.mod f 4096) (Nat.mul 4096 cut)
def high (f cut : Nat) : Nat := Nat.add cut (Nat.mul 4096 (Nat.div f 4096))
/-- The steps lead from the box `X` to the box `X'`. `n = 2 N - 4`. -/
def run (T : Tb) (D : Db) (N n F : Nat) (A : List Nat) (l : List Stp) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun X X' => Nat.beq X X') (fun st _ ih X X' =>
    force (fld X (ix st.u st.v)) fun f =>
    force (Bool.rec (motive := fun _ => Nat) (high f st.cut) (low f st.cut) (Nat.beq st.s 1)) fun r =>
    force (Bool.rec (motive := fun _ => Nat) (low f st.cut) (high f st.cut) (Nat.beq st.s 1)) fun e =>
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (force (put X (ix st.u st.v) e) fun Z => oneB T D N F st.C Z) (force (putO X n F st.u st.v r A) fun Y => ih Y X'))
      (and2 (force (putO X n F st.u st.v e A) fun Z => oneB T D N F st.C Z) (force (put X (ix st.u st.v) r) fun Y => ih Y X')) (Nat.beq st.g 1))) l

/-- `x y z` is one of the triples of `F`, up to rotation -/
def memF (x y z : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ ih F =>
    force (Nat.mod F 32) fun a => force (Nat.mod (Nat.shiftRight F 5) 32) fun b => force (Nat.mod (Nat.shiftRight F 10) 32) fun c =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (Nat.shiftRight F 15)) true
      (and2 (Nat.beq x c) (and2 (Nat.beq y a) (Nat.beq z b)))) true (and2 (Nat.beq x b) (and2 (Nat.beq y c) (Nat.beq z a)))) true
      (and2 (Nat.beq x a) (and2 (Nat.beq y b) (Nat.beq z c)))) n
/-- `p` maps the triples of `F` to triples, with the opposite orientation if `s = 1`; `F0` all triples, `F` the rest -/
def autF (p s n F0 : Nat) (k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih F =>
    force (pm p (Nat.mod F 32)) fun x => force (pm p (Nat.mod (Nat.shiftRight F 5) 32)) fun y => force (pm p (Nat.mod (Nat.shiftRight F 10) 32)) fun z =>
    and2 (Bool.rec (motive := fun _ => Bool) (memF x y z n F0) (memF y x z n F0) (Nat.beq s 1)) (ih (Nat.shiftRight F 15))) k
/-- a symmetry: the permutation `p`, its inverse `q`, `s = 1` for reflections -/
def autOK (N n F : Nat) (p q s : Nat) : Bool :=
  and2 (FaceK.all N fun i => and2 (Nat.blt (pm q i) N) (and2 (Nat.blt (pm p i) N) (Nat.beq (pm p (pm q i)) i))) (autF p s n F n F)
def autsOK (N n F : Nat) (A : List (Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => and2 (autOK N n F a.1 a.2.1 a.2.2) ih) A

end Tammes.CertK
