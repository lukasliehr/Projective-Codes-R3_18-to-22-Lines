module

public import Tammes.CertBlkK
public import Tammes.CertFast

/-! # Kernel check of the tables in blocks, Init only

A block has `s` levels and all nodes `(i, j)`, `i + j < n`, of each of them. The numbers are put together by halving, so every number is copied only about `log2 n` times:
all intermediate results stay in memory. `segs n e s L l d a c`: the blocks `a .. a + c - 1` of `L` are the right ones for the rows `l` and the rows `d` of the neighbours (`n ≤ 2 ^ e`). -/

@[expose] public noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2)

/-- number of the lanes `(i, j)` with `a ≤ i < a + c`, if `a + c ≤ n` -/
def cT (n a c : Nat) : Nat := Nat.sub (Nat.mul c (Nat.sub n a)) (Nat.div (Nat.mul c (Nat.sub c 1)) 2)
/-- `1` in the lowest `k` lanes -/
def on (k : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 36 k)) 1) 68719476735
/-- the pieces `f i`, `a ≤ i < a + 2 ^ d`, `i < n`, one after the other; `cn a c`: number of lanes of `c` pieces from `a` on -/
def tree (n : Nat) (cn : Nat → Nat → Nat) (f : Nat → Nat) (d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => f a) (fun d ih a => force (Nat.add a (Nat.pow 2 d)) fun b =>
    Bool.rec (motive := fun _ => Nat) (ih a) (Nat.add (ih a) (Nat.shiftLeft (ih b) (Nat.mul 36 (cn a (Nat.pow 2 d))))) (Nat.blt b n)) d
def row (n e : Nat) (g : Nat → Nat) : Nat := tree n (fun _ c => c) g e 0
/-- one level: the node `(i, j)` has the value `g i`, `g j`, `g (n - 1 - i - j)` -/
def lv0 (n e : Nat) (g : Nat → Nat) : Nat := tree n (cT n) (fun i => Nat.mul (g i) (on (Nat.sub n i))) e 0
def lv1 (n e : Nat) (g : Nat → Nat) : Nat := force (row n e g) fun X => tree n (cT n) (fun i => Nat.land X (Nat.sub (Nat.pow 2 (Nat.mul 36 (Nat.sub n i))) 1)) e 0
def lv2 (n e : Nat) (g : Nat → Nat) : Nat := force (row n e fun i => force (Nat.sub (Nat.sub n 1) i) g) fun X => tree n (cT n) (fun i => Nat.shiftRight X (Nat.mul 36 i)) e 0
/-- several levels -/
def lvs (L : Nat) (h : Nat → Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun r _ ih => Nat.add (force r h) (Nat.shiftLeft ih (Nat.mul 36 L))) l

def sdOK (L : Nat) (lv : (Nat → Nat) → Nat) (l d : List Nat) (T : Sd) : Bool :=
  and2 (Nat.beq T.AU (lvs L (fun r => lv (upN 0 r)) l)) (and2 (Nat.beq T.AL (lvs L (fun r => lv (lwN 1 r)) l)) (and2 (Nat.beq T.XU (lvs L (fun r => lv (upN 2 r)) l))
  (and2 (Nat.beq T.XL (lvs L (fun r => lv (lwN 3 r)) l)) (and2 (Nat.beq T.NU (lvs L (fun r => lv (upN 4 r)) l)) (and2 (Nat.beq T.QU (lvs L (fun r => lv (upN 6 r)) l))
  (and2 (Nat.beq T.QL (lvs L (fun r => lv (lwN 7 r)) l)) (Nat.beq T.R (lvs L (fun r => lv (rd r)) d))))))))
def bOK (n e L : Nat) (l d : List Nat) (B : Bk) : Bool :=
  and2 (sdOK L (lv0 n e) l d B.a) (and2 (sdOK L (lv1 n e) l d B.b) (and2 (sdOK L (lv2 n e) l d B.c)
  (and2 (Nat.beq B.one (on (Nat.mul l.length L))) (and2 (Nat.beq B.hi (Nat.mul 34359738368 B.one)) (Nat.beq B.fu (Nat.mul 34359869440 B.one))))))
def seg (n e L s : Nat) (Bs : List Bk) : Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → List Nat → List Nat → Bool) (fun c _ _ => Nat.beq c 0) (fun B _ ih c l d =>
    Nat.rec (motive := fun _ => Bool) true (fun c _ => and2 (bOK n e L (l.take s) (d.take s) B) (ih c (l.drop s) (d.drop s))) c) Bs
def segs (n e s : Nat) (Bs : List Bk) (l d : List Nat) (a c : Nat) : Bool :=
  force (cT n 0 n) fun L => force (Nat.mul s a) fun x => seg n e L s (Bs.drop a) c (l.drop x) (d.drop x)
end Tammes.CertK.Blk
