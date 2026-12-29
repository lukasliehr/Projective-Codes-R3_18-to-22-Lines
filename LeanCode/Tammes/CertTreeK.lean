module

public import Tammes.CertBlkTabK

/-! # From coarse to fine: a face is tested on 16 x 16 first, only the parts that fail on finer grids, Init only

The certificates are those of `Tammes/CertBlkK.lean`. A table is a tree `Tr`: `ev B t`: evaluate the nodes of the block `B`; if none fails, the part is done, otherwise go on with `t` and the
number `X` of the nodes that fail; `tst m t`: done if no node of the mask `m` fails; `sw t u`: the depths in two halves; `st a b c d`: the triangle of places in four. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2)
set_option linter.unusedVariables false

inductive Tr where
  | no
  | ev (B : Bk) (t : Tr)
  | tst (m : Nat) (t : Tr)
  | sw (t u : Tr)
  | st (a b c d : Tr)
def evT (h : Bk → Nat) (t : Tr) : Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun B _ ih _ => force (h B) fun X => Bool.rec (motive := fun _ => Bool) (ih X) true (Nat.beq X 0))
    (fun m _ ih X => Bool.rec (motive := fun _ => Bool) (ih X) true (Nat.beq (Nat.land X m) 0)) (fun _ _ i j X => and2 (i X) (j X))
    (fun _ _ _ _ i j k l X => and2 (i X) (and2 (j X) (and2 (k X) (l X)))) t
/-- the nodes of a block inside the three intervals that fail -/
def bad (g : Bk → Nat) (D f0 f1 f2 : Nat) (B : Bk) : Nat :=
  force (ins f0 f1 f2 B) fun I => Bool.rec (motive := fun _ => Nat) (Nat.land (Nat.add (g B) (Nat.mul D B.one)) I) 0 (Nat.beq I 0)
/-- `face` with a tree -/
def faceT (T : Tr) (E0 o0 E1 o1 E2 o2 m f0 f1 f2 : Nat) : Bool :=
  force (Nat.add (ab E0) (Nat.add (ab E1) (ab E2))) fun A => force (Nat.add m (Nat.mul 262144 A)) fun Y =>
  and2 (Nat.ble A 65535) (and2 (Nat.ble 17179869184 Y) (force (Nat.sub 51539607551 Y) fun D =>
    side E0 o0 fun g0 => side E1 o1 fun g1 => side E2 o2 fun g2 => evT (bad (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) D f0 f1 f2) T 0))
def pickT (Ts : List Tr) (f : Tr → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun L _ ih g => Nat.rec (motive := fun _ => Bool) (f L) (fun g _ => ih g) g) Ts
def facesT (Ts : List Tr) (e : L3) (Z : Nat) (f : Nat → Bool) (G : List Fc) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ s => f s) (fun t _ ih B s =>
    force (t.i e) fun E0 => force (t.j e) fun E1 => force (t.l e) fun E2 =>
    force (Nat.land (Nat.shiftRight Z t.u) 16777215) fun f0 => force (Nat.land (Nat.shiftRight Z t.v) 16777215) fun f1 => force (Nat.land (Nat.shiftRight Z t.w) 16777215) fun f2 =>
    force (Nat.land (Nat.shiftRight B 3) 34359738367) fun m =>
    and2 (pickT Ts (fun L => faceT L E0 t.o E1 t.p E2 t.r m f0 f1 f2) (Nat.land B 7)) (force (Nat.shiftRight B 38) fun B => force (Nat.add s m) fun s => ih B s)) G
/-- **the certificate `C` excludes the box `Z`**, as `one`, with trees as tables -/
def oneT (Ts : List Tr) (N : Nat) (P : Mp) (C : Ct) (Z : Nat) : Bool :=
  and2 (edges C.w C.e Z P.H) (facesT Ts C.e Z (total C.w N (Nat.sub (Nat.mul 2 N) 4)) P.G C.m 0)

/-! ### Kernel check of a tree -/
/-- a part of the tiles: depths between `i / n` and `(i + 1) / n`, places between `A / S` and `(A + 1) / S`; `d = 0` (upright triangle): `A0 + A1 + A2 = S - 1`, `d = 1`: `S - 2` -/
structure Rg where
  (i n S d A0 A1 A2 : Nat)
/-- all tiles -/
def top : Rg := ⟨0, 1, 1, 0, 0, 0, 0⟩
/-- a table: `K` levels and `K` parts, rows, rows of the neighbours, `K + 1 ≤ 2 ^ e` -/
structure Stg where
  K : Nat
  e : Nat
  l : List Nat
  r : List Nat
def sg (d A h i : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.mul (Nat.succ A) h) i) (Nat.add (Nat.mul A h) i) (Nat.beq d 0)
def re (d A h : Nat) (g : Nat → Nat) (i : Nat) : Nat := force (sg d A h i) g
def Rg.half (w : Rg) (j : Nat) : Rg := ⟨Nat.add (Nat.mul 2 w.i) j, Nat.mul 2 w.n, w.S, w.d, w.A0, w.A1, w.A2⟩
def is (j t : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq j t)
def Rg.sub (w : Rg) (j : Nat) : Rg :=
  Bool.rec (motive := fun _ => Rg)
    ⟨w.i, w.n, Nat.mul 2 w.S, Nat.sub 1 (is j 3), Nat.sub (Nat.succ (Nat.mul 2 w.A0)) (is j 0), Nat.sub (Nat.succ (Nat.mul 2 w.A1)) (is j 1), Nat.sub (Nat.succ (Nat.mul 2 w.A2)) (is j 2)⟩
    ⟨w.i, w.n, Nat.mul 2 w.S, is j 3, Nat.add (Nat.mul 2 w.A0) (is j 0), Nat.add (Nat.mul 2 w.A1) (is j 1), Nat.add (Nat.mul 2 w.A2) (is j 2)⟩ (Nat.beq w.d 0)
/-- the part consists of cells of the table -/
def fit (s : Stg) (w : Rg) : Bool := and2 (Nat.beq (Nat.mul w.n (Nat.div s.K w.n)) s.K) (Nat.beq (Nat.mul w.S (Nat.div s.K w.S)) s.K)
/-- the block `B` has the nodes of the part `w` in the table `s` -/
def rgOK (s : Stg) (w : Rg) (B : Bk) : Bool :=
  and2 (fit s w) (force (Nat.div s.K w.S) fun h => force (Nat.div s.K w.n) fun q => force (Nat.mul w.i q) fun k0 => force (Nat.succ h) fun n => force (cT n 0 n) fun L =>
  and2 (sdOK L (fun g => lv0 n s.e (re w.d w.A0 h g)) ((s.l.drop k0).take (Nat.succ q)) ((s.r.drop k0).take (Nat.succ q)) B.a)
  (and2 (sdOK L (fun g => lv1 n s.e (re w.d w.A1 h g)) ((s.l.drop k0).take (Nat.succ q)) ((s.r.drop k0).take (Nat.succ q)) B.b)
  (and2 (sdOK L (fun g => lv2 n s.e (re w.d w.A2 h g)) ((s.l.drop k0).take (Nat.succ q)) ((s.r.drop k0).take (Nat.succ q)) B.c)
  (and2 (Nat.beq B.one (on (Nat.mul (Nat.succ q) L))) (and2 (Nat.beq B.hi (Nat.mul 34359738368 B.one)) (Nat.beq B.fu (Nat.mul 34359869440 B.one)))))))
def ind (lo c i : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (and2 (Nat.ble lo i) (Nat.ble i (Nat.add lo c)))
/-- `m` has the lanes of the nodes of `v` in the block of the part `w`; `v` lies in `w` -/
def mkOK (s : Stg) (w v : Rg) (m : Nat) : Bool :=
  and2 (fit s v) (force (Nat.div s.K w.S) fun h => force (Nat.div s.K w.n) fun q => force (Nat.mul w.i q) fun k0 => force (Nat.succ h) fun n => force (cT n 0 n) fun L =>
  force (Nat.div s.K v.S) fun h' => force (Nat.div s.K v.n) fun q' => force (Nat.mul v.i q') fun k0' =>
  and2 (and2 (Nat.ble k0 k0') (Nat.ble (Nat.add k0' q') (Nat.add k0 q)))
  (and2 (and2 (Nat.ble (Nat.mul w.A0 h) (Nat.mul v.A0 h')) (and2 (Nat.ble (Nat.mul w.A1 h) (Nat.mul v.A1 h')) (Nat.ble (Nat.mul w.A2 h) (Nat.mul v.A2 h'))))
  (and2 (and2 (Nat.ble (Nat.mul (Nat.succ v.A0) h') (Nat.mul (Nat.succ w.A0) h)) (and2 (Nat.ble (Nat.mul (Nat.succ v.A1) h') (Nat.mul (Nat.succ w.A1) h)) (Nat.ble (Nat.mul (Nat.succ v.A2) h') (Nat.mul (Nat.succ w.A2) h))))
  (Nat.beq m (Nat.shiftLeft (Nat.land
    (lvs L (fun k => lv0 n s.e fun i => Nat.mul (ind k0' q' k) (ind (Nat.mul v.A0 h') h' (sg w.d w.A0 h i))) (((List.range (Nat.add k0 (Nat.succ q))).drop k0).take (Nat.succ q)))
    (Nat.land (lvs L (fun _ => lv1 n s.e fun i => ind (Nat.mul v.A1 h') h' (sg w.d w.A1 h i)) (((List.range (Nat.add k0 (Nat.succ q))).drop k0).take (Nat.succ q)))
      (lvs L (fun _ => lv2 n s.e fun i => ind (Nat.mul v.A2 h') h' (sg w.d w.A2 h i)) (((List.range (Nat.add k0 (Nat.succ q))).drop k0).take (Nat.succ q))))) 35)))))
/-- the tree is right for the part `w`: the tables are used in the order of the list, `cx`: table and part of the block that was evaluated last -/
def trOK (T : Tr) : List Stg → Option (Stg × Rg) → Rg → Bool :=
  Tr.rec (motive := fun _ => List Stg → Option (Stg × Rg) → Rg → Bool) (fun _ _ _ => true)
    (fun B _ ih ps _ w => List.rec (motive := fun _ => Bool) false (fun s ps _ => and2 (rgOK s w B) (ih ps (some (s, w)) w)) ps)
    (fun m _ ih ps cx w => and2 (Option.rec (motive := fun _ => Bool) false (fun c => mkOK c.1 c.2 w m) cx) (ih ps cx w))
    (fun _ _ a b ps cx w => and2 (a ps cx (w.half 0)) (b ps cx (w.half 1)))
    (fun _ _ _ _ a b c d ps cx w => and2 (a ps cx (w.sub 0)) (and2 (b ps cx (w.sub 1)) (and2 (c ps cx (w.sub 2)) (d ps cx (w.sub 3))))) T
end Tammes.CertK.Blk
