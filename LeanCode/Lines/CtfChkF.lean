module

public import Lines.CtfF
public import Tammes.CertBlkTabK

/-! # The kernel check of a tree of tests, Init only

All tables are nested: `KK` levels and `MM` parts are common multiples. A tile has a place: a level and three parts, the same numbers on every table. A region `Rg` is a product of an interval of levels
and two intervals of parts (closed, in the units of `KK` and `MM`); a block `Bs` has the nodes of a table in such a product, also those outside of the triangle (their lanes are left out by the mask `fu`).
`Sh` is the shape of a tree: where the regions are cut, and the blocks. `wf`: the numbers of the tree are those of the shape. -/

@[expose] public noncomputable section
namespace Lines.Ctf
open Tammes.FaceK (force and2)
open Tammes.CertK (upN lwN)
open Tammes.CertK.Blk (Sd Bk rd on)
set_option linter.unusedVariables false

/-- a table: `K` levels, `m` parts, the rows, the rows with the extreme values of the neighbours -/
structure Gd where
  (K m : Nat) (l d : List Nat)
/-- the nodes with levels `k .. k + q` and places `i .. i + p`, `j .. j + r` -/
structure Bs where
  (k i j q p r : Nat)
structure Rg where
  (k0 k1 i0 i1 j0 j1 : Nat)
/-- `nd a c`: the region is cut at `c`, `a = 0`: levels, `1`: first place, `2`: second place; `lo a c`: only the part below `c` contains tiles; `sh s q`: the levels `s .. s + q` of the block;
`st g b`: the block `b` of the table number `g` -/
inductive Sh where
  | no
  | nd (a c : Nat) (l r : Sh)
  | lo (a c : Nat) (t : Sh)
  | sh (s q : Nat) (t : Sh)
  | st (g : Nat) (b : Bs) (t : Sh)

/-- the sum of `f x 2 ^ (b x)` for `x < n` -/
def pw (b : Nat) (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun x ih => Nat.add ih (Nat.shiftLeft (f x) (Nat.mul b x))) n
/-! ### One level: the value depends on the first place, the second, or the third -/
def lvA (p r i : Nat) (g : Nat → Nat) : Nat := pw (Nat.mul 36 (Nat.succ r)) (fun y => Nat.mul (g (Nat.add i y)) (pw 36 (fun _ => 1) (Nat.succ r))) (Nat.succ p)
def lvB (p r j : Nat) (g : Nat → Nat) : Nat := Nat.mul (pw 36 (fun z => g (Nat.add j z)) (Nat.succ r)) (pw (Nat.mul 36 (Nat.succ r)) (fun _ => 1) (Nat.succ p))
def lvC (p r c : Nat) (g : Nat → Nat) : Nat := force (pw 36 (fun s => g (Nat.sub c s)) (Nat.succ (Nat.add p r))) fun S =>
  pw (Nat.mul 36 (Nat.succ r)) (fun y => Nat.mod (Nat.shiftRight S (Nat.mul 36 y)) (Nat.pow 2 (Nat.mul 36 (Nat.succ r)))) (Nat.succ p)
/-- all levels -/
def lvK (k q w : Nat) (lv : (Nat → Nat) → Nat) (l : List Nat) (h : Nat → Nat → Nat) : Nat := pw (Nat.mul 36 w) (fun x => force (l.getD (Nat.add k x) 0) fun R => lv (h R)) (Nat.succ q)
def sdK (k q w : Nat) (lv : (Nat → Nat) → Nat) (l d : List Nat) (T : Sd) : Bool :=
  and2 (Nat.beq T.AU (lvK k q w lv l (upN 0))) (and2 (Nat.beq T.AL (lvK k q w lv l (lwN 1))) (and2 (Nat.beq T.XU (lvK k q w lv l (upN 2))) (and2 (Nat.beq T.XL (lvK k q w lv l (lwN 3)))
  (and2 (Nat.beq T.NU (lvK k q w lv l (upN 4))) (and2 (Nat.beq T.QU (lvK k q w lv l (upN 6))) (and2 (Nat.beq T.QL (lvK k q w lv l (lwN 7))) (Nat.beq T.R (lvK k q w lv d rd))))))))
def lanes (q p r : Nat) : Nat := Nat.mul (Nat.succ q) (Nat.mul (Nat.succ p) (Nat.succ r))
/-- the lanes inside of the triangle, `c = m - i - j` -/
def fuK (q p r c : Nat) : Nat := pw (Nat.mul 36 (Nat.mul (Nat.succ p) (Nat.succ r))) (fun _ => pw (Nat.mul 36 (Nat.succ r)) (fun y => pw 36 (fun z =>
  Bool.rec (motive := fun _ => Nat) 0 34359738368 (Nat.ble (Nat.add y z) c)) (Nat.succ r)) (Nat.succ p)) (Nat.succ q)
def oneK (n : Nat) (o h : Nat) : Bool := and2 (Nat.beq o (on n)) (Nat.beq h (Nat.mul 34359738368 o))
def bkK (m : Nat) (l d : List Nat) (k i j q p r : Nat) (B : Bk) : Bool :=
  Bk.rec (motive := fun _ => Bool) (fun a b c o h u =>
    and2 (sdK k q (Nat.mul (Nat.succ p) (Nat.succ r)) (lvA p r i) l d a) (and2 (sdK k q (Nat.mul (Nat.succ p) (Nat.succ r)) (lvB p r j) l d b)
    (and2 (force (Nat.sub m (Nat.add i j)) fun e => sdK k q (Nat.mul (Nat.succ p) (Nat.succ r)) (lvC p r e) l d c)
    (and2 (oneK (lanes q p r) o h) (force (Nat.min (Nat.sub m (Nat.add i j)) (Nat.add p r)) fun e => Nat.beq u (fuK q p r e)))))) B

/-! ### Regions -/
def Rg.low (w : Rg) (a c : Nat) : Rg :=
  Rg.rec (motive := fun _ => Rg) (fun k0 k1 i0 i1 j0 j1 => Nat.rec (motive := fun _ => Rg) ⟨k0, c, i0, i1, j0, j1⟩ (fun a _ => Nat.rec (motive := fun _ => Rg) ⟨k0, k1, i0, c, j0, j1⟩ (fun _ _ => ⟨k0, k1, i0, i1, j0, c⟩) a) a) w
def Rg.upp (w : Rg) (a c : Nat) : Rg :=
  Rg.rec (motive := fun _ => Rg) (fun k0 k1 i0 i1 j0 j1 => Nat.rec (motive := fun _ => Rg) ⟨c, k1, i0, i1, j0, j1⟩ (fun a _ => Nat.rec (motive := fun _ => Rg) ⟨k0, k1, c, i1, j0, j1⟩ (fun _ _ => ⟨k0, k1, i0, i1, c, j1⟩) a) a) w
/-- the interval `x0 .. x1` consists of parts of length `a`, and in these units it lies in `s .. s + n` -/
def al1 (a s n x0 x1 : Nat) : Bool :=
  and2 (Nat.beq (Nat.mul a (Nat.div x0 a)) x0) (and2 (Nat.beq (Nat.mul a (Nat.div x1 a)) x1) (and2 (Nat.blt (Nat.div x0 a) (Nat.div x1 a)) (and2 (Nat.ble s (Nat.div x0 a)) (Nat.ble (Nat.div x1 a) (Nat.add s n)))))
/-- the nodes of the block `b` of the table contain those of the cells of the region -/
def alK (KK MM : Nat) (G : Gd) (b : Bs) (w : Rg) : Bool :=
  and2 (al1 (Nat.div KK G.K) b.k b.q w.k0 w.k1) (and2 (al1 (Nat.div MM G.m) b.i b.p w.i0 w.i1) (al1 (Nat.div MM G.m) b.j b.r w.j0 w.j1))
/-- `v` for `lo ≤ x ≤ hi`, else 0 -/
def ite3 (lo hi x v : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 v (and2 (Nat.ble lo x) (Nat.ble x hi))
def msk (q p r k0 k1 i0 i1 j0 j1 : Nat) : Nat :=
  force (pw 36 (fun z => ite3 j0 j1 z 34359738368) (Nat.succ r)) fun a => force (pw (Nat.mul 36 (Nat.succ r)) (fun y => ite3 i0 i1 y a) (Nat.succ p)) fun b =>
  pw (Nat.mul 36 (Nat.mul (Nat.succ p) (Nat.succ r))) (fun x => ite3 k0 k1 x b) (Nat.succ q)
/-- `m` has the lanes of the nodes of the region in the block -/
def mskK (KK MM : Nat) (G : Gd) (b : Bs) (w : Rg) (m : Nat) : Bool :=
  force (Nat.sub (Nat.div w.k0 (Nat.div KK G.K)) b.k) fun k0 => force (Nat.sub (Nat.div w.k1 (Nat.div KK G.K)) b.k) fun k1 =>
  force (Nat.sub (Nat.div w.i0 (Nat.div MM G.m)) b.i) fun i0 => force (Nat.sub (Nat.div w.i1 (Nat.div MM G.m)) b.i) fun i1 =>
  force (Nat.sub (Nat.div w.j0 (Nat.div MM G.m)) b.j) fun j0 => force (Nat.sub (Nat.div w.j1 (Nat.div MM G.m)) b.j) fun j1 => Nat.beq m (msk b.q b.p b.r k0 k1 i0 i1 j0 j1)
/-- there is no tile above the cut: its two places would have a sum larger than 1 -/
def loK (MM : Nat) (w : Rg) (a c : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun a _ => Nat.rec (motive := fun _ => Bool) (Nat.ble MM (Nat.add c w.j0)) (fun _ _ => Nat.ble MM (Nat.add w.i0 c)) a) a

/-- the table number `g` -/
def gd (Gs : List Gd) (g : Nat) (f : Gd → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun G _ ih g => Nat.rec (motive := fun _ => Bool) (f G) (fun g _ => ih g) g) Gs g
/-- the tree `T` has the shape `S`; `G`, `b`: table and block of the test before -/
def wf (KK MM : Nat) (Gs : List Gd) (S : Sh) : Tr → Gd → Bs → Rg → Bool :=
  Sh.rec (motive := fun _ => Tr → Gd → Bs → Rg → Bool) (fun T _ _ _ => Tr.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) T)
    (fun a c _ _ x y T G b w => Tr.rec (motive := fun _ => Bool) false (fun m m' l r _ _ =>
      and2 (and2 (alK KK MM G b (w.low a c)) (mskK KK MM G b (w.low a c) m)) (and2 (and2 (alK KK MM G b (w.upp a c)) (mskK KK MM G b (w.upp a c) m'))
        (and2 (x l G b (w.low a c)) (y r G b (w.upp a c))))) (fun _ _ _ _ => false) (fun _ _ _ => false) T)
    (fun a c _ x T G b w => and2 (loK MM w a c) (x T G b (w.low a c)))
    (fun s q _ x T G b w => Tr.rec (motive := fun _ => Bool) false (fun _ _ _ _ _ _ => false) (fun e m t _ =>
      and2 (and2 (Nat.beq e (Nat.mul 36 (Nat.mul s (Nat.mul (Nat.succ b.p) (Nat.succ b.r))))) (Nat.beq m (Nat.sub (Nat.pow 2 (Nat.mul 36 (lanes q b.p b.r))) 1)))
        (and2 (Nat.ble (Nat.add s q) b.q) (and2 (alK KK MM G ⟨Nat.add b.k s, b.i, b.j, q, b.p, b.r⟩ w) (x t G ⟨Nat.add b.k s, b.i, b.j, q, b.p, b.r⟩ w)))) (fun _ _ _ => false) T)
    (fun g b _ x T _ _ w => Tr.rec (motive := fun _ => Bool) false (fun _ _ _ _ _ _ => false) (fun _ _ _ _ => false) (fun B t _ => gd Gs g fun G =>
      and2 (alK KK MM G b w) (and2 (and2 (Nat.ble (Nat.add b.k b.q) G.K) (and2 (Nat.ble (Nat.add b.i b.p) G.m) (Nat.ble (Nat.add b.j b.r) G.m)))
        (and2 (Bs.rec (motive := fun _ => Bool) (fun k i j q p r => bkK G.m G.l G.d k i j q p r B) b) (x t G b w)))) T) S
/-- the tables are nested -/
def nest (KK MM : Nat) (Gs : List Gd) : Bool := List.rec (motive := fun _ => Bool) true (fun G _ ih => and2 (and2 (Nat.beq (Nat.mul G.K (Nat.div KK G.K)) KK) (Nat.beq (Nat.mul G.m (Nat.div MM G.m)) MM)) ih) Gs
end Lines.Ctf
