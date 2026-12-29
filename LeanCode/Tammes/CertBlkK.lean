module

public import Tammes.CertBoxK
public import Tammes.CertFast

/-! # Box certificates in blocks of levels, Init only

The successor of `oneB` (CertBoxK). New: (1) the levels of a table are cut into blocks, and a block without a node inside the three intervals is skipped; (2) both bounds of a side
sit in one lane; (3) every face has its own grid; (4) the weights of the vertices and the multipliers of the edges have signs; (5) the test of a face is one closed term
of numerals, so the kernel evaluates equal faces of consecutive certificates only once; (6) the edges are the leaves of a tree of numerals, so nothing has to be cut out of a long number.

One operation on a number with `s` bytes costs the kernel about `2 us + .2 ns * s`, because all intermediate results stay in memory: only the number of lanes and of operations counts.

Lanes of 36 bits. An edge is a number: `|W|` (17 bits), `|b|` (14), `W ≥ 0` (1), `b ≥ 0` (1), `q ≥ 0` (1), `n` (14), `|q|` (14); `W = w u + w v + n0`, `b` for the direction from the
smaller to the larger label. Weights: 15 bits each, `w + 2^14`. Faces: 38 bits each, number of the grid (3), `m + 2^34` (35). -/

@[expose] public noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2)
set_option linter.unusedVariables false

/-- the packed tables of one side in one block; `R`: the intervals of the neighbours, `U + 2^18 (4095 - L)` in units of `1 / 1024` -/
structure Sd where
  (AU AL XU XL NU QU QL R : Nat)
/-- a block; `one`: 1 in every lane, `hi`: `2^35`, `fu`: `2^35 + 2^17` -/
structure Bk where
  (a b c : Sd) (one hi fu : Nat)
structure L1 where
  (a b c d : Nat)
structure L2 where
  (a b c d : L1)
/-- 64 numbers -/
structure L3 where
  (a b c d : L2)
/-- a certificate: weights, edges, faces -/
structure Ct where
  (w : Nat) (e : L3) (m : Nat)
/-- the value of a lane of `R`, from the row `r` with the extreme values of the neighbours -/
def rd (r i : Nat) : Nat :=
  Nat.add (Nat.min 4095 (Nat.div (Nat.sub (raw r i 7) 274877906944) 64)) (Nat.mul 262144 (Nat.sub 4095 (Nat.min 3072 (Nat.div (Nat.sub (Nat.add (raw r i 8) 63) 274877906944) 64))))
/-- a face: its edges, the places of their fields in the box, the directions (1: from the smaller to the larger label) -/
structure Fc where
  (i j l : L3 → Nat) (u v w o p r : Nat)
/-- an edge, the places of the weights of its ends and of its field in the box -/
structure Ec where
  (e : L3 → Nat) (x y u : Nat)

def sel (s : Bool) (P M : Nat) : Nat := Bool.rec (motive := fun _ => Nat) M P s
def eW (E : Nat) : Nat := Nat.land E 131071
def eb (E : Nat) : Nat := Nat.land (Nat.shiftRight E 17) 16383
def en (E : Nat) : Nat := Nat.land (Nat.shiftRight E 34) 16383
def eq (E : Nat) : Nat := Nat.shiftRight E 48
def bit (E p : Nat) : Bool := Nat.beq (Nat.land E p) p
/-- `f` gets `g + c * t`, or `g` if `c = 0` -/
def tm {α : Type} (c : Nat) (t g : Sd → Nat) (f : (Sd → Nat) → α) : α :=
  Bool.rec (motive := fun _ => α) (f fun k => Nat.add (g k) (Nat.mul c (t k))) (f g) (Nat.beq c 0)
/-- one side: `E` the edge, `o` the direction; `f` gets the packed function. Nothing is forced: the kernel remembers the values of closed terms like `eW 123`. -/
def side {α : Type} (E o : Nat) (f : (Sd → Nat) → α) : α :=
  tm (eb E) (fun k => Bool.rec (motive := fun _ => Nat) (sel (bit E 4294967296) k.XL k.XU) (sel (bit E 4294967296) k.XU k.XL) (Nat.beq o 1))
    (fun k => Nat.mul (eW E) (sel (bit E 2147483648) k.AU k.AL)) fun g =>
  tm (en E) (fun k => k.NU) g fun g => tm (eq E) (fun k => sel (bit E 8589934592) k.QU k.QL) g f
/-- the sum of the absolute values -/
def ab (E : Nat) : Nat := Nat.add (Nat.add (eW E) (eb E)) (Nat.add (en E) (eq E))

/-- the constant for the interval `f` -/
def cst (f : Nat) : Nat := Nat.add (Nat.sub 131072 (Nat.mod f 4096)) (Nat.mul 262144 (Nat.add 126977 (Nat.div f 4096)))
def fl (f one R : Nat) : Nat := Nat.add R (Nat.mul (cst f) one)
/-- one more interval; nothing to do if it is `0 .. 3072` -/
def an (f one R p : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.land p (fl f one R)) p (Nat.beq f 12582912)
/-- highest bit of a lane: the node lies inside the three intervals -/
def ins (f0 f1 f2 : Nat) (k : Bk) : Nat :=
  (fun p => Nat.land (Nat.land p (Nat.shiftLeft p 18)) k.hi) (an f0 k.one k.a.R (an f1 k.one k.b.R (an f2 k.one k.c.R k.fu)))
/-- all blocks; `D = 2^35 - 1 - M`, `M` the bound of the lanes -/
def loop (g : Bk → Nat) (D f0 f1 f2 : Nat) (L : List Bk) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun k _ ih =>
    Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (Nat.add (g k) (Nat.mul D k.one)) (ins f0 f1 f2 k)) 0) ih) ih (Nat.beq (ins f0 f1 f2 k) 0)) L

/-- one face with the table `L`; `m` the bound `+ 2^34` -/
def face (L : List Bk) (E0 o0 E1 o1 E2 o2 m f0 f1 f2 : Nat) : Bool :=
  force (Nat.add (ab E0) (Nat.add (ab E1) (ab E2))) fun A => force (Nat.add m (Nat.mul 262144 A)) fun T =>
  and2 (Nat.ble A 65535) (and2 (Nat.ble 17179869184 T) (force (Nat.sub 51539607551 T) fun D =>
    side E0 o0 fun g0 => side E1 o1 fun g1 => side E2 o2 fun g2 => loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) D f0 f1 f2 L))

/-- the table with the number `g` -/
def pick (Ts : List (List Bk)) (f : List Bk → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun L _ ih g => Nat.rec (motive := fun _ => Bool) (f L) (fun g _ => ih g) g) Ts

/-- the faces: `B` the rest of the bounds, `s` their sum so far -/
def faces (Ts : List (List Bk)) (e : L3) (Z : Nat) (f : Nat → Bool) (G : List Fc) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ s => f s) (fun t _ ih B s =>
    force (t.i e) fun E0 => force (t.j e) fun E1 => force (t.l e) fun E2 =>
    force (Nat.land (Nat.shiftRight Z t.u) 16777215) fun f0 => force (Nat.land (Nat.shiftRight Z t.v) 16777215) fun f1 => force (Nat.land (Nat.shiftRight Z t.w) 16777215) fun f2 =>
    force (Nat.land (Nat.shiftRight B 3) 34359738367) fun m =>
    and2 (pick Ts (fun L => face L E0 t.o E1 t.p E2 t.r m f0 f1 f2) (Nat.land B 7)) (force (Nat.shiftRight B 38) fun B => force (Nat.add s m) fun s => ih B s)) G

/-- `n0 + n x + q x^2 ≥ 0` for `x = t / 1024`, `V = w u + w v + 2^15`, `n0 = W - w u - w v` -/
def polAt (E V t : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul 1048576 (Nat.add V (sel (bit E 2147483648) 0 (eW E)))) (sel (bit E 8589934592) 0 (Nat.mul (eq E) (Nat.mul t t))))
    (Nat.add (Nat.mul 1048576 (Nat.add 32768 (sel (bit E 2147483648) (eW E) 0))) (Nat.add (Nat.mul (en E) (Nat.mul 1024 t)) (sel (bit E 8589934592) (Nat.mul (eq E) (Nat.mul t t)) 0)))
/-- the multiplier of an edge is not negative on the interval `f`: at once if `q ≥ 0` and `n0 ≥ 0`, otherwise tested at both ends -/
def edge1 (E V f : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (and2 (polAt E V (Nat.mod f 4096)) (polAt E V (Nat.div f 4096))) true
    (and2 (bit E 8589934592) (Nat.ble (Nat.add V (sel (bit E 2147483648) 0 (eW E))) (Nat.add 32768 (sel (bit E 2147483648) (eW E) 0))))
def edges (w : Nat) (e : L3) (Z : Nat) (H : List Ec) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => and2
    (force (t.e e) fun E => force (Nat.add (Nat.land (Nat.shiftRight w t.x) 32767) (Nat.land (Nat.shiftRight w t.y) 32767)) fun V =>
     force (Nat.land (Nat.shiftRight Z t.u) 16777215) fun f => edge1 E V f) ih) H

/-- sum of the weights `+ 2^14` -/
def sumW (w N : Nat) : Nat := Nat.rec 0 (fun u a => Nat.add a (Nat.land (Nat.shiftRight w (Nat.mul 15 u)) 32767)) N
/-- `sum m < 2 pi 2^16 sum w`, `s = sum (m + 2^34)` over `n` faces -/
def total (w N n s : Nat) : Bool :=
  force (sumW w N) fun a => force (Nat.mul N 16384) fun b =>
  Bool.rec (motive := fun _ => Bool)
    (Nat.blt (Nat.mul s 10000000000) (Nat.add (Nat.mul n 171798691840000000000) (Nat.mul 4117748322795520 (Nat.sub a b))))
    (Nat.blt (Nat.add (Nat.mul s 10000000000) (Nat.mul 4117748322926592 (Nat.sub b a))) (Nat.mul n 171798691840000000000)) (Nat.ble a b)
/-- the lists of the faces and edges of one triangulation -/
structure Mp where
  (G : List Fc) (H : List Ec)
/-- **the certificate `C` excludes the box `Z`** for the triangulation `P` with `N` vertices -/
def one (Ts : List (List Bk)) (N : Nat) (P : Mp) (C : Ct) (Z : Nat) : Bool :=
  and2 (edges C.w C.e Z P.H) (faces Ts C.e Z (total C.w N (Nat.sub (Nat.mul 2 N) 4)) P.G C.m 0)

/-- a step as `Stp` of CertBoxK -/
structure St where
  (g u v s cut : Nat) (C : Ct)
/-- `run` of CertBoxK with any test `one` of a certificate for a box -/
def run (one : Ct → Nat → Bool) (N n F : Nat) (A : List Nat) (l : List St) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun X X' => Nat.beq X X') (fun st _ ih X X' =>
    force (fld X (ix st.u st.v)) fun f =>
    force (Bool.rec (motive := fun _ => Nat) (high f st.cut) (low f st.cut) (Nat.beq st.s 1)) fun r =>
    force (Bool.rec (motive := fun _ => Nat) (low f st.cut) (high f st.cut) (Nat.beq st.s 1)) fun e =>
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (force (put X (ix st.u st.v) e) fun Z => one st.C Z) (force (putO X n F st.u st.v r A) fun Y => ih Y X'))
      (and2 (force (putO X n F st.u st.v e A) fun Z => one st.C Z) (force (put X (ix st.u st.v) r) fun Y => ih Y X')) (Nat.beq st.g 1))) l

end Tammes.CertK.Blk
