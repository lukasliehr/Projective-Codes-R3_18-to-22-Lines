module

public import Lines.CertPairK

/-! # The test of a face from coarse to fine, Init only

A table with 128 x 128 parts has 129 * 8385 nodes, but a face is close to its bound in few places. Here a coarse table is evaluated first; `bad` has the highest bit of a lane where the node lies
inside the three intervals and is above the bound. The space of the tiles (level, place) is cut into regions, and a region is tested with a finer table only if one of the coarse nodes on its boundary
or inside is bad. `Tr` is the tree of these tests, with any number of tables one after the other.

Correct because every tile lies in one of the regions, and in a cell of every grid whose corners are nodes of this region: all corners of one of these cells pass. The coarse values are never compared with the fine ones. So every face
that the fine table accepts is accepted here.

The side tables of a region depend only on (levels, i), (levels, j), (levels, i + j): the kernel evaluates the terms `g a`, `g b`, `g c`, `iv ..` once for each of these, and a region itself costs five operations.
Nothing is forced: masks have equal lowest 64 bits, and numerals with equal lowest 64 bits get the same hash in the kernel. -/

@[expose] public noncomputable section
namespace Lines.Ctf
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (Sd Bk fl)
open Tammes.CertK.Row (T8 Rw fs b0)
open Lines.Pair (Fq Mq Rq side Af Tf)
set_option linter.unusedVariables false

/-- A tree of tests. It gets a number `e`, the bad nodes of the test before (highest bits of lanes), and answers whether all tiles in its region are settled.
`no`: nothing settles; `nd m m' l r`: two regions with the lanes `m`, `m'`, a region without a bad node is settled; `sh s m t`: only the lanes from the bit `s` on, `m` ones;
`st k t`: the test of the block `k`, its bad nodes go to `t` -/
inductive Tr where
  | no
  | nd (m m' : Nat) (l r : Tr)
  | sh (s m : Nat) (t : Tr)
  | st (k : Bk) (t : Tr)

/-- highest bit of a lane: the interval `f` meets the one of the neighbours of the node -/
def iv (f one hi : Nat) (k : Sd) : Nat := (fun p => Nat.land (Nat.land p (Nat.shiftLeft p 18)) hi) (fl f one k.R)
/-- the nodes of a block above the bound and inside of the intervals; `fu`: the lanes inside of the triangle (used for the third side only, so that the terms of the others are the same in all regions) -/
def bad (g0 g1 g2 : Sd → Nat) (D x0 x1 x2 : Nat) (k : Bk) : Nat :=
  Bk.rec (motive := fun _ => Nat) (fun a b c one hi fu =>
    Nat.land (Nat.add (Nat.add (g0 a) (Nat.mul D one)) (Nat.add (g1 b) (g2 c))) (Nat.land (iv x0 one hi a) (Nat.land (iv x1 one hi b) (iv x2 one fu c)))) k
/-- In `nd` the right part is not looked up if the left one has no bad node (then the right one has). -/
def tr (f : Bk → Nat) (T : Tr) : Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun m m' _ _ l r e => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (r e) true (Nat.beq (Nat.land e m') 0)) (l e)) (r e) (Nat.beq (Nat.land e m) 0))
    (fun s m _ t e => t (Nat.land (Nat.shiftRight e s) m))
    (fun k _ t _ => (fun e => Bool.rec (motive := fun _ => Bool) (t e) true (Nat.beq e 0)) (f k)) T
/-- one face with the tree `T` -/
def face (C : Rw) (t : Fq) (D x0 x1 x2 : Nat) (T : Tr) : Bool :=
  side C t.i t.bi fun g0 => side C t.j t.bj fun g1 => side C t.l t.bl fun g2 => tr (bad g0 g1 g2 D x0 x1 x2) T 0
/-! ## The tables of a case -/
/-- eight ordinary tables and four trees; a face with the table number 4, 5, 6, 7 uses a tree -/
structure TF where
  (T : T8) (a b c d : Tr)
def pickT (T : TF) (B : Nat) (f : Tr → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f T.d) (f T.c) (b0 B 1099511627776)) (Bool.rec (motive := fun _ => Bool) (f T.b) (f T.a) (b0 B 1099511627776)) (b0 B 2199023255552)
/-- `Pair.stF` with a tree -/
def stT (T : TF) (C : Rw) (S Y : Nat) (t : Fq) : Bool :=
  and2 (Nat.ble (Af S t) 65535) (and2 (Nat.ble 17179869184 (Tf S C.M t))
    (force (fs Y t.u) fun x0 => force (fs Y t.v) fun x1 => force (fs Y t.w) fun x2 => pickT T (Nat.shiftRight C.M t.m) (face C t (Nat.sub 51539607551 (Tf S C.M t)) x0 x1 x2)))
def stF (T : TF) (C : Rw) (S Y : Nat) (t : Fq) : Bool := Bool.rec (motive := fun _ => Bool) (stT T C S Y t) (Pair.stF T.T C S Y t) (b0 (Nat.shiftRight C.M t.m) 4398046511104)
def faces (T : TF) (C : Rw) (Y : Nat) (G : List Fq) (S : Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (stF T C S Y t) ih) G
/-- **the certificate `C` excludes the box `Z`**, `Y = salt Z s`; as `Pair.one`, with trees -/
def one (T : TF) (PT : List (Nat × Nat × Nat)) (P : Mq) (C : Rq) (Y : Nat) : Bool := and2 (Pair.total PT C P Y) (and2 (Pair.edges C.R P Y) (force (Pair.absS C.R P) (faces T C.R Y P.G)))
end Lines.Ctf
