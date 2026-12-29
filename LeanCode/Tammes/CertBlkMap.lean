module

public import Tammes.CertBlkK

/-! # The map of a triangulation for the block certificates, Init only

`mkMp N F EL` is the term that `one` uses for the triangulation with the code `F`; `EL` lists the edges `(x, y)`, `x < y`, in the order of the numbers of a certificate.
A data module states `P : Mp` as a literal, `P = mkMp N F EL` by `rfl`, and `mapOK N F EL = true` by `decide`. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Blk
open FaceK (and2)

/-- the numbers of the tree in their order -/
def leafs : List (L3 → Nat) :=
  [fun t => t.a.a.a, fun t => t.a.a.b, fun t => t.a.a.c, fun t => t.a.a.d, fun t => t.a.b.a, fun t => t.a.b.b, fun t => t.a.b.c, fun t => t.a.b.d,
   fun t => t.a.c.a, fun t => t.a.c.b, fun t => t.a.c.c, fun t => t.a.c.d, fun t => t.a.d.a, fun t => t.a.d.b, fun t => t.a.d.c, fun t => t.a.d.d,
   fun t => t.b.a.a, fun t => t.b.a.b, fun t => t.b.a.c, fun t => t.b.a.d, fun t => t.b.b.a, fun t => t.b.b.b, fun t => t.b.b.c, fun t => t.b.b.d,
   fun t => t.b.c.a, fun t => t.b.c.b, fun t => t.b.c.c, fun t => t.b.c.d, fun t => t.b.d.a, fun t => t.b.d.b, fun t => t.b.d.c, fun t => t.b.d.d,
   fun t => t.c.a.a, fun t => t.c.a.b, fun t => t.c.a.c, fun t => t.c.a.d, fun t => t.c.b.a, fun t => t.c.b.b, fun t => t.c.b.c, fun t => t.c.b.d,
   fun t => t.c.c.a, fun t => t.c.c.b, fun t => t.c.c.c, fun t => t.c.c.d, fun t => t.c.d.a, fun t => t.c.d.b, fun t => t.c.d.c, fun t => t.c.d.d,
   fun t => t.d.a.a, fun t => t.d.a.b, fun t => t.d.a.c, fun t => t.d.a.d, fun t => t.d.b.a, fun t => t.d.b.b, fun t => t.d.b.c, fun t => t.d.b.d,
   fun t => t.d.c.a, fun t => t.d.c.b, fun t => t.d.c.c, fun t => t.d.c.d, fun t => t.d.d.a, fun t => t.d.d.b, fun t => t.d.d.c, fun t => t.d.d.d]
def nth {α : Type} (z : α) : List α → Nat → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth z l i
def leaf (i : Nat) : L3 → Nat := nth (fun _ => 0) leafs i
/-- place of the edge `(x, y)` in the list -/
def pos (x y : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => Bool.rec (Nat.succ (pos x y l)) 0 (and2 (Nat.beq p.1 x) (Nat.beq p.2 y))
/-- number of the edge between `x` and `y` -/
def eid (EL : List (Nat × Nat)) (x y : Nat) : Nat := Bool.rec (pos y x EL) (pos x y EL) (Nat.blt x y)
def dir (x y : Nat) : Nat := Bool.rec 0 1 (Nat.blt x y)
def mkFc (EL : List (Nat × Nat)) (t : Nat × Nat × Nat) : Fc :=
  ⟨leaf (eid EL t.1 t.2.1), leaf (eid EL t.2.1 t.2.2), leaf (eid EL t.2.2 t.1), Nat.mul 24 (ix t.1 t.2.1), Nat.mul 24 (ix t.2.1 t.2.2), Nat.mul 24 (ix t.2.2 t.1),
    dir t.1 t.2.1, dir t.2.1 t.2.2, dir t.2.2 t.1⟩
def mkEc : Nat → List (Nat × Nat) → List Ec
  | _, [] => []
  | j, p :: l => ⟨leaf j, Nat.mul 15 p.1, Nat.mul 15 p.2, Nat.mul 24 (ix p.1 p.2)⟩ :: mkEc (Nat.succ j) l
def mkMp (N F : Nat) (EL : List (Nat × Nat)) : Mp := ⟨(dec (Nat.sub (Nat.mul 2 N) 4) F).map (mkFc EL), mkEc 0 EL⟩
/-- the side `x y` is in the list -/
def sideOK (N : Nat) (EL : List (Nat × Nat)) (x y : Nat) : Bool :=
  (fun p => and2 (Nat.blt x N) (and2 (Nat.beq p.1 (Nat.min x y)) (Nat.beq p.2 (Nat.max x y)))) (nth (0, 0) EL (eid EL x y))
def mapOK (N F : Nat) (EL : List (Nat × Nat)) : Bool :=
  and2 (Nat.ble EL.length 64) ((dec (Nat.sub (Nat.mul 2 N) 4) F).all fun t => and2 (sideOK N EL t.1 t.2.1) (and2 (sideOK N EL t.2.1 t.2.2) (sideOK N EL t.2.2 t.1)))
end Tammes.CertK.Blk
