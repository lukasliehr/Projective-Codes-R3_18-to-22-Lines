module

public import Lines.CertPairTreeK

/-! # Renumbering of antipodal triangulations: tests of the kernel, Init only -/

@[expose] public noncomputable section
namespace Lines.Pair
open Tammes.FaceK (force and2)
open Tammes.CertK (fld)

/-- the labels of all triples are below `2 n` -/
def labQ (n F : Nat) : Bool := (decQ (Nat.sub (Nat.mul 2 n) 2) F).all fun t => and2 (Nat.blt t.1 (Nat.mul 2 n)) (and2 (Nat.blt t.2.1 (Nat.mul 2 n)) (Nat.blt t.2.2 (Nat.mul 2 n)))
/-- the images `V` of the labels below `n` belong to a permutation that commutes with the antipodes; `W` is its inverse -/
def permQ (n V W : Nat) : Bool := (List.range n).all fun x => and2 (Nat.blt (im V x) (Nat.mul 2 n)) (and2 (Nat.blt (im W x) (Nat.mul 2 n)) (and2 (Nat.beq (ap n W (im V x)) x) (Nat.beq (ap n V (im W x)) x)))
/-- `V` maps the triples of `F` to triples of `G` or their antipodes -/
def mapsQ (n F G V : Nat) : Bool :=
  force (fset n (decQ (Nat.sub (Nat.mul 2 n) 2) G) 0) fun S => (decQ (Nat.sub (Nat.mul 2 n) 2) F).all fun t => tb S (cod (ap n V t.1) (ap n V t.2.1) (ap n V t.2.2))
/-- `V`: from the labels of `F` to those of `G`, `W`: back -/
def isoQ (n F G V W : Nat) : Bool := and2 (Nat.ble n 32) (and2 (and2 (labQ n F) (labQ n G)) (and2 (permQ n V W) (and2 (mapsQ n F G V) (mapsQ n G F W))))
end Lines.Pair
