module
public import Lines.ForbidFK

/-! # Small forbidden maps: blocks of rows and local tables, Init only

A block is a list of numbers `k, PT, E, W, W, …`: `PT` the small maps of the block, `E` the `k` tuples of shared numbers, then one row for every small map. A local table `P` of the search takes its small maps from the
blocks: `segF` compares the codes. -/

@[expose] public noncomputable section
namespace Lines.Forbid
open Tammes.FaceK (and2)
open Tammes.CertK.Blk (Bk)
set_option linter.unusedVariables false
/-- the block number `o, …, o + l - 1` of a long list -/
def cut (D : List Nat) (o l : Nat) : List Nat := (D.drop o).take l
def blkPT (B : List Nat) : Nat := B.tail.headD 0
/-- all tests of a block -/
def blkF (Bl : Bk) (tr : Tr) (pr : Rows.Sparse.Prices) (lo hi I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun k B _ => List.rec (motive := fun _ => Bool) false (fun PT B _ => List.rec (motive := fun _ => Bool) false (fun E Ws _ =>
    and2 (comsF Bl tr b E k) (rowsF Bl pr lo hi I ds b E k PT Ws 0)) B) B) B
/-- the small maps `a, a + 1, …` of `P` are the small maps `ix` of `Q` -/
def segF (P Q : Nat) (ix : List Nat) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun i _ ih a => and2 (Nat.beq (codeK P a) (codeK Q i)) (ih (Nat.succ a))) ix
/-- all numbers are smaller than `n` -/
def ltF (n : Nat) (ix : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun i _ ih => and2 (Nat.blt i n) ih) ix
end Lines.Forbid
