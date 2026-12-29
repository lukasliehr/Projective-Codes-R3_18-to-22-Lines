module
public import Lines.Gen18HK
public import Lines.Gen18LenK
public import Lines.GenForbidFK
public import Lines.SrchFamK
public import Lines.SrchDoneK
public import Lines.SrchCycK

/-! # A family of classes, the same for all numbers of lines, Init only

`FamD`: the numbers of a family. `FamD.Un`: a unit below the root star number `r`. `Dv F No Ok r i`: the item `i` is finished below the root star number `r`: a state, because a unit finishes it, or a small map,
because it does not occur (`No`) or is a finished state. The modules of the batches and the joins prove statements `Dv …` and need no Mathlib; the theorem `Dv.sound` of Lines/Fam18.lean says what they mean.
All batches of a family use one dictionary of stars that do not occur; it is ordered by the number of the root star, so below the star number `r` the first `cnt r` entries are allowed. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force)

/-- the numbers of a family: `n` lines, largest degree `D`, all labels `full`, `few = 2 ^ (2 n)`, the rules `clq` and `p3`, the degrees `ds`, the degree `d` of the root, rooms and numbers at the start `Z`, `G`;
`w lo rg TB S`: the classes (Lines/SrchFamK.lean); `debt bud cap`: exit L (Lines/Gen18LenK.lean); `dict`: the stars that do not occur, 64 bits each; `rk`: 16 bits for every root star, the number of allowed entries -/
structure FamD where
  n : Nat
  D : Nat
  full : Nat
  few : Nat
  clq : Nat
  p3 : Nat
  ds : List Nat
  d : Nat
  Z : Nat
  G : Nat
  w : Nat
  lo : Nat
  rg : Nat
  TB : Nat
  S : Nat
  debt : Nat
  bud : Nat
  cap : Nat
  dict : Nat
  rk : Nat

namespace FamD
/-- the number of allowed entries below the root star number `r` -/
def cnt (F : FamD) (r : Nat) : Nat := Nat.mod (Nat.shiftRight F.rk (Nat.mul 16 r)) 65536
/-- the dictionary below the root star number `r` -/
def dc (F : FamD) (r : Nat) : Nat := Nat.mod F.dict (Nat.shiftLeft 1 (Nat.mul 64 (cnt F r)))
/-- the class with the dictionary `dict`: no prices, a star of the dictionary does not occur -/
def cl (F : FamD) (dict : Nat) : Cls := ⟨F.full, F.few, F.D, 0, F.ds, dict, F.p3, 16, 0⟩
/-- the exits: J, C, N with the first `k` small maps of `P`, L -/
def ex (F : FamD) (P k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  exitJ (exitF F.w (Nat.add F.n 1) F.lo F.rg F.TB F.S (Lines.Forbid.exitNF P k (W.exitL F.debt F.bud F.cap)))
/-- the unit with the tokens `t`, the data `E` of the exits and the complete maps `M` finishes `A`, if the states `cs` are finished -/
def Un (F : FamD) (r P k M len E : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool :=
  force (dc F r) fun dict => unitH F.clq (cl F dict) (okT F.n F.full M len E cs (ex F P k E)) t A
end FamD

/-- a state or a small map -/
inductive It where
  | st (A : Ag) : It
  | sm (w : Nat) : It

/-- **finished below the root star number `r`**; `No`: small maps that do not occur, `Ok`: complete maps that are allowed -/
inductive Dv (F : FamD) (No Ok : Nat → Prop) : Nat → It → Prop where
  | unit {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag} (u : F.Un r P k M len E cs t A = true) (ms : ∀ m, m < len → Ok (mapF F.n M m))
      (tb : ∀ j, j < k → Dv F No Ok r (.sm (Lines.Forbid.codeK P j))) (cu : ∀ c, c ∈ cs → Dv F No Ok r (.st (cutA c))) : Dv F No Ok r (.st A)
  | no {r w : Nat} (h : No w) : Dv F No Ok r (.sm w)
  | fin {r w m : Nat} {c : Cut} (d : Dv F No Ok r (.st (cutA c))) (ok : made F.D F.Z F.G m (Lines.Forbid.patK w) c = true) : Dv F No Ok r (.sm w)
  | up {r r' : Nat} {i : It} (h : r' ≤ r) (d : Dv F No Ok r' i) : Dv F No Ok r i

/-! ## For the modules of the batches -/
section
variable {F : FamD} {No Ok : Nat → Prop} {r : Nat}
/-- the first `k` small maps of `P` are finished -/
def Tb (F : FamD) (No Ok : Nat → Prop) (r P k : Nat) : Prop := ∀ j, j < k → Dv F No Ok r (.sm (Lines.Forbid.codeK P j))
/-- the states of the list are finished -/
def Cs (F : FamD) (No Ok : Nat → Prop) (r : Nat) (l : List Cut) : Prop := ∀ c, c ∈ l → Dv F No Ok r (.st (cutA c))
theorem Tb.le {P k k' : Nat} (t : Tb F No Ok r P k) (h : k' ≤ k) : Tb F No Ok r P k' := fun j hj => t j (Nat.lt_of_lt_of_le hj h)
theorem Tb.snoc {P k m : Nat} {c : Cut} (t : Tb F No Ok r P k) (d : Dv F No Ok r (.st (cutA c))) (ok : made F.D F.Z F.G m (Lines.Forbid.patK (Lines.Forbid.codeK P k)) c = true) : Tb F No Ok r P (Nat.add k 1) :=
  fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (t j) fun e => e ▸ .fin d ok
theorem Tb.up {P k r' : Nat} (h : r' ≤ r) (t : Tb F No Ok r' P k) : Tb F No Ok r P k := fun j hj => .up h (t j hj)
theorem Cs.nil : Cs F No Ok r [] := fun _ h => nomatch h
theorem Cs.cons {c : Cut} {l : List Cut} (d : Dv F No Ok r (.st (cutA c))) (h : Cs F No Ok r l) : Cs F No Ok r (c :: l) := fun _ m => match m with
  | .head _ => d
  | .tail _ m => h _ m
/-- a unit without complete maps -/
theorem Dv.un {P k M E : Nat} {cs : List Cut} {t : List Nat} {A : Ag} (u : F.Un r P k M 0 E cs t A = true) (tb : Tb F No Ok r P k) (cu : Cs F No Ok r cs) : Dv F No Ok r (.st A) :=
  .unit u (fun _ h => absurd h (Nat.not_lt_zero _)) tb cu
end
end Lines.Gen
end
