module
public import Lines.Fam18K
public import Lines.Gen18RK

/-! # A family of classes with the sharper walk rule (`unitR`) instead of `unitH`, Init only

The same as the second part of Lines/Fam18K.lean: `FamD.UnR`, `DvR`, `TbR`, `CsR` for `FamD.Un`, `Dv`, `Tb`, `Cs`; the numbers `FamD`, the exits and the small maps are the same. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false
open Tammes.FaceK (force)
namespace FamD
/-- the unit with the tokens `t`, the data `E` of the exits and the complete maps `M` finishes `A`, if the states `cs` are finished -/
def UnR (F : FamD) (r P k M len E : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool :=
  force (dc F r) fun dict => unitR F.clq (cl F dict) (okT F.n F.full M len E cs (ex F P k E)) t A
end FamD

/-- **finished below the root star number `r`**; `No`: small maps that do not occur, `Ok`: complete maps that are allowed -/
inductive DvR (F : FamD) (No Ok : Nat → Prop) : Nat → It → Prop where
  | unit {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag} (u : F.UnR r P k M len E cs t A = true) (ms : ∀ m, m < len → Ok (mapF F.n M m))
      (tb : ∀ j, j < k → DvR F No Ok r (.sm (Lines.Forbid.codeK P j))) (cu : ∀ c, c ∈ cs → DvR F No Ok r (.st (cutA c))) : DvR F No Ok r (.st A)
  | no {r w : Nat} (h : No w) : DvR F No Ok r (.sm w)
  | fin {r w m : Nat} {c : Cut} (d : DvR F No Ok r (.st (cutA c))) (ok : made F.D F.Z F.G m (Lines.Forbid.patK w) c = true) : DvR F No Ok r (.sm w)
  | up {r r' : Nat} {i : It} (h : r' ≤ r) (d : DvR F No Ok r' i) : DvR F No Ok r i

/-! ## For the modules of the batches -/
section
variable {F : FamD} {No Ok : Nat → Prop} {r : Nat}
/-- the first `k` small maps of `P` are finished -/
def TbR (F : FamD) (No Ok : Nat → Prop) (r P k : Nat) : Prop := ∀ j, j < k → DvR F No Ok r (.sm (Lines.Forbid.codeK P j))
/-- the states of the list are finished -/
def CsR (F : FamD) (No Ok : Nat → Prop) (r : Nat) (l : List Cut) : Prop := ∀ c, c ∈ l → DvR F No Ok r (.st (cutA c))
theorem TbR.le {P k k' : Nat} (t : TbR F No Ok r P k) (h : k' ≤ k) : TbR F No Ok r P k' := fun j hj => t j (Nat.lt_of_lt_of_le hj h)
theorem TbR.snoc {P k m : Nat} {c : Cut} (t : TbR F No Ok r P k) (d : DvR F No Ok r (.st (cutA c))) (ok : made F.D F.Z F.G m (Lines.Forbid.patK (Lines.Forbid.codeK P k)) c = true) : TbR F No Ok r P (Nat.add k 1) :=
  fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (t j) fun e => e ▸ .fin d ok
theorem TbR.up {P k r' : Nat} (h : r' ≤ r) (t : TbR F No Ok r' P k) : TbR F No Ok r P k := fun j hj => .up h (t j hj)
theorem CsR.nil : CsR F No Ok r [] := fun _ h => nomatch h
theorem CsR.cons {c : Cut} {l : List Cut} (d : DvR F No Ok r (.st (cutA c))) (h : CsR F No Ok r l) : CsR F No Ok r (c :: l) := fun _ m => match m with
  | .head _ => d
  | .tail _ m => h _ m
/-- a unit without complete maps -/
theorem DvR.un {P k M E : Nat} {cs : List Cut} {t : List Nat} {A : Ag} (u : F.UnR r P k M 0 E cs t A = true) (tb : TbR F No Ok r P k) (cu : CsR F No Ok r cs) : DvR F No Ok r (.st A) :=
  .unit u (fun _ h => absurd h (Nat.not_lt_zero _)) tb cu
end
end Lines.Gen
end
