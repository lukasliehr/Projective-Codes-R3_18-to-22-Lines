module
public import Lines.ExitKF

/-! # Units with the faster test of the exits N and L, Init only

`Fast`: the statement of `FamD.UnF_eq` in Lines/ExitF.lean, which uses Mathlib. The modules of the batches take it as a hypothesis and stay without Mathlib; it is put in once at the end of a family. -/

@[expose] public section
namespace Lines.Gen
/-- a unit that passes the faster test passes the test of Lines/FamRK.lean -/
def Fast : Prop := ∀ {F : FamD} {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag}, F.UnF r P k M len E cs t A = true → F.UnR r P k M len E cs t A = true
end Lines.Gen
end
