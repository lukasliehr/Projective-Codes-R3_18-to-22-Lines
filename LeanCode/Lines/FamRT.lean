module
public import Lines.FamRK

/-! # The same units with a longer dictionary, Init only

The dictionary of a family is sorted by the number of the root star from which on an entry may be used, and a unit below the root star `r` reads only its first `cnt r` entries (`FamD.dc`).
`FamD.UnR_of`: a unit that was tested with one dictionary holds with every other one that agrees below `r`. -/

@[expose] public noncomputable section
namespace Lines.Gen
namespace FamD
/-- the dictionaries of `F` and `G` are the same below all root stars up to the number `R` -/
def agree (F G : FamD) (R : Nat) : Bool := (List.range (Nat.add R 1)).all fun r => Nat.beq (dc F r) (dc G r)
theorem agree_ok {F G : FamD} {R r : Nat} (a : agree F G R = true) (h : r ≤ R) : dc F r = dc G r :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp a r (List.mem_range.mpr (Nat.lt_succ_of_le h)))
/-- **A unit holds with every dictionary that agrees below its root star** (`d`, `k`: the other dictionary; all other numbers of the family stay the same) -/
theorem UnR_of {F : FamD} {d k r P j M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag} (h : dc F r = dc { F with dict := d, rk := k } r)
    (u : F.UnR r P j M len E cs t A = true) : FamD.UnR { F with dict := d, rk := k } r P j M len E cs t A = true := by
  unfold UnR at u ⊢
  rw [← h]
  exact u
end FamD
end Lines.Gen
end
#print axioms Lines.Gen.FamD.UnR_of
#print axioms Lines.Gen.FamD.agree_ok
