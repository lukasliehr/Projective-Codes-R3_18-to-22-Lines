import Lines.HullCut22

/-! # The ends of a tree of boxes and their cells one by one

`cellsC` looks for a suitable cell for every end among all cells and all renumberings. If the cells are listed in the order of the ends and one renumbering serves all of them, one test for each end is enough (`cellsC_zip`). -/

namespace Lines.LocK
open Tammes Lines Lines.Pair
variable {N : ℕ}

/-- one test for each end `Z`: the cell at the same place -/
noncomputable def zipC (n : ℕ) (EL : List (ℕ × ℕ)) (w q : ℕ) (cn cd : ℤ) : List ℕ → List (List (Rg N)) → Bool
  | [], _ => true
  | Z :: Ls, B :: Cs => regQ n EL B q cn cd (fun _ _ => 0) w Z && zipC n EL w q cn cd Ls Cs
  | _ :: _, [] => false

theorem cellsC_zip {n : ℕ} {EL D : List (ℕ × ℕ)} {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} (v w : ℕ) (hd : (D.contains (v, w)) = true) :
    ∀ {Ls : List ℕ} {C : List (List (Rg N))}, (∀ B ∈ C, B ∈ Cs) → zipC n EL w q cn cd Ls C = true → cellsC n EL D Cs q cn cd Ls = true
  | [], _, _, _ => rfl
  | Z :: Ls, [], _, e => by simp [zipC] at e
  | Z :: Ls, B :: C, sub, e => by
    simp only [zipC, Bool.and_eq_true] at e
    have r := cellsC_zip v w hd (Cs := Cs) (fun A hA => sub A (List.mem_cons_of_mem _ hA)) e.2
    unfold cellsC at r ⊢
    rw [List.all_cons, r, Bool.and_true]
    exact List.any_eq_true.mpr ⟨(v, w), by simpa using hd, List.any_eq_true.mpr ⟨B, sub B List.mem_cons_self, e.1⟩⟩

end Lines.LocK
