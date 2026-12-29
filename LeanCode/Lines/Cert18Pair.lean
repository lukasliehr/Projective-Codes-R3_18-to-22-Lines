import Lines.TriBest

/-! # The exits of a tree, each with the number of its box

`cellsC` looks for the box of every exit in the whole list; with 225 exits and 225 boxes the kernel needs more than ten minutes and 4 GB. `pairQ` gets the number of the box and of the renumbering for every exit. -/

noncomputable section
namespace Lines.Pair
open Tammes Lines Lines.LocK
variable {N : ℕ}
def pairQ (n : ℕ) (EL : List (ℕ × ℕ)) (D : List (ℕ × ℕ)) (Cs : List (List (Rg N))) (q : ℕ) (cn cd : ℤ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | Z :: Ls, i :: Ix => (Nat.blt i.1 Cs.length && Nat.blt i.2 D.length && regQ n EL (Cs.getD i.1 []) q cn cd (fun _ _ => 0) (D.getD i.2 (0, 0)).2 Z) && pairQ n EL D Cs q cn cd Ls Ix

theorem pairQ_sound {n : ℕ} {EL : List (ℕ × ℕ)} {D : List (ℕ × ℕ)} {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} : ∀ {Ls : List ℕ} {Ix : List (ℕ × ℕ)}, pairQ n EL D Cs q cn cd Ls Ix = true → cellsC n EL D Cs q cn cd Ls = true
  | [], _, _ => rfl
  | _ :: _, [], h => by cases h
  | Z :: Ls, i :: Ix, h => by
    simp only [pairQ, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have r := pairQ_sound h4
    unfold cellsC at r ⊢
    rw [List.all_cons, r, Bool.and_true]
    refine List.any_eq_true.mpr ⟨D.getD i.2 (0, 0), ?_, List.any_eq_true.mpr ⟨Cs.getD i.1 [], ?_, h3⟩⟩
    · rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2
    · rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
end Lines.Pair
#print axioms Lines.Pair.pairQ_sound
