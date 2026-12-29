import Lines.Cert18Pair

/-! # The list of exits in pieces

One kernel evaluation of `pairQ` keeps about 35 MB for every exit until it ends. With several hundred exits the list is cut into pieces, one theorem each. -/

noncomputable section
namespace Lines.Pair
open Tammes Lines Lines.LocK
variable {N : ℕ}
theorem cellsC_app {n : ℕ} {EL : List (ℕ × ℕ)} {D : List (ℕ × ℕ)} {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} {A B : List ℕ} (ha : cellsC n EL D Cs q cn cd A = true) (hb : cellsC n EL D Cs q cn cd B = true) : cellsC n EL D Cs q cn cd (A ++ B) = true := by
  unfold cellsC at ha hb ⊢
  rw [List.all_append, ha, hb]; rfl
end Lines.Pair
#print axioms Lines.Pair.cellsC_app
