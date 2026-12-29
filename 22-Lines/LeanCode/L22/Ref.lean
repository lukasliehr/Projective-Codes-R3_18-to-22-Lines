import Lines.Ref
import L22.Loc
import L22.Statement
import L22.RefA
import L22.RefB
import L22.RefC

/-! # 22 lines: the best configuration exists

`exists_X`: a solution of the 42 contact equations near the table (the square system of `L22/RefD.lean`). -/

namespace L22
open Tammes Lines Tammes.RefK

theorem data_ok : RefD.data.check = true := by rw [Data.check, RefD.ref1, RefD.ref2, RefD.ref3, RefD.ref4, RefD.ref5, RefD.ref6, RefD.ref7]; rfl

theorem exists_X : ∃ (c : ℝ) (X : Fin 22 → V), IsX c X := by
  obtain ⟨y, _, r⟩ := exists_refL (n := 22) (N := 44) rfl RefD.data rfl data_ok (by decide +kernel) (C := cont) (by decide +kernel)
  rw [show RefD.data.T = tab by decide +kernel] at r
  exact ⟨_, _, r⟩

/-- the coordinates are those of the table in the statement -/
theorem IsX.table_near {c : ℝ} {X : Fin 22 → V} (r : IsX c X) (i : Fin 22) (m : Fin 3) : |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
  have t : ∀ (i : Fin 22) (m : Fin 3), Loc.K.co tab i m = table i m := by decide +kernel
  have := r.near ⟨i, by have := i.2; omega⟩ m
  simp only [lift, i.2, dif_pos] at this
  rw [← t i m]; exact this

theorem IsX.isBest {c : ℝ} {X : Fin 22 → V} (r : IsX c X) : Best c X := ⟨by exact_mod_cast r.lo, by exact_mod_cast r.hi, r.sepc, r.table_near, r.card⟩

theorem exists_best : ∃ (c : ℝ) (X : Fin 22 → V), IsX c X ∧ Best c X := by
  obtain ⟨c, X, r⟩ := exists_X
  exact ⟨c, X, r, r.isBest⟩

end L22
#print axioms L22.exists_best
