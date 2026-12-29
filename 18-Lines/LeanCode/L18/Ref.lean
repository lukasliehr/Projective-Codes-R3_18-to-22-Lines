import Lines.RefLead
import L18.Loc
import L18.RefD
import L18.Statement

/-! # 18 lines: the best configuration in closed form

The coherence is the root of `Q` (degree 16, leading coefficient 9297) near `.825026956`. The coordinates of the points are polynomials in `c`, multiplied by the square roots of three numbers
of the same kind (data in `L18/RefD.lean`). -/

noncomputable section
namespace L18
open Tammes Lines Lines.RefPoly

/-- the polynomial has a root in an interval of the length `10⁻¹²⁰` -/
theorem root : ∃ c : ℝ, Q c = 0 ∧ (RefD.data.c0 : ℝ) / RefD.data.D ≤ c ∧ c ≤ ((RefD.data.c0 : ℝ) + 1) / RefD.data.D := by
  have cont : ContinuousOn Q (Set.Icc ((RefD.data.c0 : ℝ) / RefD.data.D) (((RefD.data.c0 : ℝ) + 1) / RefD.data.D)) := by
    unfold Q; fun_prop
  obtain ⟨c, h, e⟩ := intermediate_value_Icc (by simp only [RefD.data]; norm_num) cont (show (0:ℝ) ∈ _ from ⟨by unfold Q; simp only [RefD.data]; norm_num, by unfold Q; simp only [RefD.data]; norm_num⟩)
  exact ⟨c, e, h.1, h.2⟩

theorem ref1 : RefD.data.ok1 = true := by decide +kernel
theorem ref2 : RefD.data.ok2A 9297 18 = true := by decide +kernel
theorem ref3 : RefD.data.ok3 18 = true := by decide +kernel

/-- **The best configuration exists.** -/
theorem exists_X : ∃ (c : ℝ) (X : Fin 18 → V), Q c = 0 ∧ IsX c X := by
  obtain ⟨c, e, h1, h2⟩ := root
  refine ⟨c, _, e, refLA (n := 18) (N := 36) rfl RefD.data (a' := 9297) (by norm_num) (by rw [Data.checkA, ref1, ref2, ref3]; rfl) ?_ h1 h2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  unfold IsRootA
  simp only [RefD.data, pev, List.length_cons, List.length_nil]
  unfold Q at e
  push_cast; linear_combination e

/-- the coordinates are those of the table in the statement -/
theorem IsX.table_near {c : ℝ} {X : Fin 18 → V} (r : IsX c X) (i : Fin 18) (m : Fin 3) : |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
  have t : ∀ (i : Fin 18) (m : Fin 3), Tammes.Loc.K.co tab i m = table i m := by decide +kernel
  have := r.near ⟨i, by have := i.2; omega⟩ m
  simp only [lift, i.2, dif_pos] at this
  rw [← t i m]; exact this

theorem exists_best : ∃ (c : ℝ) (X : Fin 18 → V), IsX c X ∧ Best c X := by
  obtain ⟨c, X, e, r⟩ := exists_X
  exact ⟨c, X, r, by exact_mod_cast r.lo, by exact_mod_cast r.hi, e, r.sepc, r.table_near, r.card⟩

end L18
#print axioms L18.exists_best
