import L18.ForbidK
import L18.BT16x16
import L18.SparseL
import Lines.ForbidCase

/-! # Small forbidden maps for 18 lines

`part`: a list of rows that passes the test excludes its small maps. -/

noncomputable section
namespace L18.Fb
open Lines Lines.Forbid Tammes Hull27

theorem pr_eq : pr = Rows.Sparse.N18.pr := by
  have e (k a x y : ℕ) : (bif Nat.beq k a then x else y) = if k = a then x else y := by
    by_cases h : k = a
    · rw [if_pos h, Nat.beq_eq.mpr h]; rfl
    · rw [if_neg h, show Nat.beq k a = false by rw [Bool.eq_false_iff]; exact fun j => h (Nat.beq_eq.mp j)]; rfl
  have s : starFee = Rows.Sparse.N18.starFee := by funext k; unfold starFee Rows.Sparse.N18.starFee; simp only [e]
  have p : pathFee = Rows.Sparse.N18.pathFee := by funext k; unfold pathFee Rows.Sparse.N18.pathFee; simp only [e]
  unfold pr Rows.Sparse.N18.pr; rw [s, p]

theorem case : Case (825026957 / 1000000000) 36 L18.LB16x16.L pr 36017 144524 where
  good := ⟨_, _, _, L18.BT16x16.good⟩
  lo := tileOK_sound (by norm_num) L18.BT16x16.good (by decide +kernel)
  hi := tileOK_sound (by norm_num) L18.BT16x16.good (by decide +kernel)
  c0 := by norm_num
  c1 := by norm_num
  c2 := by norm_num
  len H sep := by rw [pr_eq]; exact Rows.Sparse.N18.bounds H sep

theorem part {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T (825026957 / 1000000000) Y R g) (sep : Sep (825026957 / 1000000000) Y) {ds : List (ℕ × ℕ)}
    (C : Cls T ds) {es : List Com} (co : es.all (com ds) = true) {PT j : ℕ} {Ws : List ℕ} (ok : rows ds es PT j Ws = true) : Part T τ PT j (j + Ws.length) :=
  rows_sound case H sep C co ok
end L18.Fb
end
#print axioms L18.Fb.part
