import Lines.TriStep
import Lines.TriBest
import Lines.TriCellE
import L20.Base
import L20.Map01
import L20.Region
import L20.Best1G

/-! # 20 lines: the map of the trees of states with cells: numeral, neighbours, cuts, images of the best configuration -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace L20.Best1
open Tammes Tammes.CertK Lines Lines.Pair Lines.LocK Lines.TriS
variable {c : ℝ} {X : Fin 20 → V}
/-- the map `V01.half` as a numeral -/
def F0 : ℕ := 49268249022771412186162142368631451396469848075774114344568850772329891230130540425880030914305945962706044872252119809137797261535165718249590375711488881564017081799933135164732425231604125677243710099584
theorem half0 : triQ 40 20 F0 = V01.half := by decide +kernel
/-- all triangles -/
def M : List (Triple 40) := full V01.h40 (triQ 40 20 F0)
theorem M_eq : M = V01.faces := by unfold M; rw [half0]; rfl
/-- the neighbours of each label in cyclic order -/
def ch : List (ℕ × ℕ × List ℕ) := [(0, 2, [13, 30, 8, 7, 12]), (1, 6, [27, 35, 23, 37]), (2, 0, [12, 18, 34, 13]), (3, 11, [15, 21, 17, 29]), (4, 8, [30, 9, 31, 36, 25]), (5, 6, [18, 16, 24, 28, 27]), (6, 1, [37, 34, 18, 5, 27]), (7, 0, [8, 25, 26, 21, 15, 12]), (8, 0, [30, 4, 25, 7]), (9, 4, [30, 13, 37, 23, 31]), (10, 20, [28, 24, 29, 33]), (11, 3, [29, 24, 16, 39, 15]), (12, 0, [7, 15, 39, 18, 2]), (13, 0, [2, 34, 37, 9, 30]), (14, 17, [26, 38, 22, 33]), (15, 3, [11, 39, 12, 7, 21]), (16, 5, [18, 39, 11, 24]), (17, 3, [21, 26, 14, 33, 29]), (18, 2, [12, 39, 16, 5, 6, 34]), (19, 31, [35, 32, 38, 36]), (20, 10, [33, 22, 32, 27, 28]), (21, 3, [15, 7, 26, 17]), (22, 14, [38, 32, 20, 33]), (23, 1, [35, 31, 9, 37]), (24, 5, [16, 11, 29, 10, 28]), (25, 4, [36, 38, 26, 7, 8]), (26, 7, [25, 38, 14, 17, 21]), (27, 1, [6, 5, 28, 20, 32, 35]), (28, 5, [24, 10, 20, 27]), (29, 3, [17, 33, 10, 24, 11]), (30, 0, [13, 9, 4, 8]), (31, 4, [9, 23, 35, 19, 36]), (32, 19, [35, 27, 20, 22, 38]), (33, 10, [29, 17, 14, 22, 20]), (34, 2, [18, 6, 37, 13]), (35, 1, [27, 32, 19, 31, 23]), (36, 4, [31, 19, 38, 25]), (37, 1, [23, 9, 13, 34, 6]), (38, 14, [26, 25, 36, 19, 32, 22]), (39, 11, [16, 18, 12, 15])]
/-- the labels of the convexity cuts -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(0, 2, 13, 12), (0, 7, 12, 8), (0, 8, 7, 30), (0, 12, 2, 7), (0, 13, 30, 2), (0, 30, 8, 13), (1, 6, 27, 37), (1, 23, 37, 35), (1, 27, 35, 6), (1, 35, 23, 27), (1, 37, 6, 23), (2, 12, 18, 0), (2, 13, 0, 34), (2, 18, 34, 12), (2, 34, 13, 18), (3, 11, 15, 29), (3, 15, 21, 11), (3, 17, 29, 21), (3, 29, 11, 17), (4, 8, 30, 25), (4, 9, 31, 30), (4, 25, 8, 36), (4, 30, 9, 8), (4, 31, 36, 9), (4, 36, 25, 31), (5, 6, 18, 27), (5, 16, 24, 18), (5, 18, 16, 6), (5, 27, 6, 28), (5, 28, 27, 24), (6, 18, 5, 34), (6, 27, 1, 5), (6, 34, 18, 37), (6, 37, 34, 1), (7, 8, 25, 0), (7, 12, 0, 15), (7, 15, 12, 21), (8, 30, 4, 0), (9, 13, 37, 30), (9, 30, 13, 4), (9, 31, 4, 23), (9, 37, 23, 13), (10, 33, 20, 29), (11, 15, 3, 39), (11, 16, 39, 24), (11, 39, 15, 16), (12, 15, 39, 7), (12, 18, 2, 39), (12, 39, 18, 15), (13, 34, 37, 2), (13, 37, 9, 34), (14, 17, 26, 33), (14, 38, 22, 26), (15, 39, 12, 11), (16, 18, 39, 5), (16, 39, 11, 18), (18, 39, 16, 12)]
theorem map_ok : mapOk 20 geo ch (lb V01.edgesHalf) (V01.half.map t3) = true := by decide +kernel
theorem sb : ∀ f ∈ V01.half, f ∈ M := by rw [M_eq]; exact fun f hf => List.mem_append_left _ hf
theorem low : lowQ 20 (fun e => (lb V01.edgesHalf).getD e (0, 0)) M W qs = true := by decide +kernel
theorem tab_ok : Cell.tabOk 4 rfOk tab = true := by decide +kernel
/-- in the box `b` there is only `X` -/
abbrev Yes (c : ℝ) (X : Fin 20 → V) (b : List Iv) : Prop := Shut V01.h40 c (QC V01.h40 M) M geo V01.edgesHalf b fun Z => CongruentL Z X
theorem nil : ∀ A ∈ ([] : List (List Iv)), Yes c X A := fun _ h => by cases h
theorem near0 (r : IsX c X) : Yes c X bX0 := by
  have g := r.reg01_0
  rw [← M_eq] at g
  exact shut_goes (b := bnd01_0) (by norm_num) g (by decide +kernel) rfl
theorem near1 (r : IsX c X) : Yes c X bX1 := by
  have g := r.reg01_1
  rw [← M_eq] at g
  exact shut_goes (b := bnd01_1) (by norm_num) g (by decide +kernel) rfl
theorem c_lo (r : IsX c X) : -1 ≤ c := r.lo1
theorem c_hi (r : IsX c X) : c ≤ ((841442768 : ℕ) : ℝ) / (1000000000 : ℕ) := le_trans (b := (841442767737343 / 1000000000000000 : ℝ)) (by exact_mod_cast r.hi) (by norm_num)
/-- from a tree with the root `st` to the box `b` of the tree of rows (unit `10^-6`) -/
theorem of (r : IsX c X) (b : List (ℤ × Option ℕ)) {st : List Iv} (s : Yes c X st) (len : Nat.beq st.length geo.E = true) (four : fourOk geo st = true) (root : rootOk 1000000 841442768 1000000000 b st = true) :
    GoesC V01.h40 c X 1000000 M (mkReg V01.edges b) :=
  goesC_of_shut s map_ok geo_ok sb len rfl four (c_lo r) (by norm_num) (c_hi r) (by norm_num) root
end L20.Best1
