import Lines.TriStep
import Lines.TriBest
import Lines.TriCellE
import L21.Base
import L21.Map
import L21.RegionX
import L21.BestG

/-! # 21 lines: the map of the trees of states with cells: numeral, neighbours, cuts, images of the best configuration -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace L21.Best
open Tammes Tammes.CertK Lines Lines.Pair Lines.LocK Lines.TriS
variable {c : ℝ} {X : Fin 21 → V}
/-- the map `half` as a numeral -/
def F0 : ℕ := 3384321998034263418003559353485475193303703451997357678738684572470610967957488458690367418551845814844008036540229763294556551383036224868250846583447882175862102047181610464584683927509177581413779822599696338235712
theorem half0 : triQ 42 21 F0 = half := by decide +kernel
/-- all triangles -/
def M : List (Triple 42) := full h42 (triQ 42 21 F0)
theorem M_eq : M = faces := by unfold M; rw [half0]; rfl
/-- the neighbours of each label in cyclic order -/
def ch : List (ℕ × ℕ × List ℕ) := [(0, 5, [27, 35, 23, 37, 34]), (1, 11, [17, 34, 37, 12]), (2, 10, [14, 21, 16, 29]), (3, 7, [30, 8, 31, 36, 25]), (4, 5, [34, 17, 15, 24, 28]), (5, 0, [34, 4, 28, 27]), (6, 7, [26, 21, 14, 41, 19]), (7, 3, [25, 26, 6, 19, 30]), (8, 3, [30, 12, 37, 23, 31]), (9, 24, [29, 33, 40, 28]), (10, 2, [29, 24, 15, 39, 14]), (11, 1, [12, 19, 41, 39, 17]), (12, 1, [37, 8, 30, 19, 11]), (13, 16, [21, 26, 25, 38, 22]), (14, 2, [10, 39, 41, 6, 21]), (15, 4, [17, 39, 10, 24]), (16, 2, [21, 13, 22, 33, 29]), (17, 1, [11, 39, 15, 4, 34]), (18, 20, [32, 38, 36, 31, 35]), (19, 6, [41, 11, 12, 30, 7]), (20, 18, [35, 27, 40, 32]), (21, 2, [14, 6, 26, 13, 16]), (22, 13, [38, 32, 33, 16]), (23, 0, [35, 31, 8, 37]), (24, 4, [15, 10, 29, 9, 28]), (25, 3, [36, 38, 13, 26, 7]), (26, 6, [7, 25, 13, 21]), (27, 0, [5, 28, 40, 20, 35]), (28, 4, [24, 9, 40, 27, 5]), (29, 2, [16, 33, 9, 24, 10]), (30, 3, [7, 19, 12, 8]), (31, 3, [8, 23, 35, 18, 36]), (32, 18, [20, 40, 33, 22, 38]), (33, 9, [29, 16, 22, 32, 40]), (34, 0, [37, 1, 17, 4, 5]), (35, 0, [27, 20, 18, 31, 23]), (36, 3, [31, 18, 38, 25]), (37, 0, [23, 8, 12, 1, 34]), (38, 13, [25, 36, 18, 32, 22]), (39, 10, [15, 17, 11, 41, 14]), (40, 9, [33, 32, 20, 27, 28]), (41, 6, [14, 39, 11, 19])]
/-- the labels of the convexity cuts -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(0, 5, 27, 34), (0, 23, 37, 35), (0, 27, 35, 5), (0, 34, 5, 37), (0, 35, 23, 27), (0, 37, 34, 23), (1, 11, 17, 12), (1, 12, 11, 37), (1, 17, 34, 11), (1, 34, 37, 17), (1, 37, 12, 34), (2, 10, 14, 29), (2, 14, 21, 10), (2, 16, 29, 21), (2, 29, 10, 16), (3, 7, 30, 25), (3, 8, 31, 30), (3, 25, 7, 36), (3, 30, 8, 7), (3, 31, 36, 8), (3, 36, 25, 31), (4, 5, 34, 28), (4, 15, 24, 17), (4, 17, 15, 34), (4, 28, 5, 24), (4, 34, 17, 5), (5, 27, 0, 28), (5, 28, 27, 4), (5, 34, 4, 0), (6, 7, 26, 19), (6, 14, 41, 21), (6, 19, 7, 41), (6, 41, 19, 14), (7, 19, 30, 6), (7, 30, 3, 19), (8, 12, 37, 30), (8, 30, 12, 3), (8, 31, 3, 23), (8, 37, 23, 12), (9, 33, 40, 29), (9, 40, 28, 33), (10, 14, 2, 39), (10, 15, 39, 24), (10, 39, 14, 15), (11, 12, 19, 1), (11, 17, 1, 39), (11, 19, 41, 12), (11, 39, 17, 41), (11, 41, 39, 19), (12, 19, 11, 30), (12, 37, 8, 1), (13, 16, 21, 22), (13, 38, 22, 25), (14, 39, 41, 10), (14, 41, 6, 39), (15, 17, 39, 4), (15, 39, 10, 17), (17, 39, 15, 11), (18, 20, 32, 35), (19, 41, 11, 6)]
theorem map_ok : mapOk 21 geo ch (lb edgesHalf) (half.map t3) = true := by decide +kernel
theorem sb : ∀ f ∈ half, f ∈ M := by rw [M_eq]; exact fun f hf => List.mem_append_left _ hf
theorem low : lowQ 21 (fun e => (lb edgesHalf).getD e (0, 0)) M W qs = true := by decide +kernel
theorem tab_ok : Cell.tabOk 4 rfOk tab = true := by decide +kernel
/-- in the box `b` there is only `X` -/
abbrev Yes (c : ℝ) (X : Fin 21 → V) (b : List Iv) : Prop := Shut h42 c (QC h42 M) M geo edgesHalf b fun Z => CongruentL Z X
theorem nil : ∀ A ∈ ([] : List (List Iv)), Yes c X A := fun _ h => by cases h
theorem near0 (r : IsX c X) : Yes c X bX0 := by
  have g := r.reg0
  rw [← M_eq] at g
  exact shut_goes (b := bnd0) (by norm_num) g (by decide +kernel) rfl
theorem near1 (r : IsX c X) : Yes c X bX1 := by
  have g := r.reg1
  rw [← M_eq] at g
  exact shut_goes (b := bnd1) (by norm_num) g (by decide +kernel) rfl
theorem near2 (r : IsX c X) : Yes c X bX2 := by
  have g := r.reg2
  rw [← M_eq] at g
  exact shut_goes (b := bnd2) (by norm_num) g (by decide +kernel) rfl
theorem near3 (r : IsX c X) : Yes c X bX3 := by
  have g := r.reg3
  rw [← M_eq] at g
  exact shut_goes (b := bnd3) (by norm_num) g (by decide +kernel) rfl
theorem near4 (r : IsX c X) : Yes c X bX4 := by
  have g := r.reg4
  rw [← M_eq] at g
  exact shut_goes (b := bnd4) (by norm_num) g (by decide +kernel) rfl
theorem near5 (r : IsX c X) : Yes c X bX5 := by
  have g := r.reg5
  rw [← M_eq] at g
  exact shut_goes (b := bnd5) (by norm_num) g (by decide +kernel) rfl
theorem near6 (r : IsX c X) : Yes c X bX6 := by
  have g := r.reg6
  rw [← M_eq] at g
  exact shut_goes (b := bnd6) (by norm_num) g (by decide +kernel) rfl
theorem near7 (r : IsX c X) : Yes c X bX7 := by
  have g := r.reg7
  rw [← M_eq] at g
  exact shut_goes (b := bnd7) (by norm_num) g (by decide +kernel) rfl
theorem near8 (r : IsX c X) : Yes c X bX8 := by
  have g := r.reg8
  rw [← M_eq] at g
  exact shut_goes (b := bnd8) (by norm_num) g (by decide +kernel) rfl
theorem near9 (r : IsX c X) : Yes c X bX9 := by
  have g := r.reg9
  rw [← M_eq] at g
  exact shut_goes (b := bnd9) (by norm_num) g (by decide +kernel) rfl
theorem near10 (r : IsX c X) : Yes c X bX10 := by
  have g := r.reg10
  rw [← M_eq] at g
  exact shut_goes (b := bnd10) (by norm_num) g (by decide +kernel) rfl
theorem near11 (r : IsX c X) : Yes c X bX11 := by
  have g := r.reg11
  rw [← M_eq] at g
  exact shut_goes (b := bnd11) (by norm_num) g (by decide +kernel) rfl
theorem c_lo (r : IsX c X) : -1 ≤ c := r.lo1
theorem c_hi (r : IsX c X) : c ≤ ((846043766 : ℕ) : ℝ) / (1000000000 : ℕ) := le_trans (b := (846043765503559 / 1000000000000000 : ℝ)) (by exact_mod_cast r.hi) (by norm_num)
/-- from a tree with the root `st` to the box `b` of the tree of rows (unit `10^-6`) -/
theorem of (r : IsX c X) (b : List (ℤ × Option ℕ)) {st : List Iv} (s : Yes c X st) (len : Nat.beq st.length geo.E = true) (four : fourOk geo st = true) (root : rootOk 1000000 846043766 1000000000 b st = true) :
    GoesC h42 c X 1000000 M (mkReg edges b) :=
  goesC_of_shut s map_ok geo_ok sb len rfl four (c_lo r) (by norm_num) (c_hi r) (by norm_num) root
end L21.Best
