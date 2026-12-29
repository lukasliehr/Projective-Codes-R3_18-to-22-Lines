import Lines.TriStep
import Lines.TriBest
import L20.Base
import L20.F4G
import L20.Region
import L20.MapF4
import Lines.Cert18FlipR
import Lines.Cert18Low2

/-! # 20 lines: in the end boxes of the flipped map 4 there is only the best configuration

`cells`: the boxes, as regions in the labels of `L20.VF4.half`; `best`: from the trees of states L20/F4T<box>_<part>.lean with the convexity cuts of the hull (`Conv`) and the local theorem `L20.IsX.uniqueF4`. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace L20.F4T
open Tammes Tammes.CertK Lines Lines.Pair Lines.LocK Lines.TriS
/-- the map `half` as a numeral -/
def F0 : ℕ := 49268249022771412186168420559568675004467968934732619699520336773678504039361873955762140366781123323608817409443448159171739205664393128098415287804145348737575574570939135846379084662385615874863145279616
theorem half0 : triQ 40 20 F0 = VF4.half := by decide +kernel
/-- all triangles -/
def M : List (Triple 40) := full h40 (triQ 40 20 F0)
theorem M_eq : M = VF4.faces := by unfold M; rw [half0]; rfl
/-- the neighbours of each label in cyclic order -/
def ch : List (ℕ × ℕ × List ℕ) := [(0, 2, [30, 8, 7, 12]), (1, 5, [27, 35, 23, 37, 6]), (2, 0, [12, 18, 34, 13, 30]), (3, 11, [39, 15, 21, 17, 29]), (4, 8, [30, 9, 31, 36, 25]), (5, 1, [6, 18, 16, 24, 28, 27]), (6, 1, [37, 34, 18, 5]), (7, 0, [8, 25, 21, 15, 12]), (8, 0, [30, 4, 25, 7]), (9, 4, [30, 13, 37, 23, 31]), (10, 20, [28, 24, 29, 33, 22]), (11, 3, [29, 24, 16, 39]), (12, 0, [7, 15, 39, 18, 2]), (13, 2, [34, 37, 9, 30]), (14, 17, [26, 38, 22, 33]), (15, 3, [39, 12, 7, 21]), (16, 5, [18, 39, 11, 24]), (17, 3, [21, 26, 14, 33, 29]), (18, 2, [12, 39, 16, 5, 6, 34]), (19, 23, [35, 32, 38, 36, 31]), (20, 10, [22, 32, 27, 28]), (21, 3, [15, 7, 25, 26, 17]), (22, 10, [33, 14, 38, 32, 20]), (23, 1, [35, 19, 31, 9, 37]), (24, 5, [16, 11, 29, 10, 28]), (25, 4, [36, 38, 26, 21, 7, 8]), (26, 14, [17, 21, 25, 38]), (27, 1, [5, 28, 20, 32, 35]), (28, 5, [24, 10, 20, 27]), (29, 3, [17, 33, 10, 24, 11]), (30, 0, [2, 13, 9, 4, 8]), (31, 4, [9, 23, 19, 36]), (32, 19, [35, 27, 20, 22, 38]), (33, 10, [29, 17, 14, 22]), (34, 2, [18, 6, 37, 13]), (35, 1, [27, 32, 19, 23]), (36, 4, [31, 19, 38, 25]), (37, 1, [23, 9, 13, 34, 6]), (38, 14, [26, 25, 36, 19, 32, 22]), (39, 3, [11, 16, 18, 12, 15])]
/-- the labels of the convexity cuts -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(0, 2, 30, 12), (0, 7, 12, 8), (0, 8, 7, 30), (0, 12, 2, 7), (0, 30, 8, 2), (1, 5, 27, 6), (1, 6, 5, 37), (1, 23, 37, 35), (1, 27, 35, 5), (1, 35, 23, 27), (1, 37, 6, 23), (2, 12, 18, 0), (2, 13, 30, 34), (2, 18, 34, 12), (2, 30, 0, 13), (2, 34, 13, 18), (3, 11, 39, 29), (3, 15, 21, 39), (3, 17, 29, 21), (3, 29, 11, 17), (3, 39, 15, 11), (4, 8, 30, 25), (4, 9, 31, 30), (4, 25, 8, 36), (4, 30, 9, 8), (4, 31, 36, 9), (4, 36, 25, 31), (5, 6, 18, 1), (5, 16, 24, 18), (5, 18, 16, 6), (5, 27, 1, 28), (5, 28, 27, 24), (6, 18, 5, 34), (6, 34, 18, 37), (6, 37, 34, 1), (7, 8, 25, 0), (7, 12, 0, 15), (7, 15, 12, 21), (8, 30, 4, 0), (9, 13, 37, 30), (9, 30, 13, 4), (9, 31, 4, 23), (9, 37, 23, 13), (10, 33, 22, 29), (11, 16, 39, 24), (11, 39, 3, 16), (12, 15, 39, 7), (12, 18, 2, 39), (12, 39, 18, 15), (13, 34, 37, 2), (13, 37, 9, 34), (14, 17, 26, 33), (14, 38, 22, 26), (15, 39, 12, 3), (16, 18, 39, 5), (16, 39, 11, 18), (18, 39, 16, 12)]
theorem map_ok : mapOk 20 geo ch (lb VF4.edgesHalf) (VF4.half.map t3) = true := by decide +kernel
theorem sb : ∀ f ∈ VF4.half, f ∈ M := by rw [M_eq]; exact fun f hf => List.mem_append_left _ hf
theorem low : lowQ 20 (fun e => (lb VF4.edgesHalf).getD e (0, 0)) M W qs = true := by decide +kernel
theorem tab_ok : tabOk tab = true := by decide +kernel
theorem tabC_ok : Cell.tabOk 4 rfOk tabC = true := by decide +kernel
variable {c : ℝ} {X : Fin 20 → V}
/-- in the box `b` there is only `X` -/
abbrev Yes (c : ℝ) (X : Fin 20 → V) (b : List Iv) : Prop := Shut h40 c (QC h40 M) M geo VF4.edgesHalf b fun Z => CongruentL Z X
theorem nil : ∀ A ∈ ([] : List (List Iv)), Yes c X A := fun _ h => by cases h
theorem c_lo (r : IsX c X) : -1 ≤ c := le_trans (b := (841442767737342 / 10 ^ 15 : ℝ)) (by norm_num) (by exact_mod_cast r.lo)
theorem c_hi (r : IsX c X) : c ≤ ((841442768 : ℕ) : ℝ) / (1000000000 : ℕ) := le_trans (b := (841442767737343 / 10 ^ 15 : ℝ)) (by exact_mod_cast r.hi) (by norm_num)
theorem of (r : IsX c X) (b : List (ℤ × Option ℕ)) {st : List Iv} (s : Yes c X st) (len : Nat.beq st.length geo.E = true) (four : fourOk geo st = true) (root : rootOk 1000000 841442768 1000000000 b st = true) :
    GoesC h40 c X 1000000 M (mkReg VF4.edges b) :=
  goesC_of_shut s map_ok geo_ok sb len rfl four (c_lo r) (by norm_num) (c_hi r) (by norm_num) root
end L20.F4T
