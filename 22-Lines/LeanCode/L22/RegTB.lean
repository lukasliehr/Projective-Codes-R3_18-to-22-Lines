import Lines.TriStep
import Lines.TriBest
import L22.Base
import L22.Region
import L22.RegTG

/-! # 22 lines: in the end boxes of the map of the best configuration there is only the best configuration

`cells`: the boxes, as regions in the labels of `L22.half`; `best`: from the trees of states L22/RegT0_0.lean, .. with the convexity cuts of the hull (`Conv`) and the neighbourhood of the second image of `X` (L22/Region.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace L22.RegT
open Tammes Tammes.CertK Lines Lines.Pair Lines.LocK Lines.TriS
/-- the map `L22.half` as a numeral -/
def F0 : ℕ := 252465778394122078643138364738008289451282223982093066453680812195322335764972781110372682938196592642776278197576393252922407185136699843235055754038716099512032428205885577783926531069527059965071202532290562162409670902370432
theorem half0 : triQ 44 22 F0 = half := by decide +kernel
/-- all triangles -/
def M : List (Triple 44) := full h44 (triQ 44 22 F0)
theorem M_eq : M = faces := by unfold M; rw [half0]; rfl
/-- the neighbours of each label in cyclic order -/
def ch : List (ℕ × ℕ × List ℕ) := [(0, 2, [21, 5, 13, 39]), (1, 7, [9, 37, 11, 14, 40]), (2, 0, [39, 7, 40, 16, 21]), (3, 8, [10, 34, 19, 20]), (4, 8, [43, 27, 37, 9, 10]), (5, 0, [21, 26, 15, 33, 13]), (6, 12, [17, 29, 31, 32]), (7, 1, [40, 2, 39, 28, 9]), (8, 3, [20, 38, 43, 4, 10]), (9, 1, [7, 28, 10, 4, 37]), (10, 3, [8, 4, 9, 28, 34]), (11, 1, [37, 27, 35, 41, 14]), (12, 6, [32, 25, 41, 35, 17]), (13, 0, [5, 33, 19, 34, 39]), (14, 1, [11, 41, 42, 40]), (15, 5, [26, 31, 23, 33]), (16, 2, [40, 42, 30, 21]), (17, 6, [12, 35, 22, 24, 29]), (18, 20, [36, 23, 29, 24, 38]), (19, 3, [34, 13, 33, 36, 20]), (20, 3, [19, 36, 18, 38, 8]), (21, 0, [2, 16, 30, 26, 5]), (22, 17, [35, 27, 43, 24]), (23, 15, [31, 29, 18, 36, 33]), (24, 17, [22, 43, 38, 18, 29]), (25, 12, [32, 30, 42, 41]), (26, 5, [21, 30, 32, 31, 15]), (27, 4, [43, 22, 35, 11, 37]), (28, 7, [39, 34, 10, 9]), (29, 6, [17, 24, 18, 23, 31]), (30, 16, [42, 25, 32, 26, 21]), (31, 6, [29, 23, 15, 26, 32]), (32, 6, [31, 26, 30, 25, 12]), (33, 5, [15, 23, 36, 19, 13]), (34, 3, [10, 28, 39, 13, 19]), (35, 11, [27, 22, 17, 12, 41]), (36, 18, [20, 19, 33, 23]), (37, 1, [9, 4, 27, 11]), (38, 8, [20, 18, 24, 43]), (39, 0, [13, 34, 28, 7, 2]), (40, 1, [14, 42, 16, 2, 7]), (41, 11, [35, 12, 25, 42, 14]), (42, 14, [41, 25, 30, 16, 40]), (43, 4, [8, 38, 24, 22, 27])]
/-- the labels of the convexity cuts -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(0, 2, 21, 39), (0, 5, 13, 21), (0, 13, 39, 5), (0, 21, 5, 2), (0, 39, 2, 13), (1, 7, 9, 40), (1, 9, 37, 7), (1, 11, 14, 37), (1, 14, 40, 11), (1, 37, 11, 9), (1, 40, 7, 14), (2, 7, 40, 39), (2, 16, 21, 40), (2, 21, 0, 16), (2, 39, 7, 0), (2, 40, 16, 7), (3, 8, 10, 20), (3, 10, 34, 8), (3, 19, 20, 34), (3, 20, 8, 19), (3, 34, 19, 10), (4, 8, 43, 10), (4, 9, 10, 37), (4, 10, 8, 9), (4, 27, 37, 43), (4, 37, 9, 27), (4, 43, 27, 8), (5, 13, 0, 33), (5, 15, 33, 26), (5, 21, 26, 0), (5, 33, 13, 15), (6, 12, 17, 32), (6, 17, 29, 12), (6, 29, 31, 17), (6, 31, 32, 29), (6, 32, 12, 31), (7, 9, 1, 28), (7, 39, 28, 2), (7, 40, 2, 1), (8, 10, 3, 4), (8, 20, 38, 3), (8, 38, 43, 20), (8, 43, 4, 38), (9, 10, 4, 28), (9, 37, 1, 4), (10, 34, 3, 28), (11, 14, 1, 41), (11, 35, 41, 27), (11, 37, 27, 1), (11, 41, 14, 35), (12, 17, 6, 35), (12, 35, 17, 41), (12, 41, 35, 25), (13, 19, 34, 33), (13, 39, 0, 34), (14, 40, 1, 42), (14, 41, 42, 11), (14, 42, 40, 41), (16, 21, 2, 30), (16, 40, 42, 2), (16, 42, 30, 40), (18, 20, 36, 38), (19, 20, 3, 36)]
theorem map_ok : mapOk 22 geo ch (lb edgesHalf) (half.map t3) = true := by decide +kernel
theorem sb : ∀ f ∈ half, f ∈ M := by rw [M_eq]; exact fun f hf => List.mem_append_left _ hf
theorem low : lowQ 22 (fun e => (lb edgesHalf).getD e (0, 0)) M W qs = true := by decide +kernel
theorem tab_ok : tabOk tab = true := by decide +kernel
variable {c : ℝ} {X : Fin 22 → V}
/-- in the box `b` there is only `X` -/
abbrev Yes (c : ℝ) (X : Fin 22 → V) (b : List Iv) : Prop := Shut h44 c (QC h44 M) M geo edgesHalf b fun Z => CongruentL Z X
theorem nil : ∀ A ∈ ([] : List (List Iv)), Yes c X A := fun _ h => by cases h
theorem near (r : IsX c X) : Yes c X bX := by
  have g := r.reg1
  rw [← M_eq] at g
  exact shut_goes (b := bnd1) (by norm_num) g (by decide +kernel) rfl
theorem c_hi (r : IsX c X) : c ≤ ((848923830 : ℕ) : ℝ) / (1000000000 : ℕ) := le_trans (b := (848923829346723 / 10 ^ 15 : ℝ)) (by exact_mod_cast r.hi) (by norm_num)
theorem of (r : IsX c X) (b : List (ℤ × Option ℕ)) {st : List Iv} (s : Yes c X st) (len : Nat.beq st.length geo.E = true) (four : fourOk geo st = true) (root : rootOk 1000000 848923830 1000000000 b st = true) :
    GoesC h44 c X 1000000 M (mkReg edges b) :=
  goesC_of_shut s map_ok geo_ok sb len rfl four r.lo1 (by norm_num) (c_hi r) (by norm_num) root
end L22.RegT
