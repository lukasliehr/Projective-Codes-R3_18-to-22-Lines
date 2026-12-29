import Lines.RegionGoes
import L21.RegionG0

/-! # 21 lines: the neighbourhoods of the best configuration `X` as boxes of inner products

Every set of 21 lines with coherence at most `c` whose inner products on the edges of the triangulation lie between these bounds is congruent to `X`. The bounds are bounds of the products themselves, in units of `1 / 1000000`.
If the triangulation has a renumbering that does not come from a symmetry of `X`, `X` appears several times in a tree of boxes, and there is one region for each image. -/

set_option maxRecDepth 100000
noncomputable section
namespace L21
open Tammes Lines Lines.LocK

theorem IsX.lo1 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : -1 ≤ c := le_trans (b := (846043765503558 / 10 ^ 15 : ℝ)) (by norm_num) (by exact_mod_cast r.lo)

/-- the region relative to the table: for each edge of `edgesHalf` the largest loss and the largest gain of the inner product, unit `1 / 1000000`; `none`: no bound -/
def relG : List (ℤ × Option ℕ) := [(13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, some 13000), (13000, none), (13000, none), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, some 13000), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, none), (13000, some 13000), (13000, some 13000), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, some 13000), (13000, some 13000), (13000, some 13000), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none), (13000, none)]
theorem IsX.regionG {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : ∀ Z : Fin 21 → V, SepL c Z → NearR (mkReg edges relG) 1000000 faces (prodT tab) (lift h42 Z) → CongruentL Z X :=
  goes_root (by norm_num) r.RegG0 (by decide +kernel)

/-! ## The triangulation of `L21/Map.lean`: 12 regions -/

/-- bounds of the products on the edges of `edgesHalf`: `L21.IsX.regionG`, rounded inwards, unit `1 / 1000000` -/
def bnd0 : List (ℤ × Option ℕ) := [(-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043)]
theorem IsX.reg0 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd0) :=
  goes_abs (B := mkReg edges relG) (q := 1000000) r.regionG (by norm_num) (by norm_num) (by decide +kernel)

/-- the same region for the image 1 of the best configuration -/
def bnd1 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren1 : List ℕ := [0, 20, 26, 24, 31, 23, 16, 29, 28, 30, 25, 32, 40, 14, 13, 36, 6, 18, 17, 33, 1, 21, 41, 5, 3, 10, 2, 37, 8, 7, 9, 4, 11, 19, 35, 34, 15, 27, 39, 38, 12, 22]
def renI1 : List ℕ := [0, 20, 26, 24, 31, 23, 16, 29, 28, 30, 25, 32, 40, 14, 13, 36, 6, 18, 17, 33, 1, 21, 41, 5, 3, 10, 2, 37, 8, 7, 9, 4, 11, 19, 35, 34, 15, 27, 39, 38, 12, 22]
def perm1 : Equiv.Perm (Fin 42) := permOf 42 ren1 renI1 (by decide +kernel) (by decide +kernel)
theorem perm1_comm : Comm h42 perm1 := by unfold Comm; decide +kernel
theorem IsX.reg1 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd1) :=
  goes_sym r.lo1 (by norm_num) perm1 perm1_comm (by decide +kernel) r.reg0

/-- the same region for the image 2 of the best configuration -/
def bnd2 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren2 : List ℕ := [14, 15, 23, 33, 11, 41, 27, 40, 29, 30, 37, 4, 24, 18, 0, 1, 31, 17, 13, 28, 26, 35, 36, 2, 12, 32, 20, 6, 19, 8, 9, 16, 25, 3, 39, 21, 22, 10, 38, 34, 7, 5]
def renI2 : List ℕ := [14, 15, 23, 33, 11, 41, 27, 40, 29, 30, 37, 4, 24, 18, 0, 1, 31, 17, 13, 28, 26, 35, 36, 2, 12, 32, 20, 6, 19, 8, 9, 16, 25, 3, 39, 21, 22, 10, 38, 34, 7, 5]
def perm2 : Equiv.Perm (Fin 42) := permOf 42 ren2 renI2 (by decide +kernel) (by decide +kernel)
theorem perm2_comm : Comm h42 perm2 := by unfold Comm; decide +kernel
theorem IsX.reg2 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd2) :=
  goes_sym r.lo1 (by norm_num) perm2 perm2_comm (by decide +kernel) r.reg0

/-- the same region for the image 3 of the best configuration -/
def bnd3 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren3 : List ℕ := [7, 36, 9, 37, 13, 26, 27, 0, 8, 2, 33, 18, 31, 4, 40, 22, 24, 38, 11, 35, 41, 28, 15, 30, 16, 34, 5, 6, 21, 29, 23, 12, 39, 10, 25, 19, 1, 3, 17, 32, 14, 20]
def renI3 : List ℕ := [7, 36, 9, 37, 13, 26, 27, 0, 8, 2, 33, 18, 31, 4, 40, 22, 24, 38, 11, 35, 41, 28, 15, 30, 16, 34, 5, 6, 21, 29, 23, 12, 39, 10, 25, 19, 1, 3, 17, 32, 14, 20]
def perm3 : Equiv.Perm (Fin 42) := permOf 42 ren3 renI3 (by decide +kernel) (by decide +kernel)
theorem perm3_comm : Comm h42 perm3 := by unfold Comm; decide +kernel
theorem IsX.reg3 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd3) :=
  goes_sym r.lo1 (by norm_num) perm3 perm3_comm (by decide +kernel) r.reg0

/-- the same region for the image 4 of the best configuration -/
def bnd4 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren4 : List ℕ := [17, 5, 36, 29, 37, 1, 32, 33, 24, 30, 31, 27, 28, 13, 18, 23, 25, 0, 14, 40, 41, 38, 26, 15, 8, 16, 22, 11, 12, 3, 9, 10, 6, 7, 34, 39, 2, 4, 21, 35, 19, 20]
def renI4 : List ℕ := [17, 5, 36, 29, 37, 1, 32, 33, 24, 30, 31, 27, 28, 13, 18, 23, 25, 0, 14, 40, 41, 38, 26, 15, 8, 16, 22, 11, 12, 3, 9, 10, 6, 7, 34, 39, 2, 4, 21, 35, 19, 20]
def perm4 : Equiv.Perm (Fin 42) := permOf 42 ren4 renI4 (by decide +kernel) (by decide +kernel)
theorem perm4_comm : Comm h42 perm4 := by unfold Comm; decide +kernel
theorem IsX.reg4 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd4) :=
  goes_sym r.lo1 (by norm_num) perm4 perm4_comm (by decide +kernel) r.reg0

/-- the same region for the image 5 of the best configuration -/
def bnd5 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-829198, some 855197), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-829198, some 855197), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren5 : List ℕ := [12, 23, 22, 4, 3, 30, 40, 28, 34, 26, 38, 35, 0, 29, 32, 36, 16, 31, 39, 27, 41, 33, 2, 1, 25, 24, 9, 19, 7, 13, 5, 17, 14, 21, 8, 11, 15, 37, 10, 18, 6, 20]
def renI5 : List ℕ := [12, 23, 22, 4, 3, 30, 40, 28, 34, 26, 38, 35, 0, 29, 32, 36, 16, 31, 39, 27, 41, 33, 2, 1, 25, 24, 9, 19, 7, 13, 5, 17, 14, 21, 8, 11, 15, 37, 10, 18, 6, 20]
def perm5 : Equiv.Perm (Fin 42) := permOf 42 ren5 renI5 (by decide +kernel) (by decide +kernel)
theorem perm5_comm : Comm h42 perm5 := by unfold Comm; decide +kernel
theorem IsX.reg5 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd5) :=
  goes_sym r.lo1 (by norm_num) perm5 perm5_comm (by decide +kernel) r.reg0

/-- the same region for the image 6 of the best configuration -/
def bnd6 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren6 : List ℕ := [6, 30, 20, 17, 25, 26, 0, 34, 11, 22, 18, 8, 12, 28, 35, 36, 40, 3, 10, 37, 2, 27, 9, 41, 38, 4, 5, 21, 13, 32, 1, 39, 29, 33, 7, 14, 15, 19, 24, 31, 16, 23]
def renI6 : List ℕ := [6, 30, 20, 17, 25, 26, 0, 34, 11, 22, 18, 8, 12, 28, 35, 36, 40, 3, 10, 37, 2, 27, 9, 41, 38, 4, 5, 21, 13, 32, 1, 39, 29, 33, 7, 14, 15, 19, 24, 31, 16, 23]
def perm6 : Equiv.Perm (Fin 42) := permOf 42 ren6 renI6 (by decide +kernel) (by decide +kernel)
theorem perm6_comm : Comm h42 perm6 := by unfold Comm; decide +kernel
theorem IsX.reg6 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd6) :=
  goes_sym r.lo1 (by norm_num) perm6 perm6_comm (by decide +kernel) r.reg0

/-- the same region for the image 7 of the best configuration -/
def bnd7 : List (ℤ × Option ℕ) := [(-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-659890, some 685889), (-790616, some 816615), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren7 : List ℕ := [21, 41, 23, 24, 7, 26, 34, 4, 10, 36, 8, 11, 39, 27, 37, 30, 35, 19, 33, 17, 22, 0, 20, 2, 3, 28, 5, 13, 25, 31, 15, 29, 32, 18, 6, 16, 9, 14, 40, 12, 38, 1]
def renI7 : List ℕ := [21, 41, 23, 24, 7, 26, 34, 4, 10, 36, 8, 11, 39, 27, 37, 30, 35, 19, 33, 17, 22, 0, 20, 2, 3, 28, 5, 13, 25, 31, 15, 29, 32, 18, 6, 16, 9, 14, 40, 12, 38, 1]
def perm7 : Equiv.Perm (Fin 42) := permOf 42 ren7 renI7 (by decide +kernel) (by decide +kernel)
theorem perm7_comm : Comm h42 perm7 := by unfold Comm; decide +kernel
theorem IsX.reg7 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd7) :=
  goes_sym r.lo1 (by norm_num) perm7 perm7_comm (by decide +kernel) r.reg0

/-- the same region for the image 8 of the best configuration -/
def bnd8 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197)]
/-- the renumbering, and its inverse -/
def ren8 : List ℕ := [16, 26, 23, 39, 38, 22, 12, 11, 14, 20, 31, 7, 6, 34, 8, 36, 0, 25, 24, 19, 9, 37, 5, 2, 18, 17, 1, 33, 32, 35, 41, 10, 28, 27, 13, 29, 15, 21, 4, 3, 40, 30]
def renI8 : List ℕ := [16, 26, 23, 39, 38, 22, 12, 11, 14, 20, 31, 7, 6, 34, 8, 36, 0, 25, 24, 19, 9, 37, 5, 2, 18, 17, 1, 33, 32, 35, 41, 10, 28, 27, 13, 29, 15, 21, 4, 3, 40, 30]
def perm8 : Equiv.Perm (Fin 42) := permOf 42 ren8 renI8 (by decide +kernel) (by decide +kernel)
theorem perm8_comm : Comm h42 perm8 := by unfold Comm; decide +kernel
theorem IsX.reg8 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd8) :=
  goes_sym r.lo1 (by norm_num) perm8 perm8_comm (by decide +kernel) r.reg0

/-- the same region for the image 9 of the best configuration -/
def bnd9 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-790616, some 816615), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-659890, some 685889), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren9 : List ℕ := [10, 9, 23, 13, 4, 15, 18, 38, 16, 1, 0, 40, 33, 3, 35, 5, 8, 28, 6, 32, 41, 31, 30, 2, 34, 25, 36, 39, 17, 37, 22, 21, 19, 12, 24, 14, 26, 29, 7, 27, 11, 20]
def renI9 : List ℕ := [10, 9, 23, 13, 4, 15, 18, 38, 16, 1, 0, 40, 33, 3, 35, 5, 8, 28, 6, 32, 41, 31, 30, 2, 34, 25, 36, 39, 17, 37, 22, 21, 19, 12, 24, 14, 26, 29, 7, 27, 11, 20]
def perm9 : Equiv.Perm (Fin 42) := permOf 42 ren9 renI9 (by decide +kernel) (by decide +kernel)
theorem perm9_comm : Comm h42 perm9 := by unfold Comm; decide +kernel
theorem IsX.reg9 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd9) :=
  goes_sym r.lo1 (by norm_num) perm9 perm9_comm (by decide +kernel) r.reg0

/-- the same region for the image 10 of the best configuration -/
def bnd10 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-659890, some 685889), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043)]
/-- the renumbering, and its inverse -/
def ren10 : List ℕ := [13, 2, 1, 40, 6, 26, 4, 28, 33, 30, 11, 10, 29, 0, 17, 41, 37, 14, 18, 24, 36, 34, 23, 22, 19, 27, 5, 25, 7, 12, 9, 32, 31, 8, 21, 38, 20, 16, 35, 39, 3, 15]
def renI10 : List ℕ := [13, 2, 1, 40, 6, 26, 4, 28, 33, 30, 11, 10, 29, 0, 17, 41, 37, 14, 18, 24, 36, 34, 23, 22, 19, 27, 5, 25, 7, 12, 9, 32, 31, 8, 21, 38, 20, 16, 35, 39, 3, 15]
def perm10 : Equiv.Perm (Fin 42) := permOf 42 ren10 renI10 (by decide +kernel) (by decide +kernel)
theorem perm10_comm : Comm h42 perm10 := by unfold Comm; decide +kernel
theorem IsX.reg10 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd10) :=
  goes_sym r.lo1 (by norm_num) perm10 perm10_comm (by decide +kernel) r.reg0

/-- the same region for the image 11 of the best configuration -/
def bnd11 : List (ℤ × Option ℕ) := [(-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-781376, some 807375), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-833044, some 859043), (-790616, some 816615), (-790616, some 816615), (-790616, some 816615), (-659890, some 685889), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197), (-833044, some 859043), (-833044, some 859043), (-829198, some 855197)]
/-- the renumbering, and its inverse -/
def ren11 : List ℕ := [21, 22, 5, 3, 29, 2, 35, 31, 25, 15, 28, 32, 38, 37, 27, 9, 34, 33, 19, 18, 41, 0, 1, 26, 24, 8, 23, 14, 10, 4, 36, 7, 11, 17, 16, 6, 30, 13, 12, 40, 39, 20]
def renI11 : List ℕ := [21, 22, 5, 3, 29, 2, 35, 31, 25, 15, 28, 32, 38, 37, 27, 9, 34, 33, 19, 18, 41, 0, 1, 26, 24, 8, 23, 14, 10, 4, 36, 7, 11, 17, 16, 6, 30, 13, 12, 40, 39, 20]
def perm11 : Equiv.Perm (Fin 42) := permOf 42 ren11 renI11 (by decide +kernel) (by decide +kernel)
theorem perm11_comm : Comm h42 perm11 := by unfold Comm; decide +kernel
theorem IsX.reg11 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg edges bnd11) :=
  goes_sym r.lo1 (by norm_num) perm11 perm11_comm (by decide +kernel) r.reg0

end L21
#print axioms L21.IsX.reg0
#print axioms L21.IsX.reg1
#print axioms L21.IsX.reg2
#print axioms L21.IsX.reg3
#print axioms L21.IsX.reg4
#print axioms L21.IsX.reg5
#print axioms L21.IsX.reg6
#print axioms L21.IsX.reg7
#print axioms L21.IsX.reg8
#print axioms L21.IsX.reg9
#print axioms L21.IsX.reg10
#print axioms L21.IsX.reg11
