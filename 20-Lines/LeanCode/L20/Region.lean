import Lines.RegionGoes
import L20.Region00Wide
import L20.Region01Wide

/-! # 20 lines: the neighbourhoods of the best configuration `X` as boxes of inner products

Every set of 20 lines with coherence at most `c` whose inner products on the edges of the triangulation lie between these bounds is congruent to `X`. The bounds are bounds of the products themselves, in units of `1 / 1000000`.
If the triangulation has a renumbering that does not come from a symmetry of `X`, `X` appears several times in a tree of boxes, and there is one region for each image. -/

set_option maxRecDepth 100000
noncomputable section
namespace L20
open Tammes Lines Lines.LocK

theorem IsX.lo1 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : -1 ≤ c := le_trans (b := (841442767737342 / 10 ^ 15 : ℝ)) (by norm_num) (by exact_mod_cast r.lo)

/-! ## The triangulation of `L20/Map00.lean`: 2 regions -/

/-- bounds of the products on the edges of `V00.edgesHalf`: `L20.IsX.region00Wide`, rounded inwards, unit `1 / 1000000` -/
def bnd00_0 : List (ℤ × Option ℕ) := [(-795246, some 835245), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-631354, some 671353), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-819159, some 859158), (-820669, some 860668), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-780942, some 820941), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-630117, some 670116), (-821443, some 861442), (-735399, some 775398), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-820669, some 860668), (-821443, some 861442), (-821443, some 861442), (-591155, some 631154), (-594120, some 634119), (-821443, some 861442), (-594120, some 634119), (-591155, some 631154), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-735399, some 775398), (-784424, some 824423), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-796106, some 836105), (-821443, some 861442), (-819159, some 859158), (-821443, some 861442)]
theorem IsX.reg00_0 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : Goes V00.h40 c X 1000000 V00.faces (mkReg V00.edges bnd00_0) :=
  goes_abs (B := Zone.uniformBox V00.edges 1) (q := 50) r.region00Wide (by norm_num) (by norm_num) (by decide +kernel)

/-- the same region for the image 1 of the best configuration -/
def bnd00_1 : List (ℤ × Option ℕ) := [(-796106, some 836105), (-821443, some 861442), (-819159, some 859158), (-821443, some 861442), (-630117, some 670116), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-819159, some 859158), (-784424, some 824423), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-631354, some 671353), (-820669, some 860668), (-735399, some 775398), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-594120, some 634119), (-591155, some 631154), (-821443, some 861442), (-591155, some 631154), (-594120, some 634119), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-735399, some 775398), (-780942, some 820941), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-820669, some 860668), (-821443, some 861442), (-795246, some 835245), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442)]
/-- the renumbering, and its inverse -/
def ren00_1 : List ℕ := [39, 14, 15, 13, 24, 25, 26, 18, 16, 29, 31, 30, 12, 3, 1, 2, 8, 37, 7, 20, 19, 34, 35, 33, 4, 5, 6, 38, 36, 9, 11, 10, 32, 23, 21, 22, 28, 17, 27, 0]
def renI00_1 : List ℕ := [39, 14, 15, 13, 24, 25, 26, 18, 16, 29, 31, 30, 12, 3, 1, 2, 8, 37, 7, 20, 19, 34, 35, 33, 4, 5, 6, 38, 36, 9, 11, 10, 32, 23, 21, 22, 28, 17, 27, 0]
def perm00_1 : Equiv.Perm (Fin 40) := permOf 40 ren00_1 renI00_1 (by decide +kernel) (by decide +kernel)
theorem perm00_1_comm : Comm V00.h40 perm00_1 := by unfold Comm; decide +kernel
theorem IsX.reg00_1 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : Goes V00.h40 c X 1000000 V00.faces (mkReg V00.edges bnd00_1) :=
  goes_sym r.lo1 (by norm_num) perm00_1 perm00_1_comm (by decide +kernel) r.reg00_0

/-! ## The triangulation of `L20/Map01.lean`: 2 regions -/

/-- bounds of the products on the edges of `V01.edgesHalf`: `L20.IsX.region01Wide`, rounded inwards, unit `1 / 1000000` -/
def bnd01_0 : List (ℤ × Option ℕ) := [(-795246, some 835245), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-631354, some 671353), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-819159, some 859158), (-820669, some 860668), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-780942, some 820941), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-735399, some 775398), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-820669, some 860668), (-821443, some 861442), (-821443, some 861442), (-591155, some 631154), (-594120, some 634119), (-821443, some 861442), (-594120, some 634119), (-591155, some 631154), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-735399, some 775398), (-784424, some 824423), (-630117, some 670116), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-796106, some 836105), (-821443, some 861442), (-819159, some 859158), (-821443, some 861442)]
theorem IsX.reg01_0 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : Goes V01.h40 c X 1000000 V01.faces (mkReg V01.edges bnd01_0) :=
  goes_abs (B := Zone.uniformBox V01.edges 1) (q := 50) r.region01Wide (by norm_num) (by norm_num) (by decide +kernel)

/-- the same region for the image 1 of the best configuration -/
def bnd01_1 : List (ℤ × Option ℕ) := [(-796106, some 836105), (-821443, some 861442), (-819159, some 859158), (-821443, some 861442), (-630117, some 670116), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-819159, some 859158), (-784424, some 824423), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-820669, some 860668), (-735399, some 775398), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-594120, some 634119), (-591155, some 631154), (-821443, some 861442), (-591155, some 631154), (-594120, some 634119), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-735399, some 775398), (-780942, some 820941), (-631354, some 671353), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-749649, some 789648), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442), (-820669, some 860668), (-821443, some 861442), (-795246, some 835245), (-821443, some 861442), (-821443, some 861442), (-821443, some 861442)]
/-- the renumbering, and its inverse -/
def ren01_1 : List ℕ := [35, 8, 19, 10, 37, 26, 25, 27, 1, 9, 3, 33, 32, 31, 16, 20, 14, 24, 38, 2, 15, 28, 39, 30, 17, 6, 5, 7, 21, 29, 23, 13, 12, 11, 36, 0, 34, 4, 18, 22]
def renI01_1 : List ℕ := [35, 8, 19, 10, 37, 26, 25, 27, 1, 9, 3, 33, 32, 31, 16, 20, 14, 24, 38, 2, 15, 28, 39, 30, 17, 6, 5, 7, 21, 29, 23, 13, 12, 11, 36, 0, 34, 4, 18, 22]
def perm01_1 : Equiv.Perm (Fin 40) := permOf 40 ren01_1 renI01_1 (by decide +kernel) (by decide +kernel)
theorem perm01_1_comm : Comm V01.h40 perm01_1 := by unfold Comm; decide +kernel
theorem IsX.reg01_1 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : Goes V01.h40 c X 1000000 V01.faces (mkReg V01.edges bnd01_1) :=
  goes_sym r.lo1 (by norm_num) perm01_1 perm01_1_comm (by decide +kernel) r.reg01_0

end L20
#print axioms L20.IsX.reg00_0
#print axioms L20.IsX.reg00_1
#print axioms L20.IsX.reg01_0
#print axioms L20.IsX.reg01_1
