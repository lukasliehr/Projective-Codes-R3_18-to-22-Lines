import Tammes.DegSat
import Tammes.GeoCliqueP
import L22.T32x32
import L22.Base
import Lines.GeoPair
import Lines.DegLab
import Lines.DegLocal
import Lines.GeoEss
import Lines.MainDef

/-! # 22 lines, 44 points: no 23 lines, all degrees between 4 and 11, every 3-cycle of edges is a face, no antipodal path of three edges

One evaluation in the kernel compares all inequalities for one face with the table. -/

noncomputable section
namespace L22
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000
namespace Low

/-- weights for "no 46 points" -/
def sat : SatQ := ⟨-479, -500, 3, 19, -34334669, -35839949, 34719077, 9152255⟩
/-- a vertex of degree 3 and its antipode -/
def three : HubL where
  far := true
  m := 2
  w := [-314, -482, -484, -479, -500]
  p := [-15215990, -34530207, -34703333, -34329609, -35834278]
  e := [((1, 1, true), 0, 37, -44174), ((1, 2, true), 15, 30, 528), ((1, 3, false), 0, 1, 0), ((1, 4, false), 0, 7, 0), ((2, 2, true), 33, 21, 21040), ((2, 3, false), 0, 2, 0), ((2, 4, false), 14, 0, 0), ((3, 4, false), 0, 6, 0), ((4, 4, false), 0, 22, 0)]
/-- an antipodal path of three edges and its antipodal image -/
def ess : RingData := .of [-479, -500, -484] [-34329609, -35833109, -34703333] [0, 0, -33179837] [[0, 0, 0], [0, 0, 14], [0, 0, 37]] [[0, 6, 2], [0, 22, 0], [0, 0, 0]] 41
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -107504), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -35828),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -35828)]
def all : List Row := sat.rows ++ (three.rows 2 ++ (ess.rows [0, 1] [2] ++ (geo2 ++ geoRows)))

theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem grid : Grid c0 33 T32x32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem ok : rowsOK (tbOf 33 T32x32.rows) all = true := by decide +kernel
theorem holds : ∀ r ∈ all, Holds c0 r := rows_sound grid (small_sound small) (tbOf_ok idx (small_sound small)) ok
theorem h1 : ∀ r ∈ sat.rows, Holds c0 r := fun r h => holds r (List.mem_append_left _ h)
theorem h2 : ∀ r ∈ three.rows 2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))
theorem h3 : ∀ r ∈ ess.rows [0, 1] [2], Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
theorem h4 : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
theorem h5 : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))
theorem two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem num : CliqueNumP c0 (((((35828 : ℤ) : ℝ))) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end Low

/-- no 46 points -/
theorem none46 : ∀ X : Fin 46 → V, ¬ Sep c0 X := Low.sat.none c0_nonneg c0_lt_one Low.h1 (by decide +kernel)
/-- **No 23 lines** -/
theorem none23 : SNoneL 23 c0 := fun X s => none46 (Lines.lift (n := 23) (N := 46) rfl X) (s.lift rfl (by linarith [c0_nonneg]))

variable {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} {τ : Equiv.Perm (Fin 44)}

/-- **All degrees are between 4 and 11.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 44) : 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := by
  have a (v) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven Low.h4 H.toIsHull s v⟩
  have c := Low.three.no_three c0_nonneg c0_lt_one Low.two (by norm_num) (lam := 34710347) (mU := 8885887) (M := 9118225) (lo := 3) (hi := 11) (by decide +kernel) Low.h2 H s a v
  have := a v
  omega

/-- **Every 3-cycle of edges is a face.** -/
theorem clique (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := Low.h5
  simp only [Low.geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.toIsHull.cliqueP s (fun v => (degrees H s v).1) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) Low.num

/-- **No antipodal path of three edges** (no essential 3-cycle of the quotient) -/
theorem no_path3 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {x u y : Fin 44} (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) :=
  Lines.no_path3 Low.ess (RingData.of_sym ..) c0_nonneg c0_lt_one Low.two Low.h3 (lo := 4) (hi := 11) (l0 := fun d => if d < 6 then 0 else 1) (l1 := fun _ => 2)
    (lam := 34703333) (m0 := 9111211) (m1 := 2826973) (E := 1816334538230) (by decide +kernel) (by unfold c0; norm_num) H s (degrees H s) xu uy

end L22
#print axioms L22.none23
#print axioms L22.degrees
#print axioms L22.clique
#print axioms L22.no_path3
