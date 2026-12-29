import Tammes.GeoCliqueP
import L21.T32x32
import L21.Base
import Lines.DegLocal
import Lines.GeoEss
import Lines.MainDef

/-! # 21 lines, 42 points: no antipodal path of three edges, all degrees at most 11; a cycle of three edges is a face if no vertex has degree 3

One evaluation in the kernel compares all inequalities for one face with the table. -/

noncomputable section
namespace L21
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000
namespace Ess

/-- an antipodal path of three edges and its antipodal image: labels 0 degree at most 5, 1 degree at least 6, 2 on the path -/
def ess : RingData := .of [-478, -500, -484] [-34285450, -35868868, -34726914] [0, 0, -33372047] [[0, 0, 0], [0, 0, 15], [0, 0, 39]] [[0, 6, 2], [0, 23, 0], [0, 0, 0]] 39
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -107597), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -35859),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -35859)]
def all : List Row := ess.rows [0, 1] [2] ++ (geo2 ++ geoRows)

theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem grid : Grid c0 33 T32x32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem ok : rowsOK (tbOf 33 T32x32.rows) all = true := by decide +kernel
theorem holds : ∀ r ∈ all, Holds c0 r := rows_sound grid (small_sound small) (tbOf_ok idx (small_sound small)) ok
theorem h3 : ∀ r ∈ ess.rows [0, 1] [2], Holds c0 r := fun r h => holds r (List.mem_append_left _ h)
theorem h4 : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))
theorem h5 : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ h))
theorem two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem num : CliqueNumP c0 (((((35859 : ℤ) : ℝ))) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end Ess
variable {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} {τ : Equiv.Perm (Fin 42)}

theorem le11 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 42) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven Ess.h4 H.toIsHull s v⟩

/-- **No antipodal path of three edges** (no essential 3-cycle of the quotient) -/
theorem no_path3 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {x u y : Fin 42} (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) :=
  Lines.no_path3 Ess.ess (RingData.of_sym ..) c0_nonneg c0_lt_one Ess.two Ess.h3 (lo := 3) (hi := 11) (l0 := fun d => if d < 6 then 0 else 1) (l1 := fun _ => 2)
    (lam := 34726914) (m0 := 9325769) (m1 := 3642975) (E := 1767644504625) (by decide +kernel) (by unfold c0; norm_num) H s (le11 H s) xu uy

/-- **Every 3-cycle of edges is a face**, if all degrees are at least 4. -/
theorem clique_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := Ess.h5
  simp only [Ess.geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.toIsHull.cliqueP s deg (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) Ess.num

end L21
#print axioms L21.no_path3
#print axioms L21.clique_of
