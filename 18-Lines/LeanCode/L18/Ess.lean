import Tammes.GeoCliqueP
import L18.EssT
import L18.BT32x32
import L18.T32x32
import L18.Base
import Lines.DegLocal
import Lines.Ess3
import Lines.MainDef

/-! # 18 lines, 36 points: no antipodal path of three edges, all degrees at most 11; a cycle of three edges is a face if no vertex has degree 3

The path of three edges: `Lines.Ess3.no_path3` with the certificate `L18/EssK`. -/

noncomputable section
namespace L18
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000
namespace Ess

/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -108285), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36088),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36088)]
def all : List Row := geo2 ++ geoRows

theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem grid : Grid c0 33 T32x32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem ok : rowsOK (tbOf 33 T32x32.rows) all = true := by decide +kernel
theorem holds : ∀ r ∈ all, Holds c0 r := rows_sound grid (small_sound small) (tbOf_ok idx (small_sound small)) ok
theorem h4 : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_left _ h)
theorem h5 : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ h)
theorem two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem num : CliqueNumP c0 (((((36088 : ℤ) : ℝ))) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end Ess
variable {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} {τ : Equiv.Perm (Fin 36)}

theorem le11 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 36) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven Ess.h4 H.toIsHull s v⟩

/-- **No antipodal path of three edges** (no essential 3-cycle of the quotient) -/
theorem no_path3 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {x u y : Fin 36} (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) :=
  have good : Blk.Good c0 32 T32x32.rows BT32x32.dl LB32x32.L := by unfold c0; exact BT32x32.good
  Lines.Ess3.no_path3 (N := 36) good (D := EssR.data) EssR.form_ok rfl EssR.labs EssR.ok (lam := EssR.lam) (m := EssR.m) EssR.stars (L := 330) (K := 73) (E := 1460862) rfl (by norm_num) (by norm_num)
    (by unfold c0; norm_num) (by decide +kernel) (by decide +kernel) c0_nonneg c0_lt_one Ess.two H s (fun v => (le11 H s v).2) xu uy

/-- **Every 3-cycle of edges is a face**, if all degrees are at least 4. -/
theorem clique_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := Ess.h5
  simp only [Ess.geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.toIsHull.cliqueP s deg (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) Ess.num

end L18
#print axioms L18.no_path3
#print axioms L18.clique_of
