import L20.Ess
import L20.LowT
import L20.BT32x32
import Tammes.DegSlow
import Lines.Low3No

/-! # 20 lines, 40 points: all degrees between 4 and 11, every cycle of three edges is a face

No edge between a vertex of degree 3 and one of degree 4: `Lines.no34_of`. No vertex of degree 3: `Lines.Low3.no_three` (Lines/Low3No) with the certificate `L20/LowK`. -/

noncomputable section
namespace L20
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000
/-- positive weights: node by node (`DegSlow`), not the packed test -/
theorem Low.h34 : ∀ r ∈ Loc34.rows 5 3 (-1) 718510 215853 233452, Holds c0 r := DegSlow.any_sound Ess.grid (by decide +kernel)

variable {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} {τ : Equiv.Perm (Fin 40)}

/-- a vertex of degree 3 has no neighbour of degree 4 -/
theorem no34 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin 40} (c : (T.nbr C).card = 3) (p : (T.nbr P).card = 4) : ¬ T.edge C P :=
  no34_of c0_lt_one (by norm_num) Low.h34 (by norm_num) H s c p

/-- **All degrees are between 4 and 11.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 40) : 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := by
  have good : Blk.Good c0 32 T32x32.rows BT32x32.dl LB32x32.L := by unfold c0; exact BT32x32.good
  have a := le11 H s v
  have b := Lines.Low3.no_three (N := 40) good (D := LowR.data) LowR.form_ok rfl LowR.labs LowR.ok (lam := LowR.lam) (m := LowR.m) LowR.stars rfl (by decide +kernel) c0_nonneg c0_lt_one Ess.two (by norm_num) H s
    (fun v => (le11 H s v).2) (fun c p => no34 H.toIsHull s c p) v
  exact ⟨b, a.2⟩

/-- **Every cycle of three edges is a face.** -/
theorem clique (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := clique_of H s fun v => (degrees H s v).1

end L20
#print axioms L20.degrees
#print axioms L20.clique
