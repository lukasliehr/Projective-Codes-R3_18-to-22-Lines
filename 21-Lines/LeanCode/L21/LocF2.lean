import L21.Loc
import L21.MapF2
import L21.LocKF2

/-! # 21 lines: local uniqueness in the labels of the flipped hull 2

The local theorem speaks only about the coordinates of the best configuration; the triangulation is a help of the proof. Hence it holds for the flipped hull, too, with its own weights. -/

noncomputable section
namespace L21.VF2
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

theorem tab_eq : LocDataF2.inst.T = L21.tab := by decide +kernel
theorem cont_eq : LocDataF2.inst.C = L21.cont := by decide +kernel

theorem _root_.L21.IsX.refF2 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : RefL h42 LocDataF2.inst.T LocDataF2.inst.C 846043765503558 846043765503559 c X := by
  rw [tab_eq, cont_eq]; exact r
theorem _root_.L21.IsX.uniqueF2 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : SUniqueL h42 c X edges faces (prodT LocDataF2.inst.T) (1/500) :=
  RefL.unique (D := LocDataF2.inst) r.refF2 loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocDataF2.inst])

end L21.VF2
#print axioms L21.IsX.uniqueF2
