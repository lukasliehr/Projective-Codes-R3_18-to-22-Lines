import L21.Loc
import L21.MapF5
import L21.LocKF5

/-! # 21 lines: local uniqueness in the labels of the flipped hull 5

The local theorem speaks only about the coordinates of the best configuration; the triangulation is a help of the proof. Hence it holds for the flipped hull, too, with its own weights. -/

noncomputable section
namespace L21.VF5
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

theorem tab_eq : LocDataF5.inst.T = L21.tab := by decide +kernel
theorem cont_eq : LocDataF5.inst.C = L21.cont := by decide +kernel

theorem _root_.L21.IsX.refF5 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : RefL h42 LocDataF5.inst.T LocDataF5.inst.C 846043765503558 846043765503559 c X := by
  rw [tab_eq, cont_eq]; exact r
theorem _root_.L21.IsX.uniqueF5 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : SUniqueL h42 c X edges faces (prodT LocDataF5.inst.T) (1/500) :=
  RefL.unique (D := LocDataF5.inst) r.refF5 loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocDataF5.inst])

end L21.VF5
#print axioms L21.IsX.uniqueF5
