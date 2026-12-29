import L21.Loc
import L21.MapF4
import L21.LocKF4

/-! # 21 lines: local uniqueness in the labels of the flipped hull 4

The local theorem speaks only about the coordinates of the best configuration; the triangulation is a help of the proof. Hence it holds for the flipped hull, too, with its own weights. -/

noncomputable section
namespace L21.VF4
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

theorem tab_eq : LocDataF4.inst.T = L21.tab := by decide +kernel
theorem cont_eq : LocDataF4.inst.C = L21.cont := by decide +kernel

theorem _root_.L21.IsX.refF4 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : RefL h42 LocDataF4.inst.T LocDataF4.inst.C 846043765503558 846043765503559 c X := by
  rw [tab_eq, cont_eq]; exact r
theorem _root_.L21.IsX.uniqueF4 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : SUniqueL h42 c X edges faces (prodT LocDataF4.inst.T) (1/500) :=
  RefL.unique (D := LocDataF4.inst) r.refF4 loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocDataF4.inst])

end L21.VF4
#print axioms L21.IsX.uniqueF4
