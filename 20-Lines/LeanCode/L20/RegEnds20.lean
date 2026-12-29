import L20.RegJoin20
import L20.RegArea20
import L20.RegSlab20
import L20.LocK00

/-! 20 lines: end region of the best configurations -/

namespace Zone.Cover20
open Tammes Lines Lines.LocK L20.V00
noncomputable section
/-- Sharp product radius for this rectangular cover on all signed edges of Map00, for either contact labelling. -/
theorem largest {c : ℝ} {X : Fin 20 → V}
    (ref : RefL h40 tab Wide20.inst.C 841442767737342 841442767737343 c X) :
    SUniqueL h40 c X edges faces (prodT tab) ((band : ℝ) / 10^24) := by
  have small : SUniqueL h40 c X edges faces (prodT tab) (1/4000) :=
    ref.unique (D := L20.LocData00.inst) loc1 loc2 loc3 Wide20.distinct rfl rfl (by norm_num [L20.LocData00.inst])
  exact join (Area20.region ref small) (Slab20.region ref small)
theorem unique {c : ℝ} {X : Fin 20 → V}
    (ref : RefL h40 tab Wide20.inst.C 841442767737342 841442767737343 c X) :
    SUniqueL h40 c X edges faces (prodT tab) (1/100) := by
  intro Z hZ ini
  apply largest ref Z hZ
  exact ⟨fun e he => (ini.1 e he).trans (by norm_num [band]), ini.2⟩
#print axioms largest
#print axioms unique
end
end Zone.Cover20
