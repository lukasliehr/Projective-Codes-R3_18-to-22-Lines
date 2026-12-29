import L20.RegJoin01
import L20.RegArea01
import L20.RegSlab01
import L20.LocK01

/-! 20 lines: end region of the best configurations -/

namespace Zone.Cover01
open Tammes Lines Lines.LocK L20.V01
noncomputable section
/-- Sharp product radius for this rectangular cover on all signed edges of Map01, for either contact labelling. -/
theorem largest {c : ℝ} {X : Fin 20 → V}
    (ref : RefL h40 tab Frame01.inst.C 841442767737342 841442767737343 c X) :
    SUniqueL h40 c X edges faces (prodT tab) ((band : ℝ) / 10^24) := by
  have small : SUniqueL h40 c X edges faces (prodT tab) (1/4000) :=
    ref.unique (D := L20.LocData01.inst) loc1 loc2 loc3 Frame01.distinct rfl rfl (by norm_num [L20.LocData01.inst])
  exact join (Area01.region ref small) (Slab01.region ref small)
theorem unique {c : ℝ} {X : Fin 20 → V}
    (ref : RefL h40 tab Frame01.inst.C 841442767737342 841442767737343 c X) :
    SUniqueL h40 c X edges faces (prodT tab) (1/100) := by
  intro Z hZ ini
  apply largest ref Z hZ
  exact ⟨fun e he => (ini.1 e he).trans (by norm_num [band]), ini.2⟩
#print axioms largest
#print axioms unique
end
end Zone.Cover01
