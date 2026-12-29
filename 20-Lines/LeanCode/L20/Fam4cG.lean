import L20.Fam4c
import L20.Fam4cGK
import Lines.ForbidG9
import L20.ForbidGK
import L20.ForbidFast

/-! # The family `Fam4c` for the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam4c
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tqs : Tqs tq ds := ⟨TL, trs_ok, fun _ _ _ => rfl⟩
theorem vrs : Vrs mnF 4 ds := ⟨fun _ => rfl, by decide +kernel⟩
end L20.Fam4c
end
