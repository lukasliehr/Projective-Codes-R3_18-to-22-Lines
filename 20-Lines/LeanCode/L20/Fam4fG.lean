import L20.Fam4f
import L20.Fam4fGK
import Lines.ForbidG9
import L20.ForbidGK
import L20.ForbidFast

/-! # The family `Fam4f` for the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam4f
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tqs : Tqs tq ds := ⟨TL, trs_ok, fun _ _ _ => rfl⟩
theorem vrs : Vrs mnF 4 ds := ⟨fun _ => rfl, by decide +kernel⟩
end L20.Fam4f
end
