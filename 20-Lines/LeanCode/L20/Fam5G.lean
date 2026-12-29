import L20.Fam5
import L20.Fam5GK
import Lines.ForbidG9
import L20.ForbidGK
import L20.ForbidFast

/-! # The family `Fam5` for the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam5
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tqs : Tqs tq ds := ⟨TL, trs_ok, fun _ _ _ => rfl⟩
theorem vrs : Vrs mnF 5 ds := ⟨fun _ => rfl, by decide +kernel⟩
end L20.Fam5
end
