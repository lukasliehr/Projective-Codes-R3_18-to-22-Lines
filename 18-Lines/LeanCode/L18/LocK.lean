import Lines.LocK
import Tammes.LocParts
import L18.LocData

/-! # The three kernel checks of the local certificate for 18 lines

The first check runs over the 51 edges; it is evaluated in 4 parts of 13 edges. -/

namespace L18
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 13 = true := by decide +kernel
theorem part1 : LocData.inst.part 13 13 = true := by decide +kernel
theorem part2 : LocData.inst.part 26 13 = true := by decide +kernel
theorem part3 : LocData.inst.part 39 13 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 13) part0 (Inst.rest_step (k := 13) part1 (Inst.rest_step (k := 13) part2 (Inst.rest_step (k := 13) part3 (by decide +kernel)))))
theorem loc2 : ok2 18 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 18 LocData.inst LocData.acute = true := by decide +kernel
end L18
