import Lines.LocK
import Tammes.LocParts
import L22.LocData

/-! # The three kernel checks of the local certificate for 22 lines

The first check runs over the 63 edges; it is evaluated in 6 parts of 11 edges. -/

namespace L22
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 11 = true := by decide +kernel
theorem part1 : LocData.inst.part 11 11 = true := by decide +kernel
theorem part2 : LocData.inst.part 22 11 = true := by decide +kernel
theorem part3 : LocData.inst.part 33 11 = true := by decide +kernel
theorem part4 : LocData.inst.part 44 11 = true := by decide +kernel
theorem part5 : LocData.inst.part 55 11 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 11) part0 (Inst.rest_step (k := 11) part1 (Inst.rest_step (k := 11) part2 (Inst.rest_step (k := 11) part3 (Inst.rest_step (k := 11) part4 (Inst.rest_step (k := 11) part5 (by decide +kernel)))))))
theorem loc2 : ok2 22 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 22 LocData.inst LocData.acute = true := by decide +kernel
end L22
