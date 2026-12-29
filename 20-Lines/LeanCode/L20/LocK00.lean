import Lines.LocK
import Tammes.LocParts
import L20.LocData00

/-! # The three kernel checks of the local certificate for 20 lines (triangulation 00)

The first check runs over the 57 edges; it is evaluated in 5 parts of 12 edges. -/

namespace L20.V00
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData00.inst.part 0 12 = true := by decide +kernel
theorem part1 : LocData00.inst.part 12 12 = true := by decide +kernel
theorem part2 : LocData00.inst.part 24 12 = true := by decide +kernel
theorem part3 : LocData00.inst.part 36 12 = true := by decide +kernel
theorem part4 : LocData00.inst.part 48 12 = true := by decide +kernel
theorem loc1 : LocData00.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 12) part0 (Inst.rest_step (k := 12) part1 (Inst.rest_step (k := 12) part2 (Inst.rest_step (k := 12) part3 (Inst.rest_step (k := 12) part4 (by decide +kernel))))))
theorem loc2 : ok2 20 LocData00.inst LocData00.acute = true := by decide +kernel
theorem loc3 : ok3 20 LocData00.inst LocData00.acute = true := by decide +kernel
end L20.V00
