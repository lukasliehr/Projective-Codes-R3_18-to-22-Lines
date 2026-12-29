import Lines.LocK
import Tammes.LocParts
import L21.LocDataF2

/-! # The three kernel checks of the local certificate for 21 lines (triangulation F2)

The first check runs over the 60 edges; it is evaluated in 6 parts of 10 edges. -/

namespace L21.VF2
open Tammes.Loc.K Lines.LocK
theorem part0 : LocDataF2.inst.part 0 10 = true := by decide +kernel
theorem part1 : LocDataF2.inst.part 10 10 = true := by decide +kernel
theorem part2 : LocDataF2.inst.part 20 10 = true := by decide +kernel
theorem part3 : LocDataF2.inst.part 30 10 = true := by decide +kernel
theorem part4 : LocDataF2.inst.part 40 10 = true := by decide +kernel
theorem part5 : LocDataF2.inst.part 50 10 = true := by decide +kernel
theorem loc1 : LocDataF2.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 10) part0 (Inst.rest_step (k := 10) part1 (Inst.rest_step (k := 10) part2 (Inst.rest_step (k := 10) part3 (Inst.rest_step (k := 10) part4 (Inst.rest_step (k := 10) part5 (by decide +kernel)))))))
theorem loc2 : ok2 21 LocDataF2.inst LocDataF2.acute = true := by decide +kernel
theorem loc3 : ok3 21 LocDataF2.inst LocDataF2.acute = true := by decide +kernel
end L21.VF2
