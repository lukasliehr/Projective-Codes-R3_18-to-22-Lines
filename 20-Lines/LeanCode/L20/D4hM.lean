import L20.D4hJ
import L20.D4hR
import Lines.ExitF

/-! # 20 lines, family 4h: the complete maps of the 234 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4h
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨fun u => FamD.UnF_eq.symm.trans u, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4h.mp21, SReg4h.mp22, noMap, SReg4h.mp24, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4h.mp43, SReg4h.mp44, SReg4h.mp45, noMap, noMap, noMap, SReg4h.mp49, SReg4h.mp50, SReg4h.mp51, SReg4h.mp52, SReg4h.mp53, SReg4h.mp54, noMap, noMap, SReg4h.mp57, noMap, noMap, SReg4h.mp60, noMap, SReg4h.mp62, SReg4h.mp63, noMap, noMap, noMap, SReg4h.mp67, SReg4h.mp68, SReg4h.mp69, SReg4h.mp70, SReg4h.mp71, SReg4h.mp72, SReg4h.mp73, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4h.mp88, noMap, noMap, SReg4h.mp91, SReg4h.mp92, SReg4h.mp93, SReg4h.mp94, noMap, SReg4h.mp96, SReg4h.mp97, SReg4h.mp98, SReg4h.mp99, SReg4h.mp100, SReg4h.mp101, noMap, noMap, SReg4h.mp104, SReg4h.mp105, noMap, SReg4h.mp107, SReg4h.mp108, noMap, SReg4h.mp110, noMap, noMap, noMap, noMap, SReg4h.mp115, SReg4h.mp116, SReg4h.mp117, noMap, noMap, SReg4h.mp120, noMap, SReg4h.mp122, SReg4h.mp123, SReg4h.mp124, SReg4h.mp125, noMap, noMap, SReg4h.mp128, SReg4h.mp129, SReg4h.mp130, noMap, SReg4h.mp132, SReg4h.mp133, noMap, SReg4h.mp135, SReg4h.mp136, noMap, SReg4h.mp138, SReg4h.mp139, noMap, noMap, noMap, noMap, SReg4h.mp144, SReg4h.mp145, SReg4h.mp146, noMap, SReg4h.mp148, SReg4h.mp149, noMap, noMap, noMap, SReg4h.mp153, SReg4h.mp154, SReg4h.mp155, SReg4h.mp156, SReg4h.mp157, noMap, SReg4h.mp159, noMap, noMap, SReg4h.mp162, SReg4h.mp163, SReg4h.mp164, noMap, SReg4h.mp166, SReg4h.mp167, SReg4h.mp168, noMap, SReg4h.mp170, noMap, noMap, noMap, SReg4h.mp174, SReg4h.mp175, SReg4h.mp176, noMap, SReg4h.mp178, SReg4h.mp179, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4h.mp189, noMap, SReg4h.mp191, SReg4h.mp192, noMap, SReg4h.mp194, noMap, SReg4h.mp196, SReg4h.mp197, SReg4h.mp198, noMap, SReg4h.mp200, noMap, noMap, SReg4h.mp203, SReg4h.mp204, noMap, SReg4h.mp206, SReg4h.mp207, noMap, SReg4h.mp209, noMap, noMap, SReg4h.mp212, SReg4h.mp213, SReg4h.mp214, noMap, SReg4h.mp216, SReg4h.mp217, SReg4h.mp218, noMap, SReg4h.mp220, SReg4h.mp221, SReg4h.mp222, SReg4h.mp223, noMap, noMap, SReg4h.mp226, noMap, SReg4h.mp228, noMap, SReg4h.mp230, SReg4h.mp231, SReg4h.mp232, noMap⟩
end L20.D4h
#print axioms L20.D4h.maps
