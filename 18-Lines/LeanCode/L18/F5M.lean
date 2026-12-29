import L18.F5J
import L18.F5R

/-! # 18 lines, family 5: the complete maps of the 114 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L18.F5
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨noMap, noMap, noMap, SReg5.mp3, SReg5.mp4, SReg5.mp5, SReg5.mp6, SReg5.mp7, SReg5.mp8, noMap, SReg5.mp10, SReg5.mp11, SReg5.mp12, SReg5.mp13, SReg5.mp14, SReg5.mp15, SReg5.mp16, SReg5.mp17, SReg5.mp18, SReg5.mp19, SReg5.mp20, SReg5.mp21, SReg5.mp22, SReg5.mp23, SReg5.mp24, SReg5.mp25, SReg5.mp26, SReg5.mp27, SReg5.mp28, noMap, SReg5.mp30, SReg5.mp31, noMap, SReg5.mp33, SReg5.mp34, noMap, SReg5.mp36, noMap, SReg5.mp38, noMap, noMap, SReg5.mp41, SReg5.mp42, SReg5.mp43, SReg5.mp44, noMap, SReg5.mp46, SReg5.mp47, SReg5.mp48, SReg5.mp49, SReg5.mp50, noMap, SReg5.mp52, SReg5.mp53, SReg5.mp54, SReg5.mp55, SReg5.mp56, noMap, SReg5.mp58, noMap, SReg5.mp60, SReg5.mp61, SReg5.mp62, SReg5.mp63, noMap, SReg5.mp65, SReg5.mp66, SReg5.mp67, noMap, SReg5.mp69, SReg5.mp70, SReg5.mp71, SReg5.mp72, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap⟩
end L18.F5
#print axioms L18.F5.maps
