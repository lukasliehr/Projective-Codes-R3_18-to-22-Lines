import L20.D4nJ
import L20.D4nR
import Lines.ExitF

/-! # 20 lines, family 4n: the complete maps of the 52 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4n
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨fun u => FamD.UnF_eq.symm.trans u, SReg4n.mp0, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4n.mp9, noMap, SReg4n.mp11, noMap, SReg4n.mp13, SReg4n.mp14, SReg4n.mp15, noMap, SReg4n.mp17, SReg4n.mp18, SReg4n.mp19, SReg4n.mp20, SReg4n.mp21, SReg4n.mp22, noMap, noMap, SReg4n.mp25, SReg4n.mp26, SReg4n.mp27, SReg4n.mp28, SReg4n.mp29, noMap, SReg4n.mp31, SReg4n.mp32, SReg4n.mp33, noMap, SReg4n.mp35, noMap, noMap, noMap, SReg4n.mp39, SReg4n.mp40, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap⟩
end L20.D4n
#print axioms L20.D4n.maps
