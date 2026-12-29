import L20.D4eJ
import L20.D4eR
import Lines.ExitF
import Lines.FamMix
import L20.Cov4e

/-! # 20 lines, family 4e: the complete maps of the 166 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4e
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨fun u => FamD.UnF_eq.symm.trans u, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4e.mp71, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4e.mp97, SReg4e.mp98, SReg4e.mp99, SReg4e.mp100, noMap, noMap, SReg4e.mp103, noMap, SReg4e.mp105, SReg4e.mp106, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4e.mp121, SReg4e.mp122, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap⟩
end L20.D4e
#print axioms L20.D4e.maps
