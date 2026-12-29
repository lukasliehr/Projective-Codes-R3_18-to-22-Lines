import L20.D4fJ
import L20.D4fR
import Lines.ExitF

/-! # 20 lines, family 4f: the complete maps of the 10 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4f
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨fun u => FamD.UnF_eq.symm.trans u, SReg4f.mp0, SReg4f.mp1, SReg4f.mp2, SReg4f.mp3, SReg4f.mp4, SReg4f.mp5, SReg4f.mp6, SReg4f.mp7, noMap, noMap⟩
end L20.D4f
#print axioms L20.D4f.maps
