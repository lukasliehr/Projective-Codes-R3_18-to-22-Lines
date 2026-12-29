import L22.F4J
import L22.F4R

/-! # 22 lines, family 4: the complete maps of the 48 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L22.F4
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap⟩
end L22.F4
#print axioms L22.F4.maps
