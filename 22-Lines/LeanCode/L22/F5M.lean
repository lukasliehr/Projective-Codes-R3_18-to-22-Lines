import L22.F5J
import L22.F5R

/-! # 22 lines, family 5: the complete maps of the 127 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L22.F5
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem mp30 : S530.Mp (· ∈ reg) := by unfold S530.Mp; decide +kernel
theorem mp38 : S538.Mp (· ∈ reg) := by unfold S538.Mp; decide +kernel
theorem mp39 : S539.Mp (· ∈ reg) := by unfold S539.Mp; decide +kernel
theorem mp40 : S540.Mp (· ∈ reg) := by unfold S540.Mp; decide +kernel
theorem mp41 : S541.Mp (· ∈ reg) := by unfold S541.Mp; decide +kernel
theorem mp43 : S543.Mp (· ∈ reg) := by unfold S543.Mp; decide +kernel
theorem mp47 : S547.Mp (· ∈ reg) := by unfold S547.Mp; decide +kernel
theorem mp48 : S548.Mp (· ∈ reg) := by unfold S548.Mp; decide +kernel
theorem mp57 : S557.Mp (· ∈ reg) := by unfold S557.Mp; decide +kernel
theorem mp58 : S558.Mp (· ∈ reg) := by unfold S558.Mp; decide +kernel
theorem mp92 : S592.Mp (· ∈ reg) := by unfold S592.Mp; decide +kernel
theorem mp95 : S595.Mp (· ∈ reg) := by unfold S595.Mp; decide +kernel
theorem maps : Maps (· ∈ reg) := ⟨noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, mp30, noMap, noMap, noMap, noMap, noMap, noMap, noMap, mp38, mp39, mp40, mp41, noMap, mp43, noMap, noMap, noMap, mp47, mp48, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, mp57, mp58, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, mp92, noMap, noMap, mp95, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap⟩
end L22.F5
#print axioms L22.F5.maps
