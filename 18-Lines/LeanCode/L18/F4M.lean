import L18.F4J
import L18.F4R

/-! # 18 lines, family 4: the complete maps of the 185 batches are in the list `reg` -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L18.F4
open Lines.Gen
theorem noMap {P : Nat → Prop} : ∀ m, m < 0 → P m := fun _ h => absurd h (Nat.not_lt_zero _)
theorem maps : Maps (· ∈ reg) := ⟨noMap, noMap, noMap, noMap, noMap, noMap, noMap, noMap, SReg4.mp8, noMap, noMap, noMap, SReg4.mp12, SReg4.mp13, noMap, SReg4.mp15, SReg4.mp16, noMap, noMap, SReg4.mp19, noMap, SReg4.mp21, noMap, noMap, noMap, SReg4.mp25, SReg4.mp26, SReg4.mp27, noMap, SReg4.mp29, SReg4.mp30, noMap, SReg4.mp32, SReg4.mp33, SReg4.mp34, SReg4.mp35, SReg4.mp36, SReg4.mp37, SReg4.mp38, SReg4.mp39, noMap, noMap, SReg4.mp42, SReg4.mp43, SReg4.mp44, noMap, noMap, SReg4.mp47, SReg4.mp48, SReg4.mp49, noMap, noMap, SReg4.mp52, SReg4.mp53, noMap, SReg4.mp55, noMap, SReg4.mp57, noMap, noMap, noMap, noMap, SReg4.mp62, SReg4.mp63, SReg4.mp64, SReg4.mp65, SReg4.mp66, SReg4.mp67, noMap, noMap, SReg4.mp70, SReg4.mp71, SReg4.mp72, noMap, noMap, SReg4.mp75, SReg4.mp76, SReg4.mp77, SReg4.mp78, SReg4.mp79, SReg4.mp80, noMap, noMap, SReg4.mp83, noMap, noMap, SReg4.mp86, noMap, SReg4.mp88, noMap, noMap, SReg4.mp91, SReg4.mp92, SReg4.mp93, noMap, SReg4.mp95, noMap, noMap, SReg4.mp98, SReg4.mp99, SReg4.mp100, SReg4.mp101, SReg4.mp102, SReg4.mp103, SReg4.mp104, SReg4.mp105, SReg4.mp106, SReg4.mp107, SReg4.mp108, SReg4.mp109, SReg4.mp110, SReg4.mp111, noMap, SReg4.mp113, SReg4.mp114, noMap, noMap, SReg4.mp117, SReg4.mp118, SReg4.mp119, SReg4.mp120, SReg4.mp121, SReg4.mp122, SReg4.mp123, noMap, noMap, SReg4.mp126, noMap, SReg4.mp128, SReg4.mp129, SReg4.mp130, SReg4.mp131, SReg4.mp132, SReg4.mp133, SReg4.mp134, SReg4.mp135, SReg4.mp136, SReg4.mp137, SReg4.mp138, SReg4.mp139, SReg4.mp140, SReg4.mp141, noMap, SReg4.mp143, SReg4.mp144, SReg4.mp145, SReg4.mp146, SReg4.mp147, noMap, noMap, SReg4.mp150, noMap, SReg4.mp152, SReg4.mp153, SReg4.mp154, SReg4.mp155, SReg4.mp156, SReg4.mp157, noMap, noMap, SReg4.mp160, SReg4.mp161, SReg4.mp162, SReg4.mp163, noMap, noMap, SReg4.mp166, SReg4.mp167, SReg4.mp168, SReg4.mp169, SReg4.mp170, SReg4.mp171, noMap, SReg4.mp173, SReg4.mp174, noMap, noMap, noMap, noMap, noMap, noMap, SReg4.mp181, noMap, noMap, noMap⟩
end L18.F4
#print axioms L18.F4.maps
