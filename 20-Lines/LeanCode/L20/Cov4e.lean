import L20.D4eR
import L20.D4eL
import L20.Hub9
import Lines.FamMix

/-! # 20 lines, family 4e: every triangulation of the family has one of the rims that were searched (the count is `L20.Hub9.cov`) -/

set_option maxRecDepth 100000
namespace L20.Cov4e
open Tammes Tammes.Hull27 Lines Lines.Gen
theorem rims : (L20.Hub9.Ws == L20.D4e.Rs) = true := by decide +kernel
theorem lists : (L20.D4e.qs.all fun q => L20.Hub9.qs.contains q) = true := by decide +kernel
theorem cov : ∀ T, L20.D4e.Is T → ∃ W ∈ L20.D4e.Rs, Occ T W := by
  rintro T ⟨Y, R, g, H, s, K, q, hq, D⟩
  rw [← eq_of_beq rims]
  exact L20.Hub9.cov T ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp (List.all_eq_true.mp lists q hq), D⟩
end L20.Cov4e
#print axioms L20.Cov4e.cov
