import L20.D5R
import L20.LowCov5
import Lines.FamCov

/-! # 20 lines, family 5: every triangulation of the family has one of the root stars that were searched (the count is `L20.LowCov5.cov`) -/

set_option maxRecDepth 100000
namespace L20.Cov5
open Tammes Tammes.Hull27 Lines Lines.Gen
theorem stars : (L20.LowCov5.Ws.all fun W => L20.D5.Ws.contains W) = true := by decide +kernel
theorem lists : (L20.D5.qs.all fun q => L20.LowCov5.qs.contains q) = true := by decide +kernel
theorem cov : ∀ T, L20.D5.Is T → ∃ W ∈ L20.D5.Ws, Occ T W := by
  rintro T ⟨Y, R, g, H, s, K, q, hq, D⟩
  obtain ⟨W, hW, o⟩ := L20.LowCov5.cov T ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp (List.all_eq_true.mp lists q hq), D⟩
  exact ⟨W, List.contains_iff_mem.mp (List.all_eq_true.mp stars W hW), o⟩
end L20.Cov5
#print axioms L20.Cov5.cov
