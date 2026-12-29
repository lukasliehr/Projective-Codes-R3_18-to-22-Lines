import L22.F5K
import L22.Fam5K
import L22.SparseL
import L22.Main
import L22.GenL
import Lines.Fam18D

/-! # 22 lines, family 5 (no vertex of degree 4): the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22.F5
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the triangulations of the family -/
def Is : Atlas 44 → Prop := InF hN c0 11 19 4 Fam5.dg Fam5.qs
theorem num : F.numOK 4 Fam5.dg 0 [0, 0, 0, 0, 0, 12, 16, 6, 1, 0] Fam5.qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N22.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N22.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N22.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := GenL.win ++ GenL.left5
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 44 22 w))) = true := List.all_eq_true.mp (by decide +kernel : (reg.all fun w => distinct 0 (dcode (full hN (triQ 44 22 w)))) = true)
end L22.F5
end
#print axioms L22.F5.ok
#print axioms L22.F5.start
#print axioms L22.F5.dis
