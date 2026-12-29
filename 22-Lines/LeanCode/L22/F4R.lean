import L22.F4K
import L22.SparseL
import L22.Main
import L22.GenL
import Lines.Fam18D

/-! # 22 lines, family 4: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22.F4
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7, 8] and the 32 classes, 8 bits for each number -/
def dg : ℕ := 0x87654
def qs : List ℕ := [0x110401, 0x10f0501, 0x20d0601, 0x1000e0601, 0x30b0701, 0x1010c0701, 0x4090801, 0x1020a0801, 0x5070901, 0x120202, 0x1100302, 0x20e0402, 0x1000f0402, 0x30c0502, 0x1010d0502, 0x40a0602, 0x1020b0602, 0x5080702, 0x130003, 0x1110103, 0x20f0203, 0x100100203, 0x30d0303, 0x1010e0303, 0x40b0403, 0x5090503, 0x2100004, 0x100110004, 0x30e0104, 0x1010f0104, 0x40c0204, 0x40d0005]
/-- the triangulations of the family -/
def Is : Atlas 44 → Prop := InF hN c0 11 19 5 dg qs
theorem num : F.numOK 5 dg 0 [0, 0, 0, 0, 5, 9, 19, 5, 1, 0] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N22.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N22.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N22.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := GenL.win ++ GenL.left5
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 44 22 w))) = true := List.all_eq_true.mp (by decide +kernel : (reg.all fun w => distinct 0 (dcode (full hN (triQ 44 22 w)))) = true)
end L22.F4
end
#print axioms L22.F4.ok
#print axioms L22.F4.start
#print axioms L22.F4.dis
