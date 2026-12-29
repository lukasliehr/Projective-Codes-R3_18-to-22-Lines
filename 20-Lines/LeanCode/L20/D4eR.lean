import L20.D4eK
import L20.SparseL
import L20.Main
import L20.SReg4eT
import Lines.FamR
import Lines.Fam18M

/-! # 20 lines, family 4e: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20.D4e
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7, 8, 9] and the 30 classes, 8 bits for each number -/
def dg : ℕ := 0x987654
def qs : List ℕ := [0x100000b0701, 0x10001090801, 0x10002070901, 0x10100080901, 0x10003050a01, 0x10101060a01, 0x10004030b01, 0x100000c0502, 0x100010a0602, 0x10002080702, 0x10100090702, 0x10003060802, 0x10101070802, 0x10004040902, 0x100000d0303, 0x100010b0403, 0x10002090503, 0x101000a0503, 0x10003070603, 0x100000e0104, 0x100010c0204, 0x100020a0304, 0x101000b0304, 0x10003080404, 0x100010d0005, 0x100020b0105, 0x101000c0105, 0x10003090205, 0x10101080603, 0x10004050703]
/-- the triangulations of the family -/
def Is : Atlas 40 → Prop := InF hN c0 11 19 6 dg qs
theorem num : F.numOK 6 dg 5 [0, 0, 0, 0, 5, 11, 14, 4, 1, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N20.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N20.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N20.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg4e.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 40 20 w))) = true := dis_of hN (by decide) SReg4e.t0
end L20.D4e
end
#print axioms L20.D4e.ok
#print axioms L20.D4e.dis
