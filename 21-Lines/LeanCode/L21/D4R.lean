import L21.D4K
import L21.SparseL
import L21.Main
import L21.SReg4T
import Lines.FamR
import Lines.Fam18M

/-! # 21 lines, family 4: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21.D4
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7, 8, 9] and the 115 classes, 8 bits for each number -/
def dg : ℕ := 0x987654
def qs : List ℕ := [0x100401, 0x10e0501, 0x20c0601, 0x1000d0601, 0x30a0701, 0x1010b0701, 0x100000c0701, 0x4080801, 0x102090801, 0x2000a0801, 0x100010a0801, 0x5060901, 0x103070901, 0x201080901, 0x10002080901, 0x6040a01, 0x104050a01, 0x202060a01, 0x300070a01, 0x7020b01, 0x105030b01, 0x203040b01, 0x8000c01, 0x106010c01, 0x110202, 0x10f0302, 0x20d0402, 0x1000e0402, 0x30b0502, 0x1010c0502, 0x100000d0502, 0x4090602, 0x1020a0602, 0x2000b0602, 0x100010b0602, 0x5070702, 0x103080702, 0x201090702, 0x6050802, 0x104060802, 0x202070802, 0x300080802, 0x7030902, 0x105040902, 0x203050902, 0x8010a02, 0x106020a02, 0x120003, 0x1100103, 0x20e0203, 0x1000f0203, 0x30c0303, 0x1010d0303, 0x100000e0303, 0x40a0403, 0x1020b0403, 0x2000c0403, 0x100010c0403, 0x5080503, 0x103090503, 0x2010a0503, 0x6060603, 0x104070603, 0x202080603, 0x300090603, 0x7040703, 0x105050703, 0x203060703, 0x8020803, 0x106030803, 0x9000903, 0x20f0004, 0x100100004, 0x30d0104, 0x1010e0104, 0x100000f0104, 0x40b0204, 0x1020c0204, 0x2000d0204, 0x100010d0204, 0x5090304, 0x1030a0304, 0x2010b0304, 0x6070404, 0x104080404, 0x202090404, 0x7050504, 0x105060504, 0x8030604, 0x106040604, 0x9010704, 0x40c0005, 0x1020d0005, 0x2000e0005, 0x50a0105, 0x1030b0105, 0x2010c0105, 0x6080205, 0x104090205, 0x2020a0205, 0x7060305, 0x105070305, 0x8040405, 0x6090006, 0x1040a0006, 0x2020b0006, 0x7070106, 0x105080106, 0x8050206, 0x8060007, 0x301050b01, 0x204020c01, 0x10002090702, 0x107000b02, 0x203070504]
/-- the triangulations of the family -/
def Is : Atlas 42 → Prop := InF hN c0 11 19 6 dg qs
theorem num : F.numOK 6 dg 0 [0, 0, 0, 0, 7, 12, 18, 9, 3, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N21.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N21.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N21.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg4.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 42 21 w))) = true := dis_split 100 (dis_of hN (by decide) SReg4.t0) (dis_split 100 (dis_of hN (by decide) SReg4.t1) (dis_split 100 (dis_of hN (by decide) SReg4.t2) (dis_of hN (by decide) SReg4.t3)))
end L21.D4
end
#print axioms L21.D4.ok
#print axioms L21.D4.start
#print axioms L21.D4.dis
