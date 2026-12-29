import L18.F4K
import L18.SparseL
import L18.Main
import L18.SReg4T
import Lines.FamR
import Lines.Fam18M

/-! # 18 lines, family 4: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.F4
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7, 8, 9] and the 124 classes, 8 bits for each number -/
def dg : ℕ := 0x987654
def qs : List ℕ := [0xd0401, 0x10b0501, 0x2090601, 0x1000a0601, 0x3070701, 0x101080701, 0x10000090701, 0x4050801, 0x102060801, 0x200070801, 0x10001070801, 0x5030901, 0x103040901, 0x201050901, 0x10002050901, 0x6010a01, 0x104020a01, 0x202030a01, 0x10003030a01, 0x300040a01, 0x105000b01, 0x203010b01, 0x301020b01, 0xe0202, 0x10c0302, 0x20a0402, 0x1000b0402, 0x3080502, 0x101090502, 0x100000a0502, 0x4060602, 0x102070602, 0x200080602, 0x10001080602, 0x5040702, 0x103050702, 0x201060702, 0x10002060702, 0x6020802, 0x104030802, 0x202040802, 0x10003040802, 0x300050802, 0x7000902, 0x105010902, 0x203020902, 0x301030902, 0x204000a02, 0xf0003, 0x10d0103, 0x20b0203, 0x1000c0203, 0x3090303, 0x1010a0303, 0x100000b0303, 0x4070403, 0x102080403, 0x200090403, 0x10001090403, 0x5050503, 0x103060503, 0x201070503, 0x10002070503, 0x6030603, 0x104040603, 0x202050603, 0x300060603, 0x7010703, 0x105020703, 0x203030703, 0x106000803, 0x204010803, 0x20c0004, 0x1000d0004, 0x30a0104, 0x1010b0104, 0x100000c0104, 0x4080204, 0x102090204, 0x2000a0204, 0x100010a0204, 0x5060304, 0x103070304, 0x201080304, 0x10002080304, 0x6040404, 0x104050404, 0x202060404, 0x300070404, 0x7020504, 0x105030504, 0x203040504, 0x8000604, 0x106010604, 0x204020604, 0x4090005, 0x1020a0005, 0x2000b0005, 0x100010b0005, 0x5070105, 0x103080105, 0x201090105, 0x6050205, 0x104060205, 0x202070205, 0x300080205, 0x7030305, 0x105040305, 0x203050305, 0x8010405, 0x106020405, 0x107000505, 0x6060006, 0x104070006, 0x202080006, 0x7040106, 0x105050106, 0x203060106, 0x8020206, 0x106030206, 0x9000306, 0x8030007, 0x106040007, 0x9010107]
/-- the triangulations of the family -/
def Is : Atlas 36 → Prop := InF hN c0 11 19 6 dg qs
theorem num : F.numOK 6 dg 0 [0, 0, 0, 0, 7, 11, 15, 9, 3, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N18.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N18.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N18.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg4.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 36 18 w))) = true := dis_split 100 (dis_of hN (by decide) SReg4.t0) (dis_split 100 (dis_of hN (by decide) SReg4.t1) (dis_split 100 (dis_of hN (by decide) SReg4.t2) (dis_split 100 (dis_of hN (by decide) SReg4.t3) (dis_split 100 (dis_of hN (by decide) SReg4.t4) (dis_split 100 (dis_of hN (by decide) SReg4.t5) (dis_split 100 (dis_of hN (by decide) SReg4.t6) (dis_split 100 (dis_of hN (by decide) SReg4.t7) (dis_of hN (by decide) SReg4.t8))))))))
end L18.F4
end
#print axioms L18.F4.ok
#print axioms L18.F4.start
#print axioms L18.F4.dis
