import L20.D4iK
import L20.SparseL
import L20.Main
import L20.SReg4iT
import Lines.FamR
import Lines.Fam18M
import Lines.FamLev

/-! # 20 lines, family 4i: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20.D4i
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7, 8] and the 96 classes, 8 bits for each number -/
def dg : ℕ := 0x87654
def qs : List ℕ := [0x1000c0601, 0x1010a0701, 0x102080801, 0x200090801, 0x103060901, 0x201070901, 0x104040a01, 0x202050a01, 0x300060a01, 0x105020b01, 0x203030b01, 0x301040b01, 0x106000c01, 0x204010c01, 0x302020c01, 0x400030c01, 0x303000d01, 0x1000d0402, 0x1010b0502, 0x102090602, 0x2000a0602, 0x103070702, 0x201080702, 0x104050802, 0x202060802, 0x300070802, 0x105030902, 0x203040902, 0x301050902, 0x106010a02, 0x204020a02, 0x302030a02, 0x205000b02, 0x1000e0203, 0x1010c0303, 0x1020a0403, 0x2000b0403, 0x103080503, 0x201090503, 0x104060603, 0x202070603, 0x300080603, 0x105040703, 0x203050703, 0x301060703, 0x106020803, 0x204030803, 0x302040803, 0x107000903, 0x205010903, 0x1000f0004, 0x1010d0104, 0x1020b0204, 0x2000c0204, 0x103090304, 0x2010a0304, 0x104070404, 0x202080404, 0x300090404, 0x105050504, 0x203060504, 0x301070504, 0x106030604, 0x204040604, 0x302050604, 0x107010704, 0x205020704, 0x1020c0005, 0x2000d0005, 0x1030a0105, 0x2010b0105, 0x104080205, 0x202090205, 0x3000a0205, 0x105060305, 0x203070305, 0x301080305, 0x106040405, 0x204050405, 0x107020505, 0x205030505, 0x108000605, 0x104090006, 0x2020a0006, 0x3000b0006, 0x105070106, 0x203080106, 0x301090106, 0x106050206, 0x204060206, 0x107030306, 0x106060007, 0x204070007, 0x107040107, 0x303010b02, 0x108010406]
/-- the triangulations of the family -/
def Is : Atlas 40 → Prop := InF hN c0 11 19 5 dg qs
theorem num : F.numOK 5 dg 4 [0, 0, 0, 0, 7, 13, 15, 8, 4, 0] qs = true := by decide +kernel
theorem dic : F.levOK 19 4 Ws 2 = true := by decide +kernel
theorem debt : W.Debt Rows.Sparse.N20.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOkE F hN Is (fun _ T => Some1 Ws T) := famOkLev (pr := Rows.Sparse.N20.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N20.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg4i.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 40 20 w))) = true := dis_split 100 (dis_of hN (by decide) SReg4i.t0) (dis_split 100 (dis_of hN (by decide) SReg4i.t1) (dis_split 100 (dis_of hN (by decide) SReg4i.t2) (dis_split 100 (dis_of hN (by decide) SReg4i.t3) (dis_split 100 (dis_of hN (by decide) SReg4i.t4) (dis_split 100 (dis_of hN (by decide) SReg4i.t5) (dis_of hN (by decide) SReg4i.t6))))))
end L20.D4i
end
#print axioms L20.D4i.ok
#print axioms L20.D4i.dis
