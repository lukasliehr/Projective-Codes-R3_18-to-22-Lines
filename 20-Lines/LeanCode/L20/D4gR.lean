import L20.D4gK
import L20.SparseL
import L20.Main
import L20.SReg4gT
import Lines.FamR
import Lines.Fam18M

/-! # 20 lines, family 4g: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20.D4g
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [4, 5, 6, 7] and the 49 classes, 8 bits for each number -/
def dg : ℕ := 0x7654
def qs : List ℕ := [0x10d0501, 0x20b0601, 0x3090701, 0x4070801, 0x5050901, 0x6030a01, 0x7010b01, 0x10e0302, 0x20c0402, 0x30a0502, 0x4080602, 0x5060702, 0x6040802, 0x7020902, 0x8000a02, 0x10f0103, 0x20d0203, 0x30b0303, 0x4090403, 0x5070503, 0x6050603, 0x7030703, 0x8010803, 0x20e0004, 0x30c0104, 0x40a0204, 0x5080304, 0x6060404, 0x7040504, 0x8020604, 0x9000704, 0x40b0005, 0x5090105, 0x6070205, 0x7050305, 0x8030405, 0x9010505, 0x6080006, 0x7060106, 0x8040206, 0x9020306, 0xa000406, 0x8050007, 0x9030107, 0xa010207, 0xa020008, 0xf0401, 0x100202, 0x110003]
/-- the triangulations of the family -/
def Is : Atlas 40 → Prop := InF hN c0 11 19 4 dg qs
theorem num : F.numOK 4 dg 0 [0, 0, 0, 0, 8, 11, 17, 10, 0, 0] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N20.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N20.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N20.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg4g.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 40 20 w))) = true := dis_split 100 (dis_of hN (by decide) SReg4g.t0) (dis_split 100 (dis_of hN (by decide) SReg4g.t1) (dis_split 100 (dis_of hN (by decide) SReg4g.t2) (dis_split 100 (dis_of hN (by decide) SReg4g.t3) (dis_split 100 (dis_of hN (by decide) SReg4g.t4) (dis_split 100 (dis_of hN (by decide) SReg4g.t5) (dis_split 100 (dis_of hN (by decide) SReg4g.t6) (dis_split 100 (dis_of hN (by decide) SReg4g.t7) (dis_split 100 (dis_of hN (by decide) SReg4g.t8) (dis_split 100 (dis_of hN (by decide) SReg4g.t9) (dis_split 100 (dis_of hN (by decide) SReg4g.t10) (dis_split 100 (dis_of hN (by decide) SReg4g.t11) (dis_split 100 (dis_of hN (by decide) SReg4g.t12) (dis_split 100 (dis_of hN (by decide) SReg4g.t13) (dis_split 100 (dis_of hN (by decide) SReg4g.t14) (dis_split 100 (dis_of hN (by decide) SReg4g.t15) (dis_split 100 (dis_of hN (by decide) SReg4g.t16) (dis_split 100 (dis_of hN (by decide) SReg4g.t17) (dis_split 100 (dis_of hN (by decide) SReg4g.t18) (dis_split 100 (dis_of hN (by decide) SReg4g.t19) (dis_split 100 (dis_of hN (by decide) SReg4g.t20) (dis_split 100 (dis_of hN (by decide) SReg4g.t21) (dis_split 100 (dis_of hN (by decide) SReg4g.t22) (dis_split 100 (dis_of hN (by decide) SReg4g.t23) (dis_of hN (by decide) SReg4g.t24))))))))))))))))))))))))
end L20.D4g
end
#print axioms L20.D4g.ok
#print axioms L20.D4g.dis
