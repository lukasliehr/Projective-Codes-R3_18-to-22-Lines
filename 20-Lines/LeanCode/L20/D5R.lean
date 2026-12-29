import L20.D5K
import L20.SparseL
import L20.Main
import L20.SReg5T
import Lines.FamR
import Lines.Fam18M

/-! # 20 lines, family 5: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20.D5
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [5, 6, 7, 8, 9] and the 32 classes, 8 bits for each number -/
def dg : ℕ := 0x98765
def qs : List ℕ := [0xe06, 0x10c07, 0x20a08, 0x1000b08, 0x30809, 0x1010909, 0x100000a09, 0x4060a, 0x102070a, 0x200080a, 0x10001080a, 0x5040b, 0x103050b, 0x201060b, 0x10002060b, 0x10100070b, 0x6020c, 0x104030c, 0x202040c, 0x10003040c, 0x300050c, 0x10101050c, 0x7000d, 0x105010d, 0x203020d, 0x10004020d, 0x301030d, 0x204000e, 0x10005000e, 0x302010e, 0x400020e, 0x10102030d]
/-- the triangulations of the family -/
def Is : Atlas 40 → Prop := InF hN c0 11 19 5 dg qs
theorem num : F.numOK 5 dg 0 [0, 0, 0, 0, 0, 14, 14, 7, 4, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N20.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N20.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N20.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg5.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 40 20 w))) = true := dis_split 100 (dis_of hN (by decide) SReg5.t0) (dis_split 100 (dis_of hN (by decide) SReg5.t1) (dis_split 100 (dis_of hN (by decide) SReg5.t2) (dis_split 100 (dis_of hN (by decide) SReg5.t3) (dis_split 100 (dis_of hN (by decide) SReg5.t4) (dis_split 100 (dis_of hN (by decide) SReg5.t5) (dis_split 100 (dis_of hN (by decide) SReg5.t6) (dis_split 100 (dis_of hN (by decide) SReg5.t7) (dis_split 100 (dis_of hN (by decide) SReg5.t8) (dis_split 100 (dis_of hN (by decide) SReg5.t9) (dis_split 100 (dis_of hN (by decide) SReg5.t10) (dis_split 100 (dis_of hN (by decide) SReg5.t11) (dis_split 100 (dis_of hN (by decide) SReg5.t12) (dis_split 100 (dis_of hN (by decide) SReg5.t13) (dis_of hN (by decide) SReg5.t14))))))))))))))
end L20.D5
end
#print axioms L20.D5.ok
#print axioms L20.D5.dis
