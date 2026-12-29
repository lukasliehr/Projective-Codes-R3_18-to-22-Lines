import L21.F5K
import L21.SparseL
import L21.Main
import L21.SReg5T
import Lines.FamR
import Lines.Fam18M

/-! # 21 lines, family 5: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21.F5
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [5, 6, 7, 8, 9] and the 25 classes, 8 bits for each number -/
def dg : ℕ := 0x98765
def qs : List ℕ := [0xf06, 0x10d07, 0x20b08, 0x1000c08, 0x30909, 0x1010a09, 0x100000b09, 0x4070a, 0x102080a, 0x200090a, 0x10001090a, 0x5050b, 0x103060b, 0x201070b, 0x10002070b, 0x6030c, 0x104040c, 0x202050c, 0x300060c, 0x7010d, 0x105020d, 0x203030d, 0x301040d, 0x106000e, 0x204010e]
/-- the triangulations of the family -/
def Is : Atlas 42 → Prop := InF hN c0 11 19 5 dg qs
theorem num : F.numOK 5 dg 0 [0, 0, 0, 0, 0, 14, 15, 7, 3, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N21.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N21.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N21.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg5.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 42 21 w))) = true := dis_split 100 (dis_of hN (by decide) SReg5.t0) (dis_split 100 (dis_of hN (by decide) SReg5.t1) (dis_split 100 (dis_of hN (by decide) SReg5.t2) (dis_split 100 (dis_of hN (by decide) SReg5.t3) (dis_of hN (by decide) SReg5.t4))))
end L21.F5
end
#print axioms L21.F5.ok
#print axioms L21.F5.start
#print axioms L21.F5.dis
