import L18.F5K
import L18.SparseL
import L18.Main
import L18.SReg5T
import Lines.FamR
import Lines.Fam18M

/-! # 18 lines, family 5: the hypotheses of the search

`ok`: everything that the units of the family use, from `KnownW`, the classes and the length prices. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.F5
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the degrees [5, 6, 7, 8, 9] and the 22 classes, 8 bits for each number -/
def dg : ℕ := 0x98765
def qs : List ℕ := [0xc06, 0x10a07, 0x20808, 0x1000908, 0x30609, 0x1010709, 0x100000809, 0x4040a, 0x102050a, 0x200060a, 0x10001060a, 0x5020b, 0x103030b, 0x201040b, 0x10002040b, 0x6000c, 0x104010c, 0x202020c, 0x10003020c, 0x300030c, 0x203000d, 0x301010d]
/-- the triangulations of the family -/
def Is : Atlas 36 → Prop := InF hN c0 11 19 5 dg qs
theorem num : F.numOK 5 dg 0 [0, 0, 0, 0, 0, 13, 12, 6, 3, 1] qs = true := by decide +kernel
theorem dic : F.dictOK 19 Ws = true := FamD.dictOK_of (by decide +kernel)
theorem debt : W.Debt Rows.Sparse.N18.pr F.debt := ⟨by decide +kernel, by decide +kernel⟩
theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem ok : FamOk F hN Is Ws := famOk (pr := Rows.Sparse.N18.pr) c0_nonneg c0_lt_one c0_two (by decide) le_rfl num dic (fun H s => Rows.Sparse.N18.bounds H s) debt rfl rfl
theorem full5 : (Ws.all fun W => W.all (· != 0)) = true := by decide +kernel
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- the complete maps that may be left -/
def reg : List ℕ := SReg5.reg
theorem dis : ∀ w ∈ reg, distinct 0 (dcode (full hN (triQ 36 18 w))) = true := dis_split 100 (dis_of hN (by decide) SReg5.t0) (dis_split 100 (dis_of hN (by decide) SReg5.t1) (dis_split 100 (dis_of hN (by decide) SReg5.t2) (dis_of hN (by decide) SReg5.t3)))
end L18.F5
end
#print axioms L18.F5.ok
#print axioms L18.F5.start
#print axioms L18.F5.dis
