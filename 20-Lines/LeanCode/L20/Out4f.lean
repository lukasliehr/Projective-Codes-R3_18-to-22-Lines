import L20.COutC
import L20.SReg4f
import Lines.RegCover

/-! # 20 lines: the maps of the search of the family 4f are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `SReg4f.reg`; `Done.perm`: the set was compiled before the register existed, the list tells where its maps stand. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Lines Lines.Pair
namespace Out4f
theorem d0 : Done hN c0 SReg4f.reg 72057594037927935 := Done.pick (A := COutC.left) COutC.all (by decide +kernel)
end Out4f
open Out4f in
/-- **No 20 lines with coherence at most `c0` have one of the triangulations of the register with these numbers** (all besides []). -/
theorem out4f : Done hN c0 SReg4f.reg 72057594037927935 := d0.to (by decide +kernel)
end L20
#print axioms L20.out4f
