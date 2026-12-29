import L20.COutB
import L20.COutY
import Lines.DonePerm
import L20.SReg4e
import Lines.RegCover

/-! # 20 lines: the maps of the search of the family 4e are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `SReg4e.reg`; `Done.perm`: the set was compiled before the register existed, the list tells where its maps stand. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Lines Lines.Pair
namespace Out4e
theorem d0 : Done hN c0 SReg4e.reg 2009 := Done.pick (A := COutB.left) COutB.all (by decide +kernel)
theorem d1 : Done hN c0 SReg4e.reg 14374 := Done.perm (A := COutY.left) COutY.all [104, 105, 106, 103, 107, 108] (by decide +kernel)
end Out4e
open Out4e in
/-- **No 20 lines with coherence at most `c0` have one of the triangulations of the register with these numbers** (all besides []). -/
theorem out4e : Done hN c0 SReg4e.reg 16383 := (d0.or d1).to (by decide +kernel)
end L20
#print axioms L20.out4e
