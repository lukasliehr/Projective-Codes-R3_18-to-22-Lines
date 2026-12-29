import L20.COutKd
import L20.COutKe
import L20.COutKf
import L20.COutKg
import L20.COutKi
import Lines.DonePerm
import L20.SReg4n
import Lines.RegCover

/-! # 20 lines: the maps of the search of the family 4n are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `SReg4n.reg`; `Done.perm`: the set was compiled before the register existed, the list tells where its maps stand. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Lines Lines.Pair
namespace Out4n
theorem d0 : Done hN c0 SReg4n.reg 5180620571206474149138432 := Done.perm (A := COutKd.left) COutKd.all [135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149] (by decide +kernel)
theorem d1 : Done hN c0 SReg4n.reg 24769681127460772597123253312 := Done.perm (A := COutKe.left) COutKe.all [117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] (by decide +kernel)
theorem d2 : Done hN c0 SReg4n.reg 1242566253470357781483219839671 := Done.perm (A := COutKf.left) COutKf.all [481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548] (by decide +kernel)
theorem d3 : Done hN c0 SReg4n.reg 309485009839640942210973704 := Done.perm (A := COutKg.left) COutKg.all [74, 75, 76, 77] (by decide +kernel)
theorem d4 : Done hN c0 SReg4n.reg 256 := Done.perm (A := COutKi.left) COutKi.all [376] (by decide +kernel)
end Out4n
open Out4n in
/-- **No 20 lines with coherence at most `c0` have one of the triangulations of the register with these numbers** (all besides []). -/
theorem out4n : Done hN c0 SReg4n.reg 1267650600228229401496703205375 := ((((d0.or d1).or d2).or d3).or d4).to (by decide +kernel)
end L20
#print axioms L20.out4n
