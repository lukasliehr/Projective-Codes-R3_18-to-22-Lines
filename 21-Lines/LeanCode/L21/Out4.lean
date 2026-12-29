import L21.COutA
import L21.COutB
import L21.COutD
import L21.COutE
import Lines.DonePerm
import L21.SReg4
import Lines.RegCover

/-! # 21 lines: the triangulations with a vertex of degree 4 that the search leaves are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `SReg4.reg`; `Done.perm`: the certificates of a set stand in another order than `SReg4.reg`, the list tells where their maps stand. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21
open Tammes Lines Lines.Pair
namespace Out4
theorem d0 : Done hN c0 SReg4.reg 35459822002004780750402804687993739221567173888653535933549558953139191113512725339547889238018 := Done.perm (A := COutA.left) COutA.all [22, 305, 78, 204, 300, 101, 99, 301, 31, 33, 232, 1, 314, 180, 294, 103, 36, 329, 273, 279, 274, 231, 334, 246, 223, 292, 181, 41, 287, 316, 308, 12, 318, 70, 68, 247, 239, 200, 278, 236, 185, 26, 71, 323, 298, 77, 152, 177, 288, 153, 79, 227, 23, 173, 189, 72, 0, 182, 238, 15, 313, 171, 75, 262, 32, 296, 270, 84, 202, 201, 271, 230, 174, 73, 282, 188, 317, 225, 82, 309, 319, 14, 3, 275, 52, 8, 295, 184, 307, 44, 9, 321, 38, 326, 46, 328, 186, 229, 24, 213, 237, 81, 303, 42, 16, 207, 85, 203, 220, 50, 39, 291, 43, 176, 187, 299, 83, 64, 244, 289, 87, 40, 302, 322, 312, 11, 175, 320, 179, 222, 49, 37, 245, 7, 51, 311, 48, 219, 214, 5, 6, 10, 4, 277] (by decide +kernel)
theorem d1 : Done hN c0 SReg4.reg 509292019454792977464105719092295278854597501932428217373979836544422355082421460258521089 := Done.perm (A := COutB.left) COutB.all [5, 19, 21, 22, 20, 13, 3, 17, 27, 24, 26, 28] (by decide +kernel)
theorem d2 : Done hN c0 SReg4.reg 2100526704626885846430484855098198362911965288801338248954350670402447879357837277340140438880252 := Done.perm (A := COutD.left) COutD.all [8, 10, 13, 5, 3, 4, 2, 1, 6, 7, 9, 12, 11, 14, 16, 15, 17, 91, 90, 94, 92, 46, 45, 37, 106, 105, 122, 121, 120, 127, 129, 128, 126, 125, 117, 124, 123, 118, 119, 135, 131, 130, 134, 132, 133, 59, 58, 87, 89, 88, 60, 86, 80, 79, 78, 81, 82, 71, 69, 85, 51, 56, 55, 54, 53, 50, 57, 61, 47, 63, 49, 48, 74, 76, 77, 75, 70, 72, 73, 64, 0, 68, 66, 65, 67, 52, 84, 83, 26, 25, 29, 33, 22, 32, 30, 23, 21, 36, 34, 31, 20, 19, 35, 28, 27, 24, 18, 39, 43, 44, 42, 41, 40, 38, 93, 95, 108, 109, 99, 107, 111, 110, 115, 98, 97, 113, 114, 112, 104, 101, 100, 96, 103, 102, 116, 62] (by decide +kernel)
theorem d3 : Done hN c0 SReg4.reg 421156582277640920173893205069159052630924004486796110886935464921813500297216 := Done.perm (A := COutE.left) COutE.all [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 20, 22, 23, 24, 25, 26, 27] (by decide +kernel)
end Out4
open Out4 in
/-- **No 21 lines with coherence at most `c0` have one of the triangulations of the register with these numbers** (all numbers). -/
theorem out4 : Done hN c0 SReg4.reg 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575 := (((d0.or d1).or d2).or d3).to (by decide +kernel)
end L21
#print axioms L21.out4
