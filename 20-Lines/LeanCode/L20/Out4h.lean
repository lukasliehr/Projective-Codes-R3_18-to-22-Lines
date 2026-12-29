import L20.COutKa
import L20.COutKb
import L20.COutKc
import L20.COutKd
import L20.COutKe
import L20.COutKf
import L20.COutKg
import L20.COutKi
import Lines.DonePerm
import L20.SReg4h
import Lines.RegCover

/-! # 20 lines: the maps of the search of the family 4h are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `SReg4h.reg`; `Done.perm`: the set was compiled before the register existed, the list tells where its maps stand. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Lines Lines.Pair
namespace Out4h
theorem d0 : Done hN c0 SReg4h.reg 56539538274553306317643637860530521623090740201937009872754600805243924875 := Done.perm (A := COutKa.left) COutKa.all [294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 439, 381, 456, 440, 434, 369, 374, 367, 379, 380] (by decide +kernel)
theorem d1 : Done hN c0 SReg4h.reg 1644213047449680184102951643013590260030543890036 := Done.perm (A := COutKb.left) COutKb.all [458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 496, 510, 509, 491, 497, 521] (by decide +kernel)
theorem d2 : Done hN c0 SReg4h.reg 105312291668557186697918114795997908158447695310521407397308680192 := Done.perm (A := COutKc.left) COutKc.all [401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 425, 415] (by decide +kernel)
theorem d3 : Done hN c0 SReg4h.reg 63672919405866580782613356701677991947665310809813948707109259858718591617990554598506496 := Done.perm (A := COutKd.left) COutKd.all [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] (by decide +kernel)
theorem d4 : Done hN c0 SReg4h.reg 162988490353296794245019467379902681423227858570672185907294270810482401864265795797619048448 := Done.perm (A := COutKe.left) COutKe.all [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide +kernel)
theorem d5 : Done hN c0 SReg4h.reg 16524087853527893156948451632752380516956894808860527651691746139383822495747172927917290160128 := Done.perm (A := COutKf.left) COutKf.all [183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270] (by decide +kernel)
theorem d6 : Done hN c0 SReg4h.reg 254629497041810902131428733143939876331103218122823593016638677983675040847008445730127872 := Done.perm (A := COutKg.left) COutKg.all [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel)
theorem d7 : Done hN c0 SReg4h.reg 4071834472389978182398847631481099026818748555606201729570515607968220484306106056966144 := Done.perm (A := COutKi.left) COutKi.all [319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332] (by decide +kernel)
end Out4h
open Out4h in
/-- **No 20 lines with coherence at most `c0` have one of the triangulations of the register with these numbers** (all besides []). -/
theorem out4h : Done hN c0 SReg4h.reg 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304191 := (((((((d0.or d1).or d2).or d3).or d4).or d5).or d6).or d7).to (by decide +kernel)
end L20
#print axioms L20.out4h
