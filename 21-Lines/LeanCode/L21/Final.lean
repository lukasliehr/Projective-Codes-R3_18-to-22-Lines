import L21.Half5
import L21.Out4

/-! # 21 lines: all triangulations of the search are excluded or have an end; only the search is a hypothesis here

`Half5.lines21_of_root4`: least degree 5 (446 maps: 439 excluded, 7 with an end). `out4`: the 320 maps `SReg4.reg` with a vertex of degree 4 are excluded, none of them has an end. -/

set_option maxRecDepth 100000
noncomputable section
namespace L21
open Tammes Hull27 Lines Lines.Price Lines.Pair
theorem out4_all : ∀ F ∈ SReg4.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4.reg) (W := []) (k := 320) (m := 2 ^ 320 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4.to (by decide +kernel)).out F)
/-- **21 lines, from the search alone** -/
theorem lines21_of_maps (search : SSearchL hN c0 Known ((SReg5.reg ++ SReg4.reg).map (mapL hN))) : Lines21 := Half5.lines21_of_root4 search out4_all
end L21
end
#print axioms L21.lines21_of_maps
