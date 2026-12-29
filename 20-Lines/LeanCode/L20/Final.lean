import L20.Half5
import L20.Out4f
import L20.Out4g
import L20.Out4h
import L20.Out4i
import L20.Out4n
import L20.Out4e
import L20.Out5

/-! # 20 lines: all maps are excluded or have an end; only the search is a hypothesis here

`out5`: 1489 of the 1496 maps with least degree 5 are excluded, the other seven have an end (`Half5.ends5`). `all..`: the maps `SReg4f.reg` (56), `SReg4g.reg` (2409), `SReg4h.reg` (313), `SReg4i.reg` (693), `SReg4n.reg` (100), `SReg4e.reg` (14) with a vertex of degree 4 are excluded, none of them has an end. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Hull27 Lines Lines.Price Lines.Pair
theorem all4f : ∀ F ∈ SReg4f.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4f.reg) (W := []) (k := 56) (m := 2 ^ 56 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4f.to (by decide +kernel)).out F)
theorem all4g : ∀ F ∈ SReg4g.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4g.reg) (W := []) (k := 2409) (m := 2 ^ 2409 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4g.to (by decide +kernel)).out F)
theorem all4h : ∀ F ∈ SReg4h.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4h.reg) (W := []) (k := 313) (m := 2 ^ 313 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4h.to (by decide +kernel)).out F)
theorem all4i : ∀ F ∈ SReg4i.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4i.reg) (W := []) (k := 693) (m := 2 ^ 693 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4i.to (by decide +kernel)).out F)
theorem all4n : ∀ F ∈ SReg4n.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4n.reg) (W := []) (k := 100) (m := 2 ^ 100 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4n.to (by decide +kernel)).out F)
theorem all4e : ∀ F ∈ SReg4e.reg, SOutL hN c0 (mapL hN F) := fun F h =>
  ((Cover.of_masks (R := SReg4e.reg) (W := []) (k := 14) (m := 2 ^ 14 - 1) (w := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)) F h).elim (fun h => nomatch h)
    ((out4e.to (by decide +kernel)).out F)
/-- **20 lines, from the search alone** -/
theorem lines20_of_maps (search : SSearchL hN c0 Known ((SReg4f.reg ++ (SReg4g.reg ++ (SReg4h.reg ++ (SReg4i.reg ++ (SReg4n.reg ++ (SReg4e.reg ++ (SReg5.reg))))))).map (mapL hN))) : Lines20 :=
  Half5.lines20_of_cover (R4 := SReg4f.reg ++ (SReg4g.reg ++ (SReg4h.reg ++ (SReg4i.reg ++ (SReg4n.reg ++ (SReg4e.reg)))))) search (fun F h => by simp only [List.mem_append] at h ⊢; tauto) (out5.to (by decide +kernel))
    (SOutL.either all4f (SOutL.either all4g (SOutL.either all4h (SOutL.either all4i (SOutL.either all4n (all4e))))))
end L20
end
#print axioms L20.lines20_of_maps
