import L22.F5E
import L22.F4E
import L22.Facts
import L22.N4J
import L22.N5J

/-! # 22 lines: the search

`search`: the triangulation of 22 lines is one of the maps `F5.reg`, up to the numbering, without hypotheses; `search_of`: if the small maps of the units do not occur (`t4`, `t5`, proved by `N4J.tabs`, `N5J.tabs`). The case split: a vertex of degree 4 exists (family 4, root of degree 4, 32 lists)
or not (family 5, 10 lists). -/

set_option maxRecDepth 100000
noncomputable section
namespace L22
open Tammes Lines Lines.Gen Lines.Pair Lines.Price
/-- every list of degrees belongs to one of the two families -/
theorem split : (Cl.keep.all fun l => (F4.qs.any fun q => isCls 4 l 5 F4.dg q) || (Fam5.qs.any fun q => isCls 4 l 4 Fam5.dg q)) = true := by decide +kernel
theorem search_of (t4 : F4.Tabs F4.No) (t5 : F5.Tabs F5.No) : SSearchL hN c0 Known (F5.reg.map fun F => full hN (triQ 44 22 F)) := fun X T R g hX H K => by
  have s : Tammes.Sep c0 (lift hN X) := hX.lift hN (by linarith [c0_nonneg])
  obtain ⟨l, hl, D⟩ := lists hX H
  have one : OneOf (F := F5.F) hN F5.reg T := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp split l hl) with q | q
    · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp q
      exact F4.result t4 ⟨_, R, g, H, s, K, q, hq, D.isClass e⟩
    · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp q
      exact F5.result t5 ⟨_, R, g, H, s, K, q, hq, D.isClass e⟩
  obtain ⟨w, hw, σ, a, b⟩ := one
  exact ⟨_, List.mem_map_of_mem hw, σ, a, Or.inl b⟩
/-- **The search of 22 lines** -/
theorem search : SSearchL hN c0 Known (F5.reg.map fun F => full hN (triQ 44 22 F)) :=
  search_of (F4.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4J.tabs H s F) (F5.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N5J.tabs H s F)
end L22
end
#print axioms L22.search
#print axioms L22.search_of
