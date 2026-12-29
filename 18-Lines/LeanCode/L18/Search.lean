import L18.F5E
import L18.N5J
import L18.F4E
import L18.N4J
import L18.Facts

/-! # 18 lines: the search

`search`: the triangulation of 18 lines is one of the maps `reg`, up to the numbering and the orientation, without hypotheses; `search_of`: if the small maps of the units do not occur (`t<f>`, proved by `N<f>J.tabs`). -/

set_option maxRecDepth 100000
noncomputable section
namespace L18
open Tammes Lines Lines.Gen Lines.Pair Lines.Price
/-- the complete maps of all families -/
def reg : List ℕ := F5.reg ++ F4.reg
/-- every list of degrees belongs to one of the families 5, 4 -/
theorem split : (Cl.keep.all fun l => (F5.qs.any fun q => isCls 4 l 5 F5.dg q) || (F4.qs.any fun q => isCls 4 l 6 F4.dg q)) = true := by decide +kernel
theorem search_of (t5 : F5.Tabs F5.No) (t4 : F4.Tabs F4.No) : SSearchL hN c0 Known (reg.map fun F => full hN (triQ 36 18 F)) := fun X T R g hX H K => by
  have s : Tammes.Sep c0 (lift hN X) := hX.lift hN (by linarith [c0_nonneg])
  obtain ⟨l, hl, D⟩ := lists hX H
  have one : ∃ w ∈ reg, ∃ σ, Comm hN σ ∧ Shows T σ (full hN (triQ 36 18 w)) := by
    have q := List.all_eq_true.mp split l hl
    simp only [Bool.or_eq_true] at q
    rcases q with q | q
    · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp q
      obtain ⟨w, hw, r⟩ := F5.result t5 ⟨_, R, g, H, s, K, q, hq, D.isClass e⟩
      exact ⟨w, List.mem_append_left _ (hw), r⟩
    · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp q
      obtain ⟨w, hw, r⟩ := F4.result t4 ⟨_, R, g, H, s, K, q, hq, D.isClass e⟩
      exact ⟨w, List.mem_append_right _ hw, r⟩
  obtain ⟨w, hw, σ, a, b⟩ := one
  exact ⟨_, List.mem_map_of_mem hw, σ, a, Or.inl b⟩
/-- **The search of 18 lines** -/
theorem search : SSearchL hN c0 Known (reg.map fun F => full hN (triQ 36 18 F)) :=
  search_of (F5.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N5J.tabs H s F) (F4.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4J.tabs H s F)
end L18
end
#print axioms L18.search
#print axioms L18.search_of
