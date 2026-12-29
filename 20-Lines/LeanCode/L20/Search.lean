import L20.J7
import L20.J8
import L20.D4eE
import L20.D5E
import L20.D4fE
import L20.D4gE
import L20.D4hE
import L20.D4iE
import L20.D4nE
import L20.N4fJ
import L20.N4gJ
import L20.N4hJ
import L20.N4iJ
import L20.N4nJ
import L20.N4eJ
import L20.N5J
import L20.Facts

/-! # 20 lines: the search

`search`: the triangulation of 20 lines is one of the maps `reg`, up to the numbering and the orientation, without hypotheses; `search_of`: if the small maps of the units do not occur (`t<f>`, proved by `N<f>J.tabs`). -/

set_option maxRecDepth 100000
noncomputable section
namespace L20
open Tammes Lines Lines.Gen Lines.Pair Lines.Price
/-- the complete maps of all families -/
def reg : List ℕ := D4f.reg ++ (D4g.reg ++ (D4h.reg ++ (D4i.reg ++ (D4n.reg ++ (D4e.reg ++ (D5.reg))))))
/-- every list of degrees belongs to one of the groups J7, J8, D4e, D5 -/
theorem split : (Cl.keep.all fun l => ((D4f.qs.any fun q => isCls 4 l 4 D4f.dg q)) || ((D4i.qs.any fun q => isCls 4 l 5 D4i.dg q)) || ((D4e.qs.any fun q => isCls 4 l 6 D4e.dg q)) || ((D5.qs.any fun q => isCls 4 l 5 D5.dg q))) = true := by decide +kernel
theorem search_of (t4f : D4f.Tabs D4f.No) (t4g : D4g.Tabs D4g.No) (t4h : D4h.Tabs D4h.No) (t4i : D4i.Tabs D4i.No) (t4n : D4n.Tabs D4n.No) (t4e : D4e.Tabs D4e.No) (t5 : D5.Tabs D5.No) : SSearchL hN c0 Known (reg.map fun F => full hN (triQ 40 20 F)) := fun X T R g hX H K => by
  have s : Tammes.Sep c0 (lift hN X) := hX.lift hN (by linarith [c0_nonneg])
  obtain ⟨l, hl, D⟩ := lists hX H
  have one : ∃ w ∈ reg, ∃ σ, Comm hN σ ∧ Shows T σ (full hN (triQ 40 20 w)) := by
    have q := List.all_eq_true.mp split l hl
    simp only [Bool.or_eq_true] at q
    rcases q with ((q | q) | q) | q
    · obtain ⟨q0, hq0, e0⟩ := List.any_eq_true.mp q
      rcases J7.result t4f t4g ⟨_, R, g, H, s, K, q0, hq0, D.isClass e0⟩ with ⟨w, hw, r⟩ | ⟨w, hw, r⟩
      · exact ⟨w, List.mem_append_left _ hw, r⟩
      · exact ⟨w, List.mem_append_right _ (List.mem_append_left _ hw), r⟩
    · obtain ⟨q0, hq0, e0⟩ := List.any_eq_true.mp q
      rcases J8.result t4h t4i t4n ⟨_, R, g, H, s, K, q0, hq0, D.isClass e0⟩ with ⟨w, hw, r⟩ | ⟨w, hw, r⟩ | ⟨w, hw, r⟩
      · exact ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)), r⟩
      · exact ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))), r⟩
      · exact ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))), r⟩
    · obtain ⟨q0, hq0, e0⟩ := List.any_eq_true.mp q
      obtain ⟨w, hw, r⟩ := D4e.result t4e ⟨_, R, g, H, s, K, q0, hq0, D.isClass e0⟩
      exact ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))))), r⟩
    · obtain ⟨q0, hq0, e0⟩ := List.any_eq_true.mp q
      obtain ⟨w, hw, r⟩ := D5.result t5 ⟨_, R, g, H, s, K, q0, hq0, D.isClass e0⟩
      exact ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hw)))))), r⟩
  obtain ⟨w, hw, σ, a, b⟩ := one
  exact ⟨_, List.mem_map_of_mem hw, σ, a, Or.inl b⟩
/-- **The search of 20 lines** -/
theorem search : SSearchL hN c0 Known (reg.map fun F => full hN (triQ 40 20 F)) :=
  search_of (D4f.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4fJ.tabs H s F) (D4g.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4gJ.tabs H s F) (D4h.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4hJ.tabs H s F) (D4i.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4iJ.tabs H s F) (D4n.tabs fun _ ⟨⟨_, _, _, H, s, _, F⟩, _⟩ => N4nJ.tabs H s F) (D4e.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N4eJ.tabs H s F) (D5.tabs fun _ ⟨_, _, _, H, s, _, F⟩ => N5J.tabs H s F)
end L20
end
#print axioms L20.search
#print axioms L20.search_of
