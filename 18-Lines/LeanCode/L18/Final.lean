import L18.Goal
import L18.SReg4

/-! # 18 lines: from the search, the exclusions and the end of the best map to the theorem

`lines18_of_reg`: the search leaves the 371 maps `SReg5.reg` and the 845 maps `SReg4.reg` (`L18.search`). Number 199 of the first list is the map of the best configuration (`fin`), all others are
excluded (`out5`, `out4`). -/

noncomputable section
namespace L18
open Tammes Hull27 Lines Lines.Price Lines.Pair

theorem lines18_of_reg (search : SSearchL hN c0 Known ((SReg5.reg ++ SReg4.reg).map (mapL hN))) (out5 : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F)) (out4 : ∀ F ∈ SReg4.reg, SOutL hN c0 (mapL hN F))
    (fin : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → SEndL hN c0 c (mapL hN GenL.win0) fun Y => CongruentL Y X) : Lines18 := by
  refine lines18_of_search (ends := [mapL hN GenL.win0]) (left := (GenL.left5 ++ SReg4.reg).map (mapL hN)) (fun X T R g hX H K => ?_) (List.forall_mem_map.mpr (SOutL.either out5 out4))
    fun c X r l hl => by rw [List.mem_singleton.mp hl]; exact fin c X r
  obtain ⟨l, hl, σ, a, b⟩ := search X T R g hX H K
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  refine ⟨_, ?_, σ, a, b⟩
  rcases List.mem_append.mp hF with m | m
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
    by_cases q : i = 199
    · subst q
      have w := reg5_win
      rw [List.getElem?_eq_getElem hi] at w
      have w := Option.some.inj w
      rw [← e, w]
      exact List.mem_append_left _ (List.mem_singleton_self _)
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, q, e⟩)))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ m))
end L18
end
#print axioms L18.lines18_of_reg
