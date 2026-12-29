import L22.Search
import L22.End
import Lines.Goal18

/-! # 22 lines: from the exclusions and the end of the best map to the theorem

`L22.search` leaves the 14 maps `GenL.win ++ GenL.left5`. `lines22_of_end`: the 13 maps `left5` are excluded (`out`), and every realization of the map `win0` is congruent to the best configuration (`fin`).
`none22_of_end`: no 22 lines at a smaller threshold `d` (for 21 lines). -/

noncomputable section
namespace L22
open Tammes Hull27 Lines Lines.Price Lines.Pair

theorem search' : SSearchL hN c0 Known ([mapL hN GenL.win0] ++ GenL.left5.map (mapL hN)) := by
  have := search
  unfold F5.reg at this
  rw [List.map_append] at this
  exact this

theorem lines22_of_end (out : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F)) (fin : ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → SEndL hN c0 c (mapL hN GenL.win0) fun Y => CongruentL Y X) : Lines22 :=
  lines22_of_search search' (List.forall_mem_map.mpr out) fun c X r l hl => by rw [List.mem_singleton.mp hl]; exact fin c X r

theorem none22_of_end {d : ℝ} (hd : d ≤ c0) (out : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F)) (best : SOutL hN d (mapL hN GenL.win0)) : SNoneL 22 d :=
  none22_of_search hd search' (List.forall_mem_map.mpr out) fun l hl => by rw [List.mem_singleton.mp hl]; exact best
end L22
end
#print axioms L22.lines22_of_end
#print axioms L22.none22_of_end
