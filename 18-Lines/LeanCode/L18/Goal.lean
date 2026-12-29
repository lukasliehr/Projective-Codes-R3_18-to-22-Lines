import L18.End
import L18.GenL
import Lines.Goal18
import Lines.OutCover18

/-! # 18 lines: from the families of the search to the theorem

A family `f = (k, dg, qs)`: the triangulations whose degrees have the letters `dg` (`k` of them) with one of the counts `qs` (`Lines.Gen.InF`). `lines18_of_families`: the hypotheses are the
family theorems, the exclusions `out` of the maps `left` and the end `fin` of the best map. `lines18_of_two`: the same for the two families of the search, least degree 5 with the register `SReg5.reg` (371 maps)
and least degree 4 with a register `left4`. -/

set_option maxRecDepth 100000
noncomputable section
namespace L18
open Tammes Hull27 Lines Lines.Price Lines.Pair

/-- the map of the best configuration is number 199 of the register -/
theorem reg5_win : SReg5.reg[199]? = some GenL.win0 := by decide +kernel

theorem ShowsL.of_reg5 {left4 : List ℕ} {T : Atlas 36} (k : ShowsL hN SReg5.reg T) : ShowsL hN (GenL.win ++ (GenL.left5 ++ left4)) T := by
  obtain ⟨F, hF, s⟩ := k.erase reg5_win
  exact ⟨F, by rw [← List.append_assoc]; exact List.mem_append_left _ hF, s⟩

theorem ShowsL.of_reg4 {left4 : List ℕ} {T : Atlas 36} (k : ShowsL hN left4 T) : ShowsL hN (GenL.win ++ (GenL.left5 ++ left4)) T := by
  obtain ⟨F, hF, s⟩ := k
  exact ⟨F, List.mem_append_right _ (List.mem_append_right _ hF), s⟩

variable {left : List ℕ}
/-- **18 lines from the families of the search** -/
theorem lines18_of_families {Fs : List (ℕ × ℕ × List ℕ)} (e : (Cl.keep.all fun l => Fs.any fun f => f.2.2.any fun q => isCls 4 l f.1 f.2.1 q) = true)
    (fam : ∀ f ∈ Fs, ∀ T, Gen.InF hN c0 11 19 f.1 f.2.1 f.2.2 T → ShowsL hN (GenL.win ++ left) T) (out : ∀ F ∈ left, SOutL hN c0 (mapL hN F))
    (fin : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → SEndL hN c0 c (mapL hN GenL.win0) fun Y => CongruentL Y X) : Lines18 :=
  lines18_of_search (SSearchL.of_families c0_nonneg (fun _ _ _ _ hX H => lists hX H) e fam) (List.forall_mem_map.mpr out) fun c X r =>
    SEndL.all fun F hF => by rw [List.mem_singleton.mp hF]; exact fin c X r

/-- the same at a smaller threshold `d` -/
theorem none18_of_families {d : ℝ} (hd : d ≤ c0) {Fs : List (ℕ × ℕ × List ℕ)} (e : (Cl.keep.all fun l => Fs.any fun f => f.2.2.any fun q => isCls 4 l f.1 f.2.1 q) = true)
    (fam : ∀ f ∈ Fs, ∀ T, Gen.InF hN c0 11 19 f.1 f.2.1 f.2.2 T → ShowsL hN (GenL.win ++ left) T) (out : ∀ F ∈ left, SOutL hN c0 (mapL hN F)) (best : SOutL hN d (mapL hN GenL.win0)) : SNoneL 18 d :=
  none18_of_search hd (SSearchL.of_families c0_nonneg (fun _ _ _ _ hX H => lists hX H) e fam) (List.forall_mem_map.mpr out)
    (List.forall_mem_map.mpr fun F hF => by rw [List.mem_singleton.mp hF]; exact best)

/-- **18 lines from the two families**: least degree 5 (letters `dg5`, counts `qs5`, the register `SReg5.reg`) and least degree 4 (`left4`). `F5.result` is `s5`. -/
theorem lines18_of_two {left4 : List ℕ} {k5 k4 dg5 dg4 : ℕ} {qs5 qs4 : List ℕ} (e : (Cl.keep.all fun l => (qs5.any fun q => isCls 4 l k5 dg5 q) || (qs4.any fun q => isCls 4 l k4 dg4 q)) = true)
    (s5 : ∀ T, Gen.InF hN c0 11 19 k5 dg5 qs5 T → ShowsL hN SReg5.reg T) (s4 : ∀ T, Gen.InF hN c0 11 19 k4 dg4 qs4 T → ShowsL hN left4 T)
    (out5 : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F)) (out4 : ∀ F ∈ left4, SOutL hN c0 (mapL hN F))
    (fin : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → SEndL hN c0 c (mapL hN GenL.win0) fun Y => CongruentL Y X) : Lines18 :=
  lines18_of_families (left := GenL.left5 ++ left4) (Fs := [(k5, dg5, qs5), (k4, dg4, qs4)])
    (List.all_eq_true.mpr fun l hl => by
      have h := List.all_eq_true.mp e l hl
      simpa only [List.any_cons, List.any_nil, Bool.or_false] using h)
    (fun f hf T I => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ShowsL.of_reg5 (s5 T I)
      · exact ShowsL.of_reg4 (s4 T I))
    (SOutL.either out5 out4) fin
end L18
end
#print axioms L18.lines18_of_families
#print axioms L18.none18_of_families
#print axioms L18.lines18_of_two
