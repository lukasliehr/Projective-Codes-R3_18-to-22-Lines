import L20.RegCover01Core
import L20.RegArea01D
import L20.RegSlab01D

/-! 20 lines: end region of the best configurations -/

namespace Zone.Cover01
open Tammes Lines Lines.LocK L20.V01
noncomputable section
abbrev co := act perm bp

private theorem all_step {α : Type} {xs : List α} {f : α → Bool} (k : Nat)
    (a : (xs.take k).all f = true) (b : (xs.drop k).all f = true) : xs.all f = true := by
  calc xs.all f = (xs.take k ++ xs.drop k).all f := by rw [List.take_append_drop]
       _ = true := by simp only [List.all_append, a, b, Bool.and_self]

private theorem area_direct0 : ((Area01.box.drop 0).take 19).all (window pid [] [bp]) = true := by decide +kernel
private theorem area_direct1 : ((Area01.box.drop 19).take 19).all (window pid [] [bp]) = true := by decide +kernel
private theorem area_direct2 : ((Area01.box.drop 38).take 19).all (window pid [] [bp]) = true := by decide +kernel
private theorem area_direct3 : ((Area01.box.drop 57).take 19).all (window pid [] [bp]) = true := by decide +kernel
private theorem area_direct4 : ((Area01.box.drop 76).take 19).all (window pid [] [bp]) = true := by decide +kernel
private theorem area_direct5 : ((Area01.box.drop 95).take 19).all (window pid [] [bp]) = true := by decide +kernel
theorem area_direct : Area01.box.all (window pid [] [bp]) = true :=
  all_step 19 area_direct0 (all_step 19 area_direct1 (all_step 19 area_direct2 (all_step 19 area_direct3 (all_step 19 area_direct4 (all_step 19 area_direct5 (by decide +kernel))))))

private theorem area_moved0 : ((Area01.box.drop 0).take 19).all (window perm [] [co]) = true := by decide +kernel
private theorem area_moved1 : ((Area01.box.drop 19).take 19).all (window perm [] [co]) = true := by decide +kernel
private theorem area_moved2 : ((Area01.box.drop 38).take 19).all (window perm [] [co]) = true := by decide +kernel
private theorem area_moved3 : ((Area01.box.drop 57).take 19).all (window perm [] [co]) = true := by decide +kernel
private theorem area_moved4 : ((Area01.box.drop 76).take 19).all (window perm [] [co]) = true := by decide +kernel
private theorem area_moved5 : ((Area01.box.drop 95).take 19).all (window perm [] [co]) = true := by decide +kernel
theorem area_moved : Area01.box.all (window perm [] [co]) = true :=
  all_step 19 area_moved0 (all_step 19 area_moved1 (all_step 19 area_moved2 (all_step 19 area_moved3 (all_step 19 area_moved4 (all_step 19 area_moved5 (by decide +kernel))))))

private theorem slab_direct0 : ((Slab01.box.drop 0).take 19).all (window pid [bp,co] []) = true := by decide +kernel
private theorem slab_direct1 : ((Slab01.box.drop 19).take 19).all (window pid [bp,co] []) = true := by decide +kernel
private theorem slab_direct2 : ((Slab01.box.drop 38).take 19).all (window pid [bp,co] []) = true := by decide +kernel
private theorem slab_direct3 : ((Slab01.box.drop 57).take 19).all (window pid [bp,co] []) = true := by decide +kernel
private theorem slab_direct4 : ((Slab01.box.drop 76).take 19).all (window pid [bp,co] []) = true := by decide +kernel
private theorem slab_direct5 : ((Slab01.box.drop 95).take 19).all (window pid [bp,co] []) = true := by decide +kernel
theorem slab_direct : Slab01.box.all (window pid [bp,co] []) = true :=
  all_step 19 slab_direct0 (all_step 19 slab_direct1 (all_step 19 slab_direct2 (all_step 19 slab_direct3 (all_step 19 slab_direct4 (all_step 19 slab_direct5 (by decide +kernel))))))

theorem join {c : ℝ} {X : Fin 20 → V}
    (area : ∀ Z : Fin 20 → V, SepL c Z → NearR Area01.box Area01.unit faces (prodT tab) (lift h40 Z) → CongruentL Z X)
    (slab : ∀ Z : Fin 20 → V, SepL c Z → NearR Slab01.box Slab01.unit faces (prodT tab) (lift h40 Z) → CongruentL Z X) :
    SUniqueL h40 c X edges faces (prodT tab) ((band : ℝ) / 10^24) := by
  intro Z hZ ini
  have sub {p : Equiv.Perm (Fin 40)} (hp : Comm h40 p) {b : Region}
      (reg : ∀ W : Fin 20 → V, SepL c W → NearR b 1000000 faces (prodT tab) (lift h40 W) → CongruentL W X)
      (near : NearR b 1000000 faces (prodT tab) (lift h40 (pull h40 p Z))) : CongruentL Z X :=
    (hp.congruent Z).symm.trans (reg _ ((hp.congruent Z).sepL hZ) near)
  by_cases a : val Z bp ≤ (threshold : ℝ)
  · apply sub (Comm.refl h40) area
    apply to_region area_direct (Comm.refl h40) ini ini.2
    · simp
    · simpa using a
  by_cases b : val Z co ≤ (threshold : ℝ)
  · apply sub comm area
    apply to_region area_moved comm ini (perm_ori ini.2)
    · simp
    · simpa using b
  · apply sub (Comm.refl h40) slab
    apply to_region slab_direct (Comm.refl h40) ini ini.2
    · simpa using And.intro (le_of_not_ge a) (le_of_not_ge b)
    · simp
end
end Zone.Cover01
