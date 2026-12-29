import Lines.Main18
import Lines.CertPairEnd
import Lines.PriceCls
import Lines.Fam18R

/-! # From the families of a case to the form of the main theorem

`ShowsL h L T`: the triangulation `T` is, up to a renumbering that respects the antipodes, one of the maps of the list `L` of numerals. `SSearchL.of`: the search theorem of a case from this, for `L` divided into
the maps of the best configuration and the others. `SSearchL.of_families`: the same from the families of a case. -/

noncomputable section
namespace Lines
open Tammes Hull27 Lines.Pair Lines.Price
variable {n N : ℕ} [NeZero N] {h : N = n + n} {c0 : ℝ} {P : Atlas N → Prop}

/-- the triangulation with the numeral `F` -/
abbrev mapL (h : N = n + n) (F : ℕ) : List (Triple N) := full h (triQ N n F)

/-- `T` is one of the maps `L` -/
def ShowsL (h : N = n + n) (L : List ℕ) (T : Atlas N) : Prop := ∃ F ∈ L, ∃ σ, Comm h σ ∧ Shows T σ (mapL h F)

theorem ShowsL.mono {L M : List ℕ} {T : Atlas N} (k : ShowsL h L T) (e : (L.all fun F => M.any (Nat.beq F)) = true) : ShowsL h M T := by
  obtain ⟨F, hF, s⟩ := k
  obtain ⟨G, hG, g⟩ := List.any_eq_true.mp (List.all_eq_true.mp e F hF)
  exact ⟨F, Nat.eq_of_beq_eq_true g ▸ hG, s⟩

/-- **The search theorem**: every triangulation with the property `P` is one of the maps `W` of the best configuration or one of the maps `L` -/
theorem SSearchL.of {W L : List ℕ} (k : ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), SepL c0 X → IsHullA (tau h) T c0 (lift h X) R g → P T → ShowsL h (W ++ L) T) :
    SSearchL h c0 P (W.map (mapL h) ++ L.map (mapL h)) := fun X T R g hX H hP => by
  obtain ⟨F, hF, σ, a, b⟩ := k X T R g hX H hP
  exact ⟨mapL h F, by rw [← List.map_append]; exact List.mem_map_of_mem hF, σ, a, Or.inl b⟩

/-- the maps `L`, each of them in a list `A` or `B` of excluded maps -/
theorem SOutL.either {A B : List ℕ} (a : ∀ F ∈ A, SOutL h c0 (mapL h F)) (b : ∀ F ∈ B, SOutL h c0 (mapL h F)) : ∀ F ∈ A ++ B, SOutL h c0 (mapL h F) := fun F hF => (List.mem_append.mp hF).elim (a F) (b F)

theorem SOutL.sub {A L : List ℕ} (a : ∀ F ∈ A, SOutL h c0 (mapL h F)) (e : (L.all fun F => A.any (Nat.beq F)) = true) : ∀ l ∈ L.map (mapL h), SOutL h c0 l := fun l hl => by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  obtain ⟨G, hG, g⟩ := List.any_eq_true.mp (List.all_eq_true.mp e F hF)
  exact Nat.eq_of_beq_eq_true g ▸ a G hG

/-- the ends of the maps `W` from those of the single maps -/
theorem SEndL.all {c : ℝ} {W : List ℕ} {G : (Fin n → V) → Prop} (k : ∀ F ∈ W, SEndL h c0 c (mapL h F) G) : ∀ l ∈ W.map (mapL h), SEndL h c0 c l G := fun l hl => by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  exact k F hF

/-- **The search theorem from the families.** `Ls`: the lists of degrees that are possible (`Deg T lo l`). A family `f = (k, dg, qs)` treats the triangulations with the letters `dg` and one of the counts `qs`
(`Lines.Gen.InF`). Every list belongs to a family, and every family leads to the maps `W ++ L`. -/
theorem SSearchL.of_families {D low lo : ℕ} {W L : List ℕ} {Ls : List (List ℕ)} {Fs : List (ℕ × ℕ × List ℕ)} (h0 : 0 ≤ c0)
    (lists : ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), SepL c0 X → IsHullA (tau h) T c0 (lift h X) R g → ∃ l ∈ Ls, Deg T lo l)
    (e : (Ls.all fun l => Fs.any fun f => f.2.2.any fun q => isCls lo l f.1 f.2.1 q) = true)
    (fam : ∀ f ∈ Fs, ∀ T, Gen.InF h c0 D low f.1 f.2.1 f.2.2 T → ShowsL h (W ++ L) T) :
    SSearchL h c0 (KnownW (tau h) D low) (W.map (mapL h) ++ L.map (mapL h)) := SSearchL.of fun X T R g hX H K => by
  obtain ⟨l, hl, C⟩ := lists X T R g hX H
  obtain ⟨f, hf, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp e l hl)
  obtain ⟨q, hq, i⟩ := List.any_eq_true.mp e
  exact fam f hf T ⟨lift h X, R, g, H, hX.lift h (by linarith), K, q, hq, C.isClass i⟩
end Lines
end
#print axioms Lines.SSearchL.of
#print axioms Lines.SOutL.sub
#print axioms Lines.SSearchL.of_families
