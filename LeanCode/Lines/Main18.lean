import Lines.MainLow
import Lines.Main
import Lines.DegWord
import Lines.Fours

/-! # The end of a proof for `n` lines (18 to 24): one theorem for all cases

`Lines.unique_of_parts`: the parts that a case has to deliver, all at the same threshold `c0`, for a fixed best configuration `X` with the coherence `c`:
* `none`: no `n + 1` lines, * `facts`: what is known about the triangulation before the search, * `search`: the triangulations that the search leaves, * `out`: certificates of those that are not
the one of `X`, * `fin`: every realization of a triangulation of `X` is congruent to `X`. The hull is `Lines/GeoAnti.lean`. -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n m N : ℕ}

/-- a smaller threshold is easier -/
theorem SNoneL.anti {c0 c1 : ℝ} (h : SNoneL n c1) (l : c0 ≤ c1) : SNoneL n c0 := fun Z s => h Z (s.mono l)

/-- no `n` lines, so no more lines -/
theorem SNoneL.more {c0 : ℝ} (h : SNoneL n c0) (l : n ≤ m) : SNoneL m c0 := fun Z s =>
  h (fun i => Z (Fin.castLE l i)) ⟨fun i => s.1 _, fun i j ne => s.2 _ _ fun e => ne (Fin.castLE_injective l e)⟩

/-- **Uniqueness from the parts of a proof** -/
theorem unique_of_parts {h : N = n + n} {c0 c : ℝ} {P : Atlas N → Prop} {ends left : List (List (Triple N))} {X : Fin n → V} (h1 : c0 < 1) (h0 : 0 ≤ c) (hc : c ≤ c0)
    (none : SNoneL (n + 1) c0) (facts : SFactsL h c0 P) (search : SSearchL h c0 P (ends ++ left)) (out : ∀ l ∈ left, SOutL h c0 l) (fin : ∀ l ∈ ends, SEndL h c0 c l fun Y => CongruentL Y X) :
    ∀ Y : Fin n → V, SepL c Y → CongruentL Y X := PartsE.unique (c1 := c0) ⟨search, out, fin⟩ h1 h0 hc le_rfl none facts

/-- the usual form with one triangulation `M` of the best configuration -/
theorem unique_of_parts1 {h : N = n + n} {c0 c : ℝ} {P : Atlas N → Prop} {M : List (Triple N)} {left : List (List (Triple N))} {X : Fin n → V} (h1 : c0 < 1) (h0 : 0 ≤ c) (hc : c ≤ c0)
    (none : SNoneL (n + 1) c0) (facts : SFactsL h c0 P) (search : SSearchL h c0 P (M :: left)) (out : ∀ l ∈ left, SOutL h c0 l) (fin : SEndL h c0 c M fun Y => CongruentL Y X) :
    ∀ Y : Fin n → V, SepL c Y → CongruentL Y X :=
  unique_of_parts (ends := [M]) h1 h0 hc none facts search out fun l m => by rw [List.mem_singleton.mp m]; exact fin

/-- **No `n` lines at the smaller threshold `c0` of `n - 1` lines, from the search for `n` lines** at its own threshold `c2`: only the triangulations `ends` of the best configuration of `n` lines need
new certificates, at `c0`. -/
theorem SNoneL.of_case {h : N = n + n} {c0 c2 : ℝ} {P : Atlas N → Prop} {ends left : List (List (Triple N))} (h0 : 0 ≤ c2) (h1 : c2 < 1) (hc : c0 ≤ c2)
    (none : SNoneL (n + 1) c2) (facts : SFactsL h c2 P) (search : SSearchL h c2 P (ends ++ left)) (out : ∀ l ∈ left, SOutL h c2 l) (best : ∀ l ∈ ends, SOutL h c0 l) : SNoneL n c0 := fun X s =>
  OpenL.end (h := h) (c0 := c2) (P := P) (L := ends ++ left) (G := fun _ => False)
    ⟨none, exists_hullA.hullL h h0 h1, facts, search, fun l hl => (List.mem_append.mp hl).elim (fun m => (best l m).end_low hc le_rfl _) fun m => (out l m).toEnd hc _⟩ hc s

/-- what is known about the triangulation before the search: all degrees are between 4 and `D`, every 3-cycle of edges is a face, no path of three edges connects antipodal vertices -/
structure Known (τ : Equiv.Perm (Fin N)) (D : ℕ) (T : Atlas N) : Prop where
  lo : ∀ v, 4 ≤ (T.nbr v).card
  hi : ∀ v, (T.nbr v).card ≤ D
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  path3 : ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (τ x)

/-- `Known` and the facts about the neighbours: a vertex of degree `d` has at most `Fours.cap d` neighbours of degree 4, and the corners of two faces with a common edge have degrees with the sum at
least `low` -/
structure KnownW (τ : Equiv.Perm (Fin N)) (D low : ℕ) (T : Atlas N) : Prop extends Known τ D T where
  four : ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ Fours.cap (T.nbr v).card
  two : ∀ {v a b c}, T.Tri v a b → T.Tri v b c → low ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card

/-- the form for the test `Lines.Word.bad` of the search -/
theorem KnownW.stars {τ : Equiv.Perm (Fin N)} {D low : ℕ} {T : Atlas N} (K : KnownW τ D low T) : StarFacts T [] Fours.cap low :=
  ⟨fun z h => absurd (K.lo z) (by omega), K.four, fun t u _ _ _ _ => K.two t u⟩

theorem known_of {h : N = n + n} {c0 : ℝ} {D : ℕ} (h0 : 0 ≤ c0)
    (degrees : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D)
    (clique : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (no_path3 : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ {x u y}, T.edge x u → T.edge u y → ¬ T.edge y (tau h x)) :
    SFactsL h c0 (Known (tau h) D) := fun _ _ _ _ hX H =>
  have s := hX.lift h (by linarith)
  ⟨fun v => (degrees H s v).1, fun v => (degrees H s v).2, clique H s, fun _ _ _ a b => no_path3 H s a b⟩

theorem knownW_of {h : N = n + n} {c0 : ℝ} {D low : ℕ} (h0 : 0 ≤ c0)
    (degrees : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D)
    (clique : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (no_path3 : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ {x u y}, T.edge x u → T.edge u y → ¬ T.edge y (tau h x))
    (four : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ Fours.cap (T.nbr v).card)
    (two : ∀ {Y : Fin N → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → ∀ {v a b c}, T.Tri v a b → T.Tri v b c →
      4 ≤ (T.nbr v).card → 4 ≤ (T.nbr a).card → 4 ≤ (T.nbr b).card → 4 ≤ (T.nbr c).card → low ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card) :
    SFactsL h c0 (KnownW (tau h) D low) := fun _ _ _ _ hX H =>
  have s := hX.lift h (by linarith)
  have K := known_of (h := h) h0 degrees clique no_path3 _ _ _ _ hX H
  ⟨K, four H s, fun t u => two H s t u (K.lo _) (K.lo _) (K.lo _) (K.lo _)⟩

end Lines
#print axioms Lines.knownW_of
#print axioms Lines.KnownW.stars
#print axioms Lines.known_of
#print axioms Lines.SNoneL.of_case
#print axioms Lines.unique_of_parts
#print axioms Lines.SNoneL.more
