import Lines.Main18
import L18.Base
import L18.Statement

/-! # 18 lines: the main theorem from its parts

`lines18_of_parts`: for the best configuration `X` with the coherence `c` the theorem follows from the parts
* `none`: there are no 19 lines with coherence at most `c0`,
* `facts`: `Known`, the facts about the triangulation before the search,
* `search`: the triangulation of the hull is one of the list `ends` (those of `X`) or one of the list `left`,
* `out`: no 18 lines with coherence at most `c0` have a triangulation of the list `left`,
* `fin`: 18 lines with coherence at most `c` and a triangulation of the list `ends` are congruent to `X`. -/

namespace L18
open Tammes Hull27 Lines

/-- what is known about the triangulation before the search: all degrees are between 4 and 11, every 3-cycle of edges is a face, no path of three edges connects antipodal
vertices, a vertex of degree 4, 5, 6 has at most 1, 2, 3 neighbours of degree 4, and the corners of two faces with a common edge have degrees with the sum at least 19 -/
abbrev Known (T : Atlas 36) : Prop := Lines.KnownW (tau hN) 11 19 T

theorem Best.c_nonneg {c : ℝ} {X : Fin 18 → V} (b : Best c X) : 0 ≤ c := (le_trans (by positivity) b.lo)
theorem Best.c_le {c : ℝ} {X : Fin 18 → V} (b : Best c X) : c ≤ c0 := b.hi.trans (by unfold c0; norm_num)

/-- the facts from the theorems about the hull of points with coherence at most `c0` -/
theorem known_of (degrees : ∀ {Y : Fin 36 → V} {T : Atlas 36} {R g : Fin 36 → Fin 36 → ℝ}, IsHullA (tau hN) T c0 Y R g → Sep c0 Y → ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11)
    (clique : ∀ {Y : Fin 36 → V} {T : Atlas 36} {R g : Fin 36 → Fin 36 → ℝ}, IsHullA (tau hN) T c0 Y R g → Sep c0 Y → ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (no_path3 : ∀ {Y : Fin 36 → V} {T : Atlas 36} {R g : Fin 36 → Fin 36 → ℝ}, IsHullA (tau hN) T c0 Y R g → Sep c0 Y → ∀ {x u y}, T.edge x u → T.edge u y → ¬ T.edge y (tau hN x))
    (four : ∀ {Y : Fin 36 → V} {T : Atlas 36} {R g : Fin 36 → Fin 36 → ℝ}, IsHullA (tau hN) T c0 Y R g → Sep c0 Y → ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ Fours.cap (T.nbr v).card)
    (two : ∀ {Y : Fin 36 → V} {T : Atlas 36} {R g : Fin 36 → Fin 36 → ℝ}, IsHullA (tau hN) T c0 Y R g → Sep c0 Y → ∀ {v a b c}, T.Tri v a b → T.Tri v b c →
      4 ≤ (T.nbr v).card → 4 ≤ (T.nbr a).card → 4 ≤ (T.nbr b).card → 4 ≤ (T.nbr c).card → 19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card) :
    SFactsL hN c0 Known := Lines.knownW_of c0_nonneg degrees clique no_path3 four two

/-- **The main theorem from its parts** -/
theorem lines18_of_parts {c : ℝ} {X : Fin 18 → V} (b : Best c X) {P : Atlas 36 → Prop} {ends left : List (List (Triple 36))} (none : SNoneL 19 c0) (facts : SFactsL hN c0 P)
    (search : SSearchL hN c0 P (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l) (fin : ∀ l ∈ ends, SEndL hN c0 c l fun Y => CongruentL Y X) : Lines18 :=
  ⟨c, X, b, unique_of_parts c0_lt_one b.c_nonneg b.c_le none facts search out fin⟩

/-- **No 18 lines at a smaller threshold**, for the case of 17 lines: `best` are new certificates for the triangulations of the best configuration -/
theorem none18_of_parts {d : ℝ} (hd : d ≤ c0) {P : Atlas 36 → Prop} {ends left : List (List (Triple 36))} (none : SNoneL 19 c0) (facts : SFactsL hN c0 P)
    (search : SSearchL hN c0 P (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l) (best : ∀ l ∈ ends, SOutL hN d l) : SNoneL 18 d :=
  SNoneL.of_case c0_nonneg c0_lt_one hd none facts search out best

end L18
#print axioms L18.lines18_of_parts
#print axioms L18.none18_of_parts
