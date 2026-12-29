import L18.Facts
import L18.Ref
import L18.None19

/-! # 18 lines: the theorem from the search and the certificates

`lines18_of_search`: the hypotheses are the search, which leaves the maps `ends` of the best configuration and the maps `left`, the certificates `out` that exclude the maps `left`, and the
certificates `fin` for the maps of the best configuration `X`. -/

namespace L18
open Tammes Lines

theorem lines18_of_search {ends left : List (List (Triple 36))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (fin : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → ∀ l ∈ ends, SEndL hN c0 c l fun Y => CongruentL Y X) : Lines18 := by
  obtain ⟨c, X, r, b⟩ := exists_best
  exact lines18_of_parts b none19 known search out (fin c X r)

/-- no 18 lines at a smaller threshold `d`: only the maps `ends` need new certificates -/
theorem none18_of_search {d : ℝ} (hd : d ≤ c0) {ends left : List (List (Triple 36))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (best : ∀ l ∈ ends, SOutL hN d l) : SNoneL 18 d := none18_of_parts hd none19 known search out best

end L18
#print axioms L18.lines18_of_search
#print axioms L18.none18_of_search
