import L20.Facts
import L20.Ref
import L20.None21

/-! # 20 lines: the theorem from the search and the certificates

`lines20_of_search`: the hypotheses are the search, which leaves the maps `ends` of the best configuration and the maps `left`, the certificates `out` that exclude the maps `left`, and the
certificates `fin` for the maps of the best configuration `X`. -/

namespace L20
open Tammes Lines

theorem lines20_of_search {ends left : List (List (Triple 40))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (fin : ∀ (c : ℝ) (X : Fin 20 → V), IsX c X → ∀ l ∈ ends, SEndL hN c0 c l fun Y => CongruentL Y X) : Lines20 := by
  obtain ⟨c, X, r, b⟩ := exists_best
  exact lines20_of_parts b none21 known search out (fin c X r)

/-- no 20 lines at a smaller threshold `d`: only the maps `ends` need new certificates -/
theorem none20_of_search {d : ℝ} (hd : d ≤ c0) {ends left : List (List (Triple 40))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (best : ∀ l ∈ ends, SOutL hN d l) : SNoneL 20 d := none20_of_parts hd none21 known search out best

end L20
#print axioms L20.lines20_of_search
#print axioms L20.none20_of_search
