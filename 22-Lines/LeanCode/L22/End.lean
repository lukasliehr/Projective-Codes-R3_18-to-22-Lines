import L22.Facts
import L22.Ref
import L22.Low

/-! # 22 lines: the theorem from the search and the certificates

`lines22_of_search`: the hypotheses are the search, which leaves the maps `ends` of the best configuration and the maps `left`, the certificates `out` that exclude the maps `left`, and the
certificates `fin` for the maps of the best configuration `X`. -/

namespace L22
open Tammes Lines

theorem lines22_of_search {ends left : List (List (Triple 44))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (fin : ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → ∀ l ∈ ends, SEndL hN c0 c l fun Y => CongruentL Y X) : Lines22 := by
  obtain ⟨c, X, r, b⟩ := exists_best
  exact lines22_of_parts b none23 known search out (fin c X r)

/-- no 22 lines at a smaller threshold `d`: only the maps `ends` need new certificates -/
theorem none22_of_search {d : ℝ} (hd : d ≤ c0) {ends left : List (List (Triple 44))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (best : ∀ l ∈ ends, SOutL hN d l) : SNoneL 22 d := none22_of_parts hd none23 known search out best

end L22
#print axioms L22.lines22_of_search
#print axioms L22.none22_of_search
