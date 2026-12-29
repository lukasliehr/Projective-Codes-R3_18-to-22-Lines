import L21.Facts
import L21.Ref
import L21.None22

/-! # 21 lines: the theorem from the search and the certificates

`lines21_of_search`: the hypotheses are the search, which leaves the maps `ends` of the best configuration and the maps `left`, the certificates `out` that exclude the maps `left`, and the
certificates `fin` for the maps of the best configuration `X`. -/

namespace L21
open Tammes Lines

theorem lines21_of_search {ends left : List (List (Triple 42))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (fin : ∀ (c : ℝ) (X : Fin 21 → V), IsX c X → ∀ l ∈ ends, SEndL hN c0 c l fun Y => CongruentL Y X) : Lines21 := by
  obtain ⟨c, X, r, b⟩ := exists_best
  exact lines21_of_parts b none22 known search out (fin c X r)

/-- no 21 lines at a smaller threshold `d`: only the maps `ends` need new certificates -/
theorem none21_of_search {d : ℝ} (hd : d ≤ c0) {ends left : List (List (Triple 42))} (search : SSearchL hN c0 Known (ends ++ left)) (out : ∀ l ∈ left, SOutL hN c0 l)
    (best : ∀ l ∈ ends, SOutL hN d l) : SNoneL 21 d := none21_of_parts hd none22 known search out best

end L21
#print axioms L21.lines21_of_search
#print axioms L21.none21_of_search
