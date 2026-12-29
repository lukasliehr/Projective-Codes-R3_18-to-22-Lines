import Lines.CertLow

/-! # The end of a proof for `n` lines, with exits that lead directly to the best configuration

`PartsE`: what a case has to deliver, if the certificates are proved at a threshold `c1 ≤ c0` and those of the best triangulations end with "congruent to the best configuration" (`SEndL`). -/

namespace Lines
open Tammes Hull27

variable {n N : ℕ}

/-- `ends`: the triangulations of the best configuration `X` (one of each type), `left`: the others that the search leaves -/
structure PartsE (h : N = n + n) (c0 c1 c : ℝ) (P : Atlas N → Prop) (ends left : List (List (Triple N))) (X : Fin n → V) : Prop where
  search : SSearchL h c0 P (ends ++ left)
  out : ∀ l ∈ left, SOutL h c1 l
  fin : ∀ l ∈ ends, SEndL h c1 c l fun Y => CongruentL Y X

theorem PartsE.unique {h : N = n + n} {c0 c1 c : ℝ} {P : Atlas N → Prop} {ends left : List (List (Triple N))} {X : Fin n → V} (H : PartsE h c0 c1 c P ends left X) (h1 : c0 < 1) (h0 : 0 ≤ c)
    (hc : c ≤ c1) (hc1 : c1 ≤ c0) (none : SNoneL (n + 1) c0) (facts : SFactsL h c0 P) (Y : Fin n → V) (hY : SepL c Y) : CongruentL Y X :=
  unique_low h1 h0 hc hc1 none facts H.search H.out H.fin Y hY

end Lines
#print axioms Lines.PartsE.unique
