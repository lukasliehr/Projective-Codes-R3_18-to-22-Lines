import Lines.Model

/-! # The theorem for 21 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L21
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 21 → Fin 3 → ℤ := ![
      ![-809256285757, 0, 587455754898], ![0, 0, 1000000000000], ![732159586046, 526947718358, -431588279125], ![134867762221, -986771056547, -89964263321],
      ![-250073945104, 769648463922, 587455754898], ![-727406815974, 533489345157, 431588279125], ![980151473940, -176662161932, -89964263321], ![689119786058, -719041272660, 89964263321],
      ![-250073945104, -769648463922, 587455754898], ![-274907306609, 859160945397, -431588279125], ![470899162797, 877587835947, -89964263321], ![533113446513, 0, 846043765504],
      ![164741114902, -507021017230, 846043765504], ![431297838159, -313356221659, -846043765504], ![896798612901, 433195890129, 89964263321], ![282597450125, 856662266301, 431588279125],
      ![431297838159, 313356221659, -846043765504], ![164741114902, 507021017230, 846043765504], ![-654702087982, -475668910093, -587455754898],
      ![654702087982, -475668910093, 587455754898], ![-902061645286, 4042947703, -431588279125]]

/-- the best configuration `X` and its coherence `c`: the interval for `c`, the coordinates up to `10⁻¹¹`, exactly 40 pairs with the coherence `c` -/
structure Best (c : ℝ) (X : Fin 21 → V) : Prop where
  lo : 846043765503558 / 10 ^ 15 ≤ c
  hi : c ≤ 846043765503559 / 10 ^ 15
  sep : SepL c X
  near : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11
  card : {p : Fin 21 × Fin 21 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 40

/-- There is such a configuration `X`, and every set of 21 lines with coherence at most `c` is congruent to `X`. -/
def Lines21 : Prop := ∃ (c : ℝ) (X : Fin 21 → V), Best c X ∧ ∀ Y : Fin 21 → V, SepL c Y → CongruentL Y X

end L21
