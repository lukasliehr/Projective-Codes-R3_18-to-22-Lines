import Lines.Model

/-! # The theorem for 18 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L18
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 18 → Fin 3 → ℤ := ![
      ![810528655314, -504055416561, 298280800507], ![56200379496, 336883085155, -939867705734], ![998629884751, 0, 52329277484], ![-263649120101, 217112498924, 939867705734],
      ![-841789123313, -449910697717, 298280800507], ![-499314942376, 864838849173, 52329277484], ![-371442099339, -643356588125, -669419948430],
      ![-841789123313, 449910697717, 298280800507], ![794325646442, 0, 607492195344], ![31260468000, -953966114277, 298280800507], ![-319849499598, -119770586231, -939867705734],
      ![371442099339, -643356588125, 669419948430], ![397162823221, 687906188697, -607492195344], ![-499314942376, -864838849173, 52329277484], ![-397162823221, 687906188697, 607492195344],
      ![-810528655314, -504055416561, -298280800507], ![-31260468000, -953966114277, -298280800507], ![742884198677, 0, -669419948430]]

/-- the equation of degree 16 for the coherence of the best configuration -/
def Q (c : ℝ) : ℝ := 9297 * c ^ 16 + 58056 * c ^ 15 + 235808 * c ^ 14 - 28424 * c ^ 13 - 318716 * c ^ 12 - 59736 * c ^ 11 + 213872 * c ^ 10 + 57432 * c ^ 9 - 90482 * c ^ 8 - 38056 * c ^ 7 + 13824 * c ^ 6
  + 10344 * c ^ 5 + 1684 * c ^ 4 + 312 * c ^ 3 + 240 * c ^ 2 + 72 * c + 9

/-- the best configuration `X` and its coherence `c`: the interval for `c`, the coordinates up to `10⁻¹¹`, exactly 36 pairs with the coherence `c` -/
structure Best (c : ℝ) (X : Fin 18 → V) : Prop where
  lo : 825026956421288 / 10 ^ 15 ≤ c
  hi : c ≤ 825026956421289 / 10 ^ 15
  eq : Q c = 0
  sep : SepL c X
  near : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11
  card : {p : Fin 18 × Fin 18 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 36

/-- There is such a configuration `X`, and every set of 18 lines with coherence at most `c` is congruent to `X`. -/
def Lines18 : Prop := ∃ (c : ℝ) (X : Fin 18 → V), Best c X ∧ ∀ Y : Fin 18 → V, SepL c Y → CongruentL Y X

end L18
