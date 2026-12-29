import Lines.Model

/-! # The theorem for 20 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L20
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 20 → Fin 3 → ℤ := ![
      ![-453060015435, -838068689079, -303936662479], ![-468977181045, 483204907936, 739306039882], ![-453060015435, -838068689079, 303936662479],
      ![837849782447, -445509401434, -315482353369], ![-755390815385, 4074395031, -655261867757], ![281564586075, 0, 959542278312], ![-281564586075, 0, 959542278312],
      ![-5265947269, -769630444062, -638467892201], ![-477311757519, -478759102337, -736860372163], ![-999966975389, 8127000107, 0], ![844996263836, 433812031431, 312711425262],
      ![837849782447, -445509401434, 315482353369], ![-7499327526, -999971879648, 0], ![-844996263836, -433812031431, 312711425262], ![477311757519, 478759102337, -736860372163],
      ![440920599713, -844773131045, -303228266842], ![468977181045, -483204907936, 739306039882], ![755390815385, -4074395031, -655261867757], ![-5265947269, -769630444062, 638467892201],
      ![-440920599713, 844773131045, -303228266842]]

/-- the best configuration `X` and its coherence `c`: the interval for `c`, the coordinates up to `10⁻¹¹`, exactly 39 pairs with the coherence `c` -/
structure Best (c : ℝ) (X : Fin 20 → V) : Prop where
  lo : 841442767737342 / 10 ^ 15 ≤ c
  hi : c ≤ 841442767737343 / 10 ^ 15
  sep : SepL c X
  near : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11
  card : {p : Fin 20 × Fin 20 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 39

/-- There is such a configuration `X`, and every set of 20 lines with coherence at most `c` is congruent to `X`. -/
def Lines20 : Prop := ∃ (c : ℝ) (X : Fin 20 → V), Best c X ∧ ∀ Y : Fin 20 → V, SepL c Y → CongruentL Y X

end L20
