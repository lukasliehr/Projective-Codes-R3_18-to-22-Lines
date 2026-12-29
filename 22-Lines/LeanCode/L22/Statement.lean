import Lines.Model

/-! # The theorem for 22 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L22
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 22 → Fin 3 → ℤ := ![
      ![524557679277, 828262857629, -197027611728], ![700088731970, -493689352427, -515893972313], ![717335121673, 442650169152, -538043818814], ![528515214509, 0, 848923829347],
      ![445944177159, -823476939398, 350741387830], ![47356993034, 998750437078, 15964950606], ![-979575515357, 40148847189, -197027611728], ![936124037529, -25539483609, -350741387830],
      ![276710791216, -539208342017, 795415301540], ![841264754033, -540387577553, 15964950606], ![742013852312, -399905353820, 538043818814], ![24678730638, -842555522972, -538043818814],
      ![-777591886765, -359449950575, -515893972313], ![490179860370, 797937455789, 350741387830], ![264257607254, -457707602051, -848923829347],
      ![-455017836080, 868411704819, 197027611728], ![264257607254, 457707602051, -848923829347], ![-888621747067, -458362859524, 15964950606], ![-605323517727, 29965596314, 795415301540],
      ![328612726512, 509242745703, 795415301540], ![0, 0, 1000000000000], ![77503154795, 853139303003, -515893972313]]

/-- the best configuration `X` and its coherence `c`: the interval for `c`, the coordinates up to `10⁻¹¹`, exactly 42 pairs with the coherence `c` -/
structure Best (c : ℝ) (X : Fin 22 → V) : Prop where
  lo : 848923829346722 / 10 ^ 15 ≤ c
  hi : c ≤ 848923829346723 / 10 ^ 15
  sep : SepL c X
  near : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11
  card : {p : Fin 22 × Fin 22 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 42

/-- There is such a configuration `X`, and every set of 22 lines with coherence at most `c` is congruent to `X`. -/
def Lines22 : Prop := ∃ (c : ℝ) (X : Fin 22 → V), Best c X ∧ ∀ Y : Fin 22 → V, SepL c Y → CongruentL Y X

end L22
