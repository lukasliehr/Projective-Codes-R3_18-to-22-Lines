import Mathlib
import Lines.LeastAngle
import L22.Proof

/-!
# The optimal packing of 22 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 22`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `31.9051886435…°` (`optimal_22_lines`).

The definitions and the statement are the same as in `Showcase22.lean`. The proof uses the theorem
`L22.lines22` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq mem_list_of_card)
open Tammes.LeastDistance (cosSum degrees_between tableInner)

namespace Lines22

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-two lines through the origin, given by twenty-two unit vectors. The lines have the labels
`0, …, 21`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 22 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 22 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 22 → Point) (i j : Fin 22) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 22)` is the type of the permutations
of the labels `0, …, 21`. -/
def Congruent (Y Z : Fin 22 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 22)) (ε : Fin 22 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 22 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Twenty-two vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 22 → Point :=
  ![!₂[0.524557679277, 0.828262857629, -0.197027611728],
    !₂[0.700088731970, -0.493689352427, -0.515893972313],
    !₂[0.717335121673, 0.442650169152, -0.538043818814],
    !₂[0.528515214509, 0.000000000000, 0.848923829347],
    !₂[0.445944177159, -0.823476939398, 0.350741387830],
    !₂[0.047356993034, 0.998750437078, 0.015964950606],
    !₂[-0.979575515357, 0.040148847189, -0.197027611728],
    !₂[0.936124037529, -0.025539483609, -0.350741387830],
    !₂[0.276710791216, -0.539208342017, 0.795415301540],
    !₂[0.841264754033, -0.540387577553, 0.015964950606],
    !₂[0.742013852312, -0.399905353820, 0.538043818814],
    !₂[0.024678730638, -0.842555522972, -0.538043818814],
    !₂[-0.777591886765, -0.359449950575, -0.515893972313],
    !₂[0.490179860370, 0.797937455789, 0.350741387830],
    !₂[0.264257607254, -0.457707602051, -0.848923829347],
    !₂[-0.455017836080, 0.868411704819, 0.197027611728],
    !₂[0.264257607254, 0.457707602051, -0.848923829347],
    !₂[-0.888621747067, -0.458362859524, 0.015964950606],
    !₂[-0.605323517727, 0.029965596314, 0.795415301540],
    !₂[0.328612726512, 0.509242745703, 0.795415301540],
    !₂[0.000000000000, 0.000000000000, 1.000000000000],
    !₂[0.077503154795, 0.853139303003, -0.515893972313]]

/-- The 42 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 22 × Fin 22) :=
  [(0, 2), (0, 5), (0, 13), (0, 17), (0, 21), (1, 7), (1, 14), (1, 15), (1, 18), (2, 7), (2, 16),
   (2, 17), (2, 18), (3, 10), (3, 12), (3, 19), (3, 20), (4, 10), (4, 15), (4, 21), (5, 11),
   (5, 15), (6, 7), (6, 9), (6, 10), (6, 12), (6, 17), (8, 10), (8, 16), (8, 21), (9, 10),
   (9, 15), (11, 13), (11, 14), (11, 15), (11, 19), (12, 13), (12, 19), (14, 18), (14, 20),
   (16, 20), (16, 21)]

/-! ## Preparations for the proof -/

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 22) (k : Fin 3) : X₀ i k = (L22.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, L22.table]

/-- For all pairs that are not in the list `contacts`, the absolute value of the inner product in the
table is clearly smaller than the cosine of the least angle (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 22, i < j → (i, j) ∉ contacts →
    |tableInner L22.table i j| + 10 ^ 14 < 848923829346722 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The optimal packing of 22 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 22 lines have a greater least angle than `X`, and 22 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 21` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `31.9051886435…` degrees, and its cosine lies between `0.848923829346722` and
  `0.848923829346723`.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 42 pairs. -/
theorem optimal_22_lines :
    ∃ X : Fin 22 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      31.9051886435 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 31.9051886436 ∧
      0.848923829346722 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.848923829346723 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, ⟨lo, hi, sep, coord, card⟩, unique⟩ := L22.lines22
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X i) (X j)| = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 848923829346722) (by push_cast; exact lo) card far h
  -- the least angle of `X` is `arccos c`
  have least : leastAngle X = Real.arccos c :=
    least_eq sep (a := 0) (b := 2) (by decide) ((mem 0 2 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastAngle X) = c := by rw [least, Real.cos_arccos (by linarith) h1]
  have degrees := degrees_between (d₁ := 31.9051886435) (d₂ := 31.9051886436)
    (r₁ := 0.5568505902992085) (r₂ := 0.5568505903000822) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 2) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; linarith
  · rw [cosine]; linarith
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines22

end

#print axioms Lines22.optimal_22_lines
