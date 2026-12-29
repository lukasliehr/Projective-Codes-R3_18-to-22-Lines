import Mathlib

/-!
# The optimal packing of 21 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 21`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `32.2160602395…°` (`optimal_21_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase21_WithProofs.lean`.
-/

noncomputable section

namespace Lines21

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-one lines through the origin, given by twenty-one unit vectors. The lines have the labels
`0, …, 20`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 21 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 21 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 21 → Point) (i j : Fin 21) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 21)` is the type of the permutations
of the labels `0, …, 20`. -/
def Congruent (Y Z : Fin 21 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 21)) (ε : Fin 21 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 21 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Twenty-one vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 21 → Point :=
  ![!₂[-0.809256285757, 0.000000000000, 0.587455754898],
    !₂[0.000000000000, 0.000000000000, 1.000000000000],
    !₂[0.732159586046, 0.526947718358, -0.431588279125],
    !₂[0.134867762221, -0.986771056547, -0.089964263321],
    !₂[-0.250073945104, 0.769648463922, 0.587455754898],
    !₂[-0.727406815974, 0.533489345157, 0.431588279125],
    !₂[0.980151473940, -0.176662161932, -0.089964263321],
    !₂[0.689119786058, -0.719041272660, 0.089964263321],
    !₂[-0.250073945104, -0.769648463922, 0.587455754898],
    !₂[-0.274907306609, 0.859160945397, -0.431588279125],
    !₂[0.470899162797, 0.877587835947, -0.089964263321],
    !₂[0.533113446513, 0.000000000000, 0.846043765504],
    !₂[0.164741114902, -0.507021017230, 0.846043765504],
    !₂[0.431297838159, -0.313356221659, -0.846043765504],
    !₂[0.896798612901, 0.433195890129, 0.089964263321],
    !₂[0.282597450125, 0.856662266301, 0.431588279125],
    !₂[0.431297838159, 0.313356221659, -0.846043765504],
    !₂[0.164741114902, 0.507021017230, 0.846043765504],
    !₂[-0.654702087982, -0.475668910093, -0.587455754898],
    !₂[0.654702087982, -0.475668910093, 0.587455754898],
    !₂[-0.902061645286, 0.004042947703, -0.431588279125]]

/-- The 40 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 21 × Fin 21) :=
  [(0, 2), (0, 6), (0, 13), (0, 16), (1, 11), (1, 12), (1, 13), (1, 16), (1, 17), (2, 10),
   (2, 14), (2, 16), (3, 4), (3, 9), (3, 15), (4, 5), (4, 13), (4, 17), (5, 6), (5, 7),
   (5, 13), (6, 20), (7, 9), (7, 19), (8, 9), (8, 10), (8, 12), (8, 16), (9, 12), (10, 15),
   (11, 18), (11, 19), (11, 20), (12, 19), (14, 18), (14, 20), (15, 17), (15, 18), (17, 18),
   (19, 20)]

/-! ## The main theorem -/

/-- **The optimal packing of 21 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 21 lines have a greater least angle than `X`, and 21 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 20` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `32.2160602395…` degrees, and its cosine lies between `0.846043765503558` and
  `0.846043765503559`.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 40 pairs. -/
theorem optimal_21_lines :
    ∃ X : Fin 21 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      32.2160602395 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 32.2160602396 ∧
      0.846043765503558 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.846043765503559 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Lines21
