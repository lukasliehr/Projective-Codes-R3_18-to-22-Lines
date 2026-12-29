import Mathlib

/-!
# The optimal packing of 20 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 20`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `32.7072126142…°` (`optimal_20_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase20_WithProofs.lean`.
-/

noncomputable section

namespace Lines20

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty lines through the origin, given by twenty unit vectors. The lines have the labels
`0, …, 19`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 20 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 20 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 20 → Point) (i j : Fin 20) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 20)` is the type of the permutations
of the labels `0, …, 19`. -/
def Congruent (Y Z : Fin 20 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 20)) (ε : Fin 20 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 20 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Twenty vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 20 → Point :=
  ![!₂[-0.453060015435, -0.838068689079, -0.303936662479],
    !₂[-0.468977181045, 0.483204907936, 0.739306039882],
    !₂[-0.453060015435, -0.838068689079, 0.303936662479],
    !₂[0.837849782447, -0.445509401434, -0.315482353369],
    !₂[-0.755390815385, 0.004074395031, -0.655261867757],
    !₂[0.281564586075, 0.000000000000, 0.959542278312],
    !₂[-0.281564586075, 0.000000000000, 0.959542278312],
    !₂[-0.005265947269, -0.769630444062, -0.638467892201],
    !₂[-0.477311757519, -0.478759102337, -0.736860372163],
    !₂[-0.999966975389, 0.008127000107, 0.000000000000],
    !₂[0.844996263836, 0.433812031431, 0.312711425262],
    !₂[0.837849782447, -0.445509401434, 0.315482353369],
    !₂[-0.007499327526, -0.999971879648, 0.000000000000],
    !₂[-0.844996263836, -0.433812031431, 0.312711425262],
    !₂[0.477311757519, 0.478759102337, -0.736860372163],
    !₂[0.440920599713, -0.844773131045, -0.303228266842],
    !₂[0.468977181045, -0.483204907936, 0.739306039882],
    !₂[0.755390815385, -0.004074395031, -0.655261867757],
    !₂[-0.005265947269, -0.769630444062, 0.638467892201],
    !₂[-0.440920599713, 0.844773131045, -0.303228266842]]

/-- The 39 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 20 × Fin 20) :=
  [(0, 7), (0, 8), (0, 10), (0, 12), (1, 3), (1, 6), (1, 7), (2, 12), (2, 13), (2, 14), (2, 18),
   (3, 9), (3, 15), (3, 17), (4, 5), (4, 8), (4, 10), (4, 11), (5, 6), (5, 8), (5, 16),
   (6, 14), (6, 17), (7, 8), (7, 15), (8, 10), (9, 10), (9, 11), (9, 13), (11, 16), (11, 19),
   (12, 15), (12, 19), (13, 14), (13, 17), (14, 17), (14, 18), (16, 18), (18, 19)]

/-! ## The main theorem -/

/-- **The optimal packing of 20 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 20 lines have a greater least angle than `X`, and 20 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 19` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `32.7072126142…` degrees, and its cosine lies between `0.841442767737342` and
  `0.841442767737343`.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 39 pairs. -/
theorem optimal_20_lines :
    ∃ X : Fin 20 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      32.7072126142 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 32.7072126143 ∧
      0.841442767737342 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.841442767737343 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Lines20
