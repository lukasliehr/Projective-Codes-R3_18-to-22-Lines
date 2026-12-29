import Mathlib
import Lines.LeastAngle
import L20.Proof

/-!
# The optimal packing of 20 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 20`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `32.7072126142…°` (`optimal_20_lines`).

The definitions and the statement are the same as in `Showcase20.lean`. The proof uses the theorem
`L20.lines20` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq mem_list_of_card)
open Tammes.LeastDistance (cosSum degrees_between tableInner)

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

/-! ## Preparations for the proof -/

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 20) (k : Fin 3) : X₀ i k = (L20.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, L20.table]

/-- For all pairs that are not in the list `contacts`, the absolute value of the inner product in the
table is clearly smaller than the cosine of the least angle (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 20, i < j → (i, j) ∉ contacts →
    |tableInner L20.table i j| + 10 ^ 14 < 841442767737342 * 10 ^ 9 := by
  decide +kernel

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
  obtain ⟨c, X, ⟨lo, hi, sep, coord, card⟩, unique⟩ := L20.lines20
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X i) (X j)| = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 841442767737342) (by push_cast; exact lo) card far h
  -- the least angle of `X` is `arccos c`
  have least : leastAngle X = Real.arccos c :=
    least_eq sep (a := 0) (b := 7) (by decide) ((mem 0 7 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastAngle X) = c := by rw [least, Real.cos_arccos (by linarith) h1]
  have degrees := degrees_between (d₁ := 32.7072126142) (d₂ := 32.7072126143)
    (r₁ := 0.5708485492682743) (r₂ := 0.5708485492691479) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 7) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; linarith
  · rw [cosine]; linarith
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines20

end

#print axioms Lines20.optimal_20_lines
