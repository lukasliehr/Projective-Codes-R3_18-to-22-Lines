import Mathlib
import Lines.LeastAngle
import L18.Proof

/-!
# The optimal packing of 18 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 18`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `34.4087756074…°` (`optimal_18_lines`).

The definitions and the statement are the same as in `Showcase18.lean`. The proof uses the theorem
`L18.lines18` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq mem_list_of_card)
open Tammes.LeastDistance (cosSum degrees_between tableInner)

namespace Lines18

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eighteen lines through the origin, given by eighteen unit vectors. The lines have the labels
`0, …, 17`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 18 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 18 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 18 → Point) (i j : Fin 18) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 18)` is the type of the permutations
of the labels `0, …, 17`. -/
def Congruent (Y Z : Fin 18 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 18)) (ε : Fin 18 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 18 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Eighteen vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 18 → Point :=
  ![!₂[0.810528655314, -0.504055416561, 0.298280800507],
    !₂[0.056200379496, 0.336883085155, -0.939867705734],
    !₂[0.998629884751, 0.000000000000, 0.052329277484],
    !₂[-0.263649120101, 0.217112498924, 0.939867705734],
    !₂[-0.841789123313, -0.449910697717, 0.298280800507],
    !₂[-0.499314942376, 0.864838849173, 0.052329277484],
    !₂[-0.371442099339, -0.643356588125, -0.669419948430],
    !₂[-0.841789123313, 0.449910697717, 0.298280800507],
    !₂[0.794325646442, 0.000000000000, 0.607492195344],
    !₂[0.031260468000, -0.953966114277, 0.298280800507],
    !₂[-0.319849499598, -0.119770586231, -0.939867705734],
    !₂[0.371442099339, -0.643356588125, 0.669419948430],
    !₂[0.397162823221, 0.687906188697, -0.607492195344],
    !₂[-0.499314942376, -0.864838849173, 0.052329277484],
    !₂[-0.397162823221, 0.687906188697, 0.607492195344],
    !₂[-0.810528655314, -0.504055416561, -0.298280800507],
    !₂[-0.031260468000, -0.953966114277, -0.298280800507],
    !₂[0.742884198677, 0.000000000000, -0.669419948430]]

/-- A polynomial of degree 16 with integer coefficients. The cosine of the greatest possible least
angle is one of its roots. -/
def cosinePolynomial (t : ℝ) : ℝ :=
  9297 * t ^ 16 + 58056 * t ^ 15 + 235808 * t ^ 14 - 28424 * t ^ 13 - 318716 * t ^ 12
    - 59736 * t ^ 11 + 213872 * t ^ 10 + 57432 * t ^ 9 - 90482 * t ^ 8 - 38056 * t ^ 7
    + 13824 * t ^ 6 + 10344 * t ^ 5 + 1684 * t ^ 4 + 312 * t ^ 3 + 240 * t ^ 2 + 72 * t + 9

/-- The 36 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 18 × Fin 18) :=
  [(0, 2), (0, 5), (0, 8), (0, 11), (1, 3), (1, 10), (1, 11), (1, 12), (2, 4), (2, 7), (2, 8),
   (2, 15), (3, 10), (3, 14), (3, 17), (4, 12), (4, 13), (4, 17), (5, 7), (5, 9), (5, 14),
   (5, 16), (6, 10), (6, 15), (6, 16), (7, 14), (7, 17), (8, 10), (8, 15), (9, 11), (9, 12),
   (9, 13), (12, 13), (13, 15), (13, 16), (14, 16)]

/-! ## Preparations for the proof -/

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 18) (k : Fin 3) : X₀ i k = (L18.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, L18.table]

/-- For all pairs that are not in the list `contacts`, the absolute value of the inner product in the
table is clearly smaller than the cosine of the least angle (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 18, i < j → (i, j) ∉ contacts →
    |tableInner L18.table i j| + 10 ^ 14 < 825026956421288 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The optimal packing of 18 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 18 lines have a greater least angle than `X`, and 18 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 17` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `34.4087756074…` degrees, and its cosine lies between `0.825026956421288` and
  `0.825026956421289`. The cosine is a root of the polynomial
  `cosinePolynomial` of degree 16.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 36 pairs. -/
theorem optimal_18_lines :
    ∃ X : Fin 18 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      34.4087756074 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 34.4087756075 ∧
      0.825026956421288 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.825026956421289 ∧
      cosinePolynomial (Real.cos (leastAngle X)) = 0 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, ⟨lo, hi, root, sep, coord, card⟩, unique⟩ := L18.lines18
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X i) (X j)| = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 825026956421288) (by push_cast; exact lo) card far h
  -- the least angle of `X` is `arccos c`
  have least : leastAngle X = Real.arccos c :=
    least_eq sep (a := 0) (b := 2) (by decide) ((mem 0 2 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastAngle X) = c := by rw [least, Real.cos_arccos (by linarith) h1]
  have degrees := degrees_between (d₁ := 34.4087756074) (d₂ := 34.4087756075)
    (r₁ := 0.6005464259297108) (r₂ := 0.6005464259305843) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 2) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; linarith
  · rw [cosine]; linarith
  · rw [cosine]; exact root
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines18

end

#print axioms Lines18.optimal_18_lines
