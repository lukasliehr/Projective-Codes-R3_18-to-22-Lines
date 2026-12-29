# The optimal packing of 18 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 18 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The least angle is

```math
\arccos 0.825026956421288\ldots=34.4087756074\ldots^\circ ,
```

and its cosine is a root of a polynomial of degree 16 with integer coefficients, `cosinePolynomial`
below. A rotation by $120^\circ$ maps the set of the 18 lines to itself.

![The best packing of 18 lines, rotating: 36 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/18-lines.svg)

## Formalized theorem

`optimal_18_lines` is the Lean formulation of this theorem. The following declarations are from
[Showcase18.lean](Showcase18.lean), which contains all definitions that the statement uses and
imports only Mathlib. In them `X₀` is a table of 18 vectors with twelve decimal places, which the best
configuration `X` agrees with up to $10^{-11}$ in every coordinate, `contacts` is the list of the 36
pairs of lines at the least angle, `leastAngle X` is the least angle in radians, and `inDegrees`
converts an angle from radians into degrees.

```lean
def cosinePolynomial (t : ℝ) : ℝ :=
  9297 * t ^ 16 + 58056 * t ^ 15 + 235808 * t ^ 14 - 28424 * t ^ 13 - 318716 * t ^ 12
    - 59736 * t ^ 11 + 213872 * t ^ 10 + 57432 * t ^ 9 - 90482 * t ^ 8 - 38056 * t ^ 7
    + 13824 * t ^ 6 + 10344 * t ^ 5 + 1684 * t ^ 4 + 312 * t ^ 3 + 240 * t ^ 2 + 72 * t + 9

theorem optimal_18_lines :
    ∃ X : Fin 18 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      34.4087756074 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 34.4087756075 ∧
      0.825026956421288 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.825026956421289 ∧
      cosinePolynomial (Real.cos (leastAngle X)) = 0 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_18_lines` in
[Showcase18_WithProofs.lean](Showcase18_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), the Lean modules of the
proof are described in [LeanCode](LeanCode), and the data of the certificates in
[Certificates](Certificates). The [README](../README.md#building) of the repository gives the commands
that build the case.
