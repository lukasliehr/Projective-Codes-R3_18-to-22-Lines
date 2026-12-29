# The optimal packing of 20 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 20 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The least angle is

```math
\arccos 0.841442767737342\ldots=32.7072126142\ldots^\circ .
```

A rotation by $180^\circ$ maps the set of the 20 lines to itself.

![The best packing of 20 lines, rotating: 40 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/20-lines.svg)

## Formalized theorem

`optimal_20_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase20.lean](Showcase20.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is a table of 20 vectors with twelve decimal places, which the best
configuration `X` agrees with up to $10^{-11}$ in every coordinate, `contacts` is the list of the 39
pairs of lines at the least angle, `leastAngle X` is the least angle in radians, and `inDegrees`
converts an angle from radians into degrees.

```lean
theorem optimal_20_lines :
    ∃ X : Fin 20 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      32.7072126142 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 32.7072126143 ∧
      0.841442767737342 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.841442767737343 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_20_lines` in
[Showcase20_WithProofs.lean](Showcase20_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), the Lean modules of
the proof are described in [LeanCode](LeanCode), and the data of the certificates in
[Certificates](Certificates). The proof also uses modules of the cases of [21 lines](../21-Lines)
and [22 lines](../22-Lines). The [README](../README.md#building) of the repository gives the
commands that build the case.
