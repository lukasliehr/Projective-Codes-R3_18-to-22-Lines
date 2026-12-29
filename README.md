# Optimal packings of 18 to 22 lines in three-dimensional space

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains Lean 4 formalizations of the solution of the following problem for
18, 20, 21 and 22 lines: how should $n$ lines through the origin of $\mathbb{R}^3$ be placed so that
the least angle between two of them is as large as possible? For each of the four numbers the main
theorem says that a best set of $n$ lines exists, that it is unique up to orthogonal
transformations, how large its least angle is, where its lines lie, and which pairs of them have
the least angle. A set of lines through the origin is a set of points of the real projective plane,
and one with a large least angle is also called a *projective code*. The case of 19 lines is not
yet part of this repository; it will be added in a folder `19-Lines` of the same structure.

The problem has a second form. Around each of the $2n$ points in which the lines meet the unit
sphere draw the spherical cap whose angular radius is half the least angle. These caps have the
same size, and no two of them overlap. So the problem also asks how large $2n$ equal caps can be
that do not overlap and that come in $n$ pairs with opposite centres.

[![The best packing of 18 lines, rotating: 36 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](18-Lines/Visualization/18-lines.svg)](18-Lines)

[![The best packing of 20 lines, rotating: 40 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](20-Lines/Visualization/20-lines.svg)](20-Lines)

[![The best packing of 21 lines, rotating: 42 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](21-Lines/Visualization/21-lines.svg)](21-Lines)

[![The best packing of 22 lines, rotating: 44 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](22-Lines/Visualization/22-lines.svg)](22-Lines)

The figures show the best packings of 18, 20, 21 and 22 lines: the caps, and arcs between the
centres of caps that touch each other. Every case has its own folder; its figure and the number in
the first column of the following table lead to it. The table lists what is proved. In the last
column sets of lines that differ only by an orthogonal transformation count as one.

| Number of lines | Greatest least angle | Cosine of this angle | Pairs of lines at this angle | Best sets of lines |
| ---: | ---: | ---: | ---: | --- |
| [18](18-Lines) | 34.4087756074…° | 0.8250269564…, a root of a polynomial of degree 16 | 36 | one, with coordinates that are given up to $10^{-11}$ |
| 19 | | | | not yet part of this repository |
| [20](20-Lines) | 32.7072126142…° | 0.8414427677… | 39 | one, with coordinates that are given up to $10^{-11}$ |
| [21](21-Lines) | 32.2160602395…° | 0.8460437655… | 40 | one, with coordinates that are given up to $10^{-11}$ |
| [22](22-Lines) | 31.9051886435…° | 0.8489238293… | 42 | one, with coordinates that are given up to $10^{-11}$ |

For at most 17 lines the best packings are known, with a formalization in Lean; for 13 to 17 lines it
is in the repository
[Projective-Codes-R3_13-to-17-Lines](https://github.com/lukasliehr/Projective-Codes-R3_13-to-17-Lines).

## Preliminaries

A line through the origin is given by a unit vector $x$, and $-x$ gives the same line. A
*configuration* of $n$ lines is a family $Y=(y_0,\ldots,y_{n-1})$ of unit vectors of
$\mathbb{R}^3$. The angle between the lines of $x$ and $y$ is
$\angle(x,y)=\arccos|\langle x,y\rangle|\in[0,\pi/2]$, and the *least angle* of $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le n-1}\angle(y_i,y_j).
```

Two configurations $Y$ and $Z$ are *congruent* if the lines of $Y$ arise from those of $Z$ by an
orthogonal transformation of $\mathbb{R}^3$ and a relabelling, that is, if there are an orthogonal
map $U$, a permutation $\sigma$ of the labels and signs $\varepsilon_i\in\lbrace1,-1\rbrace$ with
$y_i=\varepsilon_i\,U z_{\sigma(i)}$ for all $i$.

## Formalized theorems

**Theorem.** Let $n\in\lbrace18,20,21,22\rbrace$. There is a configuration $X$ of $n$ lines with
$\theta(Y)\le\theta(X)$ for all configurations $Y$ of $n$ lines, and $\theta(Y)=\theta(X)$ holds if
and only if $Y$ is congruent to $X$. The angle $\theta(X)$ and the number of pairs of lines of $X$
at this angle are those of the table above.

The four theorems `optimal_18_lines`, `optimal_20_lines`, `optimal_21_lines` and `optimal_22_lines`
are the Lean formulations, one for each number of lines. Each of them is stated
in a file `Showcase<n>.lean`, which contains all definitions that the statement uses and imports
only Mathlib. The definitions of the angles and of congruent configurations are the same in the
four files, up to the number of lines. The following ones are from
[Showcase18.lean](18-Lines/Showcase18.lean).

```lean
abbrev Point := EuclideanSpace ℝ (Fin 3)

def IsConfiguration (Y : Fin 18 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 18 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 18 → Point) (i j : Fin 18) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 18 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 18)) (ε : Fin 18 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 18 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi
```

Here `Point` is the Euclidean space $\mathbb{R}^3$, a family `Y : Fin 18 → Point` has the members
`Y 0`, …, `Y 17`, `‖x‖` is the length and `inner ℝ x y` the inner product. `sInf S` is the greatest
lower bound of a set `S` of real numbers, here the smallest element of a finite set.
`Point ≃ₗᵢ[ℝ] Point` is the type of the orthogonal transformations of $\mathbb{R}^3$, and
`Equiv.Perm (Fin 18)` that of the permutations of the labels. `IsContact Y i j` says that the lines
`i` and `j` have the least angle, and `inDegrees` converts an angle from radians into degrees.

In the statements below `contacts` is the list of the pairs of lines at the least angle, which the
file gives in full. The folder `AnalyticArguments` of each case states its theorem in mathematical
language and proves it.

### 18 lines

The best configuration is a solution of a system of polynomial equations, and the theorem gives it
by decimals: `X₀` is a table of 18 vectors with twelve decimal places, and every coordinate of the
best configuration agrees with the table up to $10^{-11}$. The cosine of the greatest least angle is
a root of `cosinePolynomial`, a polynomial of degree 16.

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

### 20 lines

As for 18 lines, the theorem gives the best configuration by decimals: `X₀` is a table of 20
vectors with twelve decimal places.

```lean
theorem optimal_20_lines :
    ∃ X : Fin 20 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      32.7072126142 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 32.7072126143 ∧
      0.841442767737342 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.841442767737343 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 21 lines

As for 18 lines, the theorem gives the best configuration by decimals: `X₀` is a table of 21
vectors with twelve decimal places.

```lean
theorem optimal_21_lines :
    ∃ X : Fin 21 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      32.2160602395 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 32.2160602396 ∧
      0.846043765503558 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.846043765503559 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 22 lines

As for 18 lines, the theorem gives the best configuration by decimals: `X₀` is a table of 22
vectors with twelve decimal places.

```lean
theorem optimal_22_lines :
    ∃ X : Fin 22 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      31.9051886435 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 31.9051886436 ∧
      0.848923829346722 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.848923829346723 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proofs of the theorems `optimal_18_lines`, `optimal_20_lines`,
`optimal_21_lines` and `optimal_22_lines` in the files
[Showcase18_WithProofs.lean](18-Lines/Showcase18_WithProofs.lean),
[Showcase20_WithProofs.lean](20-Lines/Showcase20_WithProofs.lean),
[Showcase21_WithProofs.lean](21-Lines/Showcase21_WithProofs.lean) and
[Showcase22_WithProofs.lean](22-Lines/Showcase22_WithProofs.lean) compile and depend only on
`propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms. They use neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- `Showcase<n>.lean` in the folder of each case ([18](18-Lines/Showcase18.lean),
  [20](20-Lines/Showcase20.lean), [21](21-Lines/Showcase21.lean), [22](22-Lines/Showcase22.lean)):
  the definitions and the statement of the theorem, with `sorry` in place of the proof. Mathlib is
  its only import.
- `Showcase<n>_WithProofs.lean` ([18](18-Lines/Showcase18_WithProofs.lean),
  [20](20-Lines/Showcase20_WithProofs.lean), [21](21-Lines/Showcase21_WithProofs.lean),
  [22](22-Lines/Showcase22_WithProofs.lean)): the same definitions and the same statement with the
  complete proof, followed by a test of its axioms.
- `LeanCode/L<n>/Statement.lean` and `LeanCode/L<n>/Proof.lean` in the folder of each case: the
  theorem in the form of the library, with inner products in place of angles (`L18.Lines18`, …,
  `L22.Lines22`), and the end of its proof (`L18.lines18`, …, `L22.lines22`).
  [Lines/LeastAngle.lean](LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [Lines/GeoAnti.lean](LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [Lines/GenStep.lean](LeanCode/Lines/GenStep.lean): the steps of the search are sound,
  `Lines.Gen.runs_ok`.
- [Lines/CertPair.lean](LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [Lines/Loc.lean](LeanCode/Lines/Loc.lean): uniqueness in a neighbourhood of the best
  configuration, `Lines.LocK.unique_lines`.
- [Lines/Main18.lean](LeanCode/Lines/Main18.lean): optimality and uniqueness from the parts of the
  proof, `Lines.unique_of_parts`.
- `comparator.json` in the folder of each case: Comparator configuration for the theorem and its
  definitions in the two showcase files.

The file `LeanCode/README.md` in the folder of each case lists the modules of its proof with their
main theorems, and [LeanCode/README.md](LeanCode/README.md) describes the common libraries.

## Repository layout

| Path | Contents |
| --- | --- |
| [18-Lines](18-Lines), [20-Lines](20-Lines), [21-Lines](21-Lines), [22-Lines](22-Lines) | One folder for each number of lines. |
| [LeanCode](LeanCode) | The definitions, the checkers and the theorems that are common to all cases: 453 modules in the libraries `Lines` and `Tammes`. |
| [unpack.py](unpack.py) | Fetches the archives of the certificates, writes their data into the folders `LeanCode` of the cases and compares all archives and modules with their SHA-256 values. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lean project, the revision of Mathlib and the version of Lean. |

The folder of each case has the same structure:

| Path | Contents |
| --- | --- |
| `README.md` | The theorem and its statement in Lean. |
| `Showcase<n>.lean` | The statement of the theorem, with all definitions that it uses. It imports only Mathlib and has `sorry` in place of the proof. |
| `Showcase<n>_WithProofs.lean` | The same statement with its proof. |
| `comparator.json` | Comparator configuration for the theorem and its definitions. |
| `AnalyticArguments` | The proof in mathematical language, as TeX and PDF. |
| `LeanCode` | The readable Lean modules of the case. |
| `Certificates` | A description of the data of the certificates, with lists of the SHA-256 values. The archives are files of the [release](../../releases/tag/certificates) `certificates`. |
| `Visualization` | The figure, and the program that writes it. |

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](lake-manifest.json). The following commands fetch and unpack the data of all
cases and compile the showcase files with everything that they import:

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning
```

One case can be built alone. For 18 lines the commands are

```sh
python3 unpack.py 18
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase18 Showcase18_WithProofs
```

The proof for 21 lines has to show that there are no 22 lines at its angle, and it uses modules of the
case of 22 lines for this. So `unpack.py 21` writes the data of both cases.

In the same way the proof for 20 lines uses the theorem for 21 lines, and `unpack.py 20` writes the
data of the cases of 20, 21 and 22 lines.

`unpack.py` fetches the archives from the [release](../../releases/tag/certificates) `certificates` of
this repository. An archive that is already in the folder `Certificates` of its case is not fetched
again.

Each file `Showcase<n>.lean` produces one expected `sorry` warning.
