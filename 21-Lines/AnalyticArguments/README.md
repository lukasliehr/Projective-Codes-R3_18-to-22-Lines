# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text covers the case of 21 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase21.lean](../Showcase21.lean), gives the plan of
  the proof, and proves that the configuration exists. Lean files: `Statement`, `RefA` to `RefD`, `Ref`, `Lines/Ref`, `Tammes/Ref…`.
* Section 2 passes from the lines to the points where they meet the unit sphere, and to a triangulation of the
  sphere that is invariant under the antipodal map. Lean files: `Lines/GeoAnti`, `Lines/GeoPair`, `Tammes/Geo…`.
* Section 3 proves the inequality for a triangulation and reduces it to finitely many sums of integers from a
  table. Lean files: `Tammes/MainHull`, `Tammes/Face…`, `Lines/CertModel`.
* Section 4 shows that there are no 22 lines at the angle $\arccos c_0$. Lean files: `None22`.
* Section 5 contains the first consequences for the triangulation: every vertex has between four and eleven
  neighbours, no path of three edges leads from a point to its antipode, and only few combinations of small numbers of
  neighbours occur. Lean files: `Low…`, `Ess`, `Lines/DegLocal`, `Lines/Low3…`, `Lines/GeoEss`, `Fours`, `Diamond`.
* Section 6 determines the possible lists of the numbers of neighbours: 140 remain. Lean files: `Cuts`, `Classes`,
  `Lines/Price…`.
* Section 7 describes the complete search for the triangulations of the projective plane, one search for each of
  two families of lists. Lean files: `Lines/Gen…`, `Lines/Hole18…`, `Lines/Fam…`, `D4…`, `D5…`.
* Section 8 contains the reasons for which a partial triangulation is not continued: the budget for the lengths, the
  small maps that do not occur, and partial triangulations that were treated before. The search leaves 766
  triangulations. Lean files: `Budget`, `SparseL`, `Lines/Gen18Len`, `Lines/Forbid…`, `Lines/Rim…`, `N4…`, `N5…`, `Search`.
* Section 9 defines the certificates for a single triangulation, the subdivision into boxes of edge lengths and the
  test with coarse and fine tables, and applies them to the 766 triangulations. Lean files: `Lines/Cert…`,
  `Lines/Ctf…`, `Out5`, `Out4`, `COut…`, `CF…`, `CBest…`, `F1R…`.
* Section 10 treats the boxes that these certificates leave, for the triangulation of $X$ and for six triangulations that
  differ from it by other diagonals. It uses a sharper estimate for the angles of a single triangle, the division of the box of
  a triangle into cells, and the convexity at an edge in an exact form. Lean files: `Lines/Tri…`, `Lines/HullCut22`, `Best…`, `F1T…`, `F1U…`, `F1End`.
* Section 11 proves the uniqueness of $X$ in a small neighbourhood from the sums of the angles at the vertices. Lean
  files: `Lines/Loc`, `Loc`, `LocF1` to `LocF6`.
* Section 12 completes the proof of the theorem. Lean files: `End`, `Final`, `Proof`.

The common libraries are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
21 lines are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of this folder.
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
