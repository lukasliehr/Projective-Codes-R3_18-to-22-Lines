# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text covers the case of 18 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase18.lean](../Showcase18.lean), gives the plan of
  the proof, and proves that the configuration exists. Lean files: `Statement`, `RefD`, `Ref`, `Lines/Ref…`.
* Section 2 passes from the lines to the points where they meet the unit sphere, and to a triangulation of the
  sphere that is invariant under the antipodal map. Lean files: `Lines/GeoAnti`, `Lines/GeoPair`, `Tammes/Geo…`.
* Section 3 proves the inequality for a triangulation and reduces it to finitely many sums of integers from a
  table. Lean files: `Tammes/MainHull`, `Tammes/Face…`, `Lines/CertModel`.
* Section 4 shows that there are no 19 lines at the angle $\arccos c_0$. Lean files: `None19`, `Lines/Triple…`.
* Section 5 contains the first consequences for the triangulation: no path of three edges leads from a point to its
  antipode, every vertex has between four and eleven neighbours, and only few combinations of small numbers of
  neighbours occur. Lean files: `Ess`, `Low`, `Lines/Ess3…`, `Lines/Low3…`, `Fours`, `Diamond`.
* Section 6 determines the possible lists of the numbers of neighbours: 146 remain. Lean files: `Cuts`, `Classes`,
  `Empty…`, `Lines/Price…`.
* Section 7 describes the complete search for the triangulations of the projective plane, one search for each of
  two families of lists. Lean files: `Lines/Gen…`, `Lines/Hole18…`, `Lines/Fam…`, `F4…`, `F5…`.
* Section 8 contains the reasons for which a partial triangulation is not continued: the budget for the lengths, the
  small maps that do not occur, and partial triangulations that were treated before. The search leaves 1,216
  triangulations. Lean files: `Budget`, `SparseL`, `Lines/Gen18Len`, `Lines/Forbid…`, `N4…`, `N5…`, `Search`.
* Section 9 defines the certificates for a single triangulation, the subdivision into boxes of edge lengths and the
  test with coarse and fine tables, and applies them to the 1,216 triangulations. Lean files: `Lines/Cert…`,
  `Lines/Ctf…`, `Out4`, `Out5`, `CBest…`.
* Section 10 treats the regions that these certificates leave, around a second local maximum and around $X$. They are
  divided into cells, and each cell has a reference configuration of its own. Lean files: `Lines/CertRegion…`,
  `Lines/RegionTree`, `Lines/Cert18…`, `HC337`, `CBestEnd`.
* Section 11 proves the uniqueness of $X$ in a small neighbourhood from the sums of the angles at the vertices. Lean
  files: `Lines/Loc`, `Loc`.
* Section 12 completes the proof of the theorem. Lean files: `Final`, `Proof`.

The common libraries are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
18 lines are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of this folder.
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
