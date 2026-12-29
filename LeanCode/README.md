# LeanCode

The parts of the proof that are the same for every number of lines, 453 modules with 79,189
lines. They form the libraries [Lines](Lines) and [Tammes](Tammes); the module `Lines.Model` is the
file `Lines/Model.lean`. The modules that belong to one number $n$ of
lines are in the folders `n-Lines/LeanCode`, and the exact data on which the checkers of these libraries are
evaluated are in `n-Lines/Certificates`.

`Tammes` treats points on the unit sphere and triangulations of the sphere. It was written for the
[Lean proofs of the Tammes problem](https://github.com/lkryvono/Tammes-15-to-23-Points) and contains here only
the modules that the proofs for lines use. `Lines` contains what is new for lines: a set of $n$ lines is
treated as a set of $2n$ points that is invariant under the antipodal map.

## The library `Lines`

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastAngle`, `MainDef` | 3 | Lines given by unit vectors with $\lvert\langle x_i,x_j\rangle\rvert\le c$ (`Lines.SepL`), congruent sets of lines (`Lines.CongruentL`), the $2n$ points of $n$ lines (`Lines.lift`); the translation between inner products and angles. |
| Geometry | `Geo…` | 5 | The convex hull with a triangulation that is invariant under the antipodal map (`Lines.exists_hullA`). Opposite vertices have no common neighbour. Paths of edges from a point to its antipode have at least the length $\pi$ (`Lines.IsHullA.path_prod`). |
| Sums with places | `Ess3…`, `Low3…` | 11 | The inequality for the whole triangulation, with weights that depend on the place of a vertex near a given vertex or path, on its number of neighbours and on its number of long edges (`Lines.Low3.Cfg.total`). It shows that no path of three edges leads from a point to its antipode (`Lines.Ess3.no_path3`) and that no vertex has only three neighbours (`Lines.Low3.no_three`). |
| Small maps | `Forbid…` (without `ForbidRim…`), `Binary` | 60 | A few triangles with the numbers of neighbours of some vertices, and one inequality which shows that they are not a part of the triangulation of any configuration (`Lines.Forbid.rowOK_sound`, `Lines.Forbid.G.blkG_sound`). `Binary` reads the stored numbers from files. |
| The faces next to a small map | `Rim…`, `ForbidRim…` | 16 | The same test with own weights for the triangles of the hull that have a side on the boundary of the small map (`Lines.Forbid.Rim.rimOK_sound`, `Lines.Forbid.G.Rr.blkR_sound`). |
| Stars of low degree | `Four…`, `Diamond`, `Deg…` | 13 | Conditions on the numbers of neighbours of adjacent vertices, from inequalities for a few triangles around one vertex: how many neighbours with four neighbours a vertex can have (`Lines.Fours.Certificates.neighbours`), and which neighbourhoods do not occur (`Lines.Word.bad`). |
| Lengths of the edges | `SparseL…`, `Total…`, `Star`, `Slow4` | 7 | An upper bound for the sum of the lengths of all edges, and lower bounds for the edges around a vertex and along a path to the antipode. |
| The best configuration | `Ref…` | 5 | A configuration whose coordinates are given by a root of a polynomial (`Lines.RefPoly.refLA`) or by a solution of a system of equations near a table of numbers (`Lines.exists_refL`). |
| Prices | `Price…` | 8 | The numbers of lines with each number of neighbours (`Lines.Price.cover`), and prices for the neighbourhoods of the vertices with a budget for all $n$ lines (`Lines.Price.prices_of`). |
| Search | `Gen…`, `Srch…`, `Hole18…`, `Fam…`, `Exit…`, `RegCover` | 70 | A checker that replays a stored search over all triangulations of the projective plane, for a family of lists of the numbers of neighbours, with its soundness theorems (`Lines.Gen.unitR_ok`, `Lines.Gen.DvR.search`). The third vertex of a triangle is looked for on the boundary of one hole of the known part (`Lines.Gen.Ho.holeR_ok`). |
| Where the search begins | `Neck…`, `Cut…`, `Sat…` | 10 | The search may begin at vertices of different kinds. `Neck`, `NeckK`: the possible numbers of neighbours of the vertices around a vertex with many neighbours, from the lists alone, by counting (`Lines.Count.Neck.every`). `NeckCut`, `NeckPair`, `CutPair2`, `CutPairF`: either a vertex with few neighbours stands at a certain place beside one with many neighbours, or it does not; the results of the searches for the two cases are put together (`Lines.Gen.cut_pair2`). `SatCount`, `SatCountK`, `SatCover`: at least one of a given list of neighbourhoods occurs, by a weighted count of the neighbourhoods, edges, triangles and lengths (`Lines.Count.cover`). |
| Certificates for one triangulation | `Cert…`, `OutCover18`, `Done…` | 25 | A certificate has one weight for each line, one multiplier for each pair of opposite edges and one bound for each pair of opposite triangles. It shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Lines.Pair.one_sound`). Trees of boxes lead to a contradiction or to regions around a configuration (`Lines.Pair.into_of_run`). |
| Coarse and fine tables | `Ctf…` | 8 | The bound for a triangle from several tables: a fine table is read only where a coarse one does not decide (`Lines.Ctf.good_of_wf`). |
| Regions and cells | `CertRegion…`, `Region…`, `Cert18…`, `LocPass…` | 25 | A region gives bounds for the inner products at the edges. It is divided into cells, and in each cell the equations for the angles at the vertices are compared with those of a reference configuration of the cell, until the cell is empty or in the neighbourhood of the best configuration (`Lines.LocK.goes_ownC`, `Lines.LocK.none_of_goes`). `Cert18Flip`, `Cert18FlipR`: if a triangulation arises from another one by the change of a diagonal, bounds for the inner products are carried from one to the other (`Lines.FlipR.goes_flip`). |
| Trees of boxes | `Tri…` (without `Triple…`), `CornerMin`, `HullCut22` | 41 | A box of inner products at the edges. For one triangle the weighted sum of its angles is bounded from below by its values at the corners of the box and by its second derivatives (`Lines.TriS.tri_min`). The sum over all triangles excludes the box or shrinks it (`Lines.TriS.row_ends`), and a tree of such steps leads to a contradiction or to the neighbourhood of the best configuration (`Lines.TriS.shut_walk`). `HullCut22` contains the convexity at an edge in an exact form (`Tammes.Metric.cut`). |
| Local uniqueness | `Loc…` | 3 | In a neighbourhood of the best configuration there is no other one (`Lines.LocK.unique_lines`). |
| Triples of lines | `Triple…` | 4 | An upper bound for the number of lines at an angle from polynomials in the three inner products of a triple of lines (`Lines.TriK.no_lines`). |
| Assembly | `Main…`, `Goal18`, `CertLow`, `NoneBest` | 6 | Optimality and uniqueness from the parts of the proof (`Lines.unique_of_parts`). `NoneBest`: the theorem for $n+1$ lines shows that there are no $n+1$ lines at the greatest least angle of $n$ lines (`Lines.SNoneL.of_card`). |

The number 18 in the names of some modules says that they were written for 18 and more lines.

## The library `Tammes`

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastDistance`, `Lib` | 3 | Points of the unit sphere with inner products at most $c$ (`Tammes.Sep`), and decimals of an angle in degrees. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 13 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. If every vertex has at least four neighbours and a few numerical bounds hold, then every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). |
| One triangle | `Face…` (without `FaceCol…`) | 11 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `Star…` | 15 | Conditions on weights which show that there is no configuration with one more point (`Tammes.SatQ.none`) and that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_large_degree`). |
| Neighbourhoods of the vertices | `Gen…`, `Wide…` | 19 | The neighbours of a vertex in cyclic order as words, prices of such words, and the translation of a stored list of triangles into a triangulation. `GenText` reads compressed data. |
| Certificates for one triangulation | `Cert…`, `MainRun`, `MainEnds`, `MainBlk…` | 28 | Packed tables, the arithmetic of the certificates with long natural numbers, and its soundness. The certificates of the library `Lines` use these modules. |
| Reference configuration, local uniqueness | `Loc…`, `Ref…` | 35 | The best configuration near a table of coordinates (`Tammes.RefK.IsRef`), and weighted sums of the angles at the vertices along a path between two configurations. |
| Assembly | `Main` | 3 | The parts of a proof for points on the sphere (`Tammes.Open`). |

## Building

The modules are built together with a case. In the main folder of the repository, after `python3 unpack.py`
and `lake exe cache get`, the commands

```sh
lake build --log-level=warning
lake build --log-level=warning Showcase18 Showcase18_WithProofs
```

build all cases or only the case of 18 lines. With the option `--log-level=warning` Lake shows
warnings and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code, which
cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the numbers
themselves, and the build ends without an error.

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A certificate
is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating
the checker; the soundness theorem of the checker turns this into a mathematical statement. The files that
define checkers import only the core of Lean, and most of them have names that end with `K` or `Kernel`. The
commands `gen_data`, `pair_certs`, `packed`, `pack_table` and similar ones write number literals and
definitions, which the kernel checks like every other term. No file uses `native_decide`, `sorry` or an
additional axiom.

[MANIFEST.sha256](MANIFEST.sha256) contains the SHA-256 of every module of the two libraries, and
[unpack.py](../unpack.py) compares the files with it.

## Names in the comments

A line is given by a unit vector `x`, and `τ` is the antipodal map. Triangles of the hull are also called tiles,
oriented edges are called darts, and triangulations are also called maps. The degree of a vertex is the number
of its neighbours, and its star consists of the triangles at the vertex. The coherence of a set of lines is the
largest number `|⟪x, y⟫|` for two of its lines, that is, the cosine of the least angle.
