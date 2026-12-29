# LeanCode

The readable Lean modules of the proof for 20 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L20`: 211 modules are stored here as they are, and
`unpack.py` writes the data modules into the same folder. The definitions, the checkers and the
general theorems are in the folder [LeanCode](../../LeanCode) of the repository. The proof also uses
the case of [21 lines](../../21-Lines), the library `L21`, and with it modules of the case of [22
lines](../../22-Lines), the library `L22`.

**Names.** The search for the triangulations has four parts, for four groups of the lists of the
numbers of neighbours. Many names contain a digit, the least number of neighbours in the group, and
a letter for the search:

| Letters | Lists | The search begins |
| --- | --- | --- |
| `4f`, `4g` | The 49 lists with a vertex with four neighbours and none with more than seven. | At a vertex with four neighbours; two searches with different orders of the possibilities. |
| `4h`, `4i`, `4n` | The 96 lists with vertices with four and with eight neighbours, and none with nine. | `4h`: at a vertex with four neighbours; `4i`: at a vertex with eight neighbours; `4n`: the same, if no vertex with four neighbours is adjacent to one with eight. |
| `4e` | The 30 lists with a vertex with four neighbours and one with nine. | At the vertex with nine neighbours. |
| `5` | The 32 lists in which every vertex has at least five neighbours. | At a vertex with five neighbours. |

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L20/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L20.Lines20` |
| [RefD](L20/RefD.lean), [RefA](L20/RefA.lean), [RefB](L20/RefB.lean), [RefC](L20/RefC.lean), [Ref](L20/Ref.lean) | The best configuration exists. Its coordinates are a solution of a system of polynomial equations near the table. | `L20.exists_X` |
| [Map00](L20/Map00.lean), [Map01](L20/Map01.lean) | The two triangulations of the hull of the 40 points of $X$, which differ by a diagonal of a quadrilateral. | |
| [Base](L20/Base.lean) | The rational number $c_0=0.841442768$, slightly larger than the cosine $c$ of the least angle. | `L20.c0_lt_one` |
| [None21](L20/None21.lean) | There are no 21 lines with angles of at least $\arccos c_0$. This follows from the theorem for 21 lines. | `L20.none21` |
| [LowK](L20/LowK.lean), [LowT](L20/LowT.lean), [Low](L20/Low.lean), [Ess](L20/Ess.lean) | Every vertex has between four and eleven neighbours, every closed path of three edges is a triangle of the hull, and no path of three edges leads from a point to its antipode. | `L20.degrees`, `L20.clique`, `L20.no_path3` |
| [Fours](L20/Fours.lean), [Diamond](L20/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours. | `L20.Fours.neighbours`, `L20.Diamond.sum19` |
| [Budget](L20/Budget.lean), [SparseL](L20/SparseL.lean) | The budget for the lengths of all edges, and the lengths that the triangles around a vertex and the paths from a point to its antipode need. | `Rows.Budget20.budget`, `Rows.Sparse.N20.bounds` |
| [CutsK](L20/CutsK.lean), [Cuts](L20/Cuts.lean), [PT32K](L20/PT32K.lean), [Classes](L20/Classes.lean) | The possible lists of the numbers of lines with four, five, …, eleven neighbours: 207 lists remain. | `L20.lists`, `L20.classes_of` |
| [Main](L20/Main.lean), [Facts](L20/Facts.lean) | The theorem from its parts, and the facts before the search. | `L20.lines20_of_parts`, `L20.known` |
| [Forbid](L20/Forbid.lean) and the other modules `Forbid…` | An accepted inequality excludes a small map at the angle $\arccos c_0$; [ForbidV](L20/ForbidV.lean): the form of the test that treats all vertices at once; [ForbidR](L20/ForbidR.lean): the test with own weights for the triangles next to the small map. | `L20.Fb.partF`, `L20.Gb.blkV_ok`, `L20.Gb.blkR_ok` |
| [Fam4f](L20/Fam4f.lean), [Fam4b](L20/Fam4b.lean), [Fam4c](L20/Fam4c.lean), [Fam5](L20/Fam5.lean) with [Fam4fK](L20/Fam4fK.lean), [Fam4fV](L20/Fam4fV.lean), [Fam4fR](L20/Fam4fR.lean) and so on | The four groups with 49, 96, 30 and 32 lists. The small maps are excluded for all lists of a group at once. | `L20.Fam4b.part`, `L20.Fam4b.blkV`, `L20.Fam4b.blkR` |
| `D4fB`, `D4fK`, `D4fT`, `D4fR`, `D4fM`, [D4fE](L20/D4fE.lean) and the same for `4g`, `4h`, `4i`, `4n`, `4e`, `5` | One search each: its beginning, its hypotheses, the list of the triangulations that it finds, and its result. The searches were checked in several rounds with growing lists of small maps (`D4gK0`, …), and `D4gT` puts the rounds together. | `L20.D4f.result`, `L20.D4h.result` |
| [Hub8](L20/Hub8.lean), [Hub9](L20/Hub9.lean), [Cov4e](L20/Cov4e.lean) | The possible numbers of neighbours of the vertices around a vertex with eight or nine neighbours, from the lists alone. | `L20.Hub8.every`, `L20.Hub9.cov` |
| [LowCov5](L20/LowCov5.lean), [Cov5](L20/Cov5.lean) | If every vertex has at least five neighbours, then one of 47 particular neighbourhoods of a vertex with five neighbours occurs. | `L20.LowCov5.cov` |
| `D4fJ`, …, `D4nJ` | None of the small maps that the searches use occurs, and the parts of a search are put together. | |
| [J7](L20/J7.lean), [J8](L20/J8.lean), [D4eE](L20/D4eE.lean), [D5E](L20/D5E.lean) | The results of the searches for the four groups. | `L20.J7.result`, `L20.J8.result`, `L20.D4e.result`, `L20.D5.result` |
| [Search](L20/Search.lean) | The result: every triangulation that can occur is one of 4,973; two of them are those of $X$. The lists of the searches have 5,081 entries together, because 108 triangulations are in the lists of both `4h` and `4i`. | `L20.search` |
| [Out4f](L20/Out4f.lean), [Out4g](L20/Out4g.lean), [Out4h](L20/Out4h.lean), [Out4i](L20/Out4i.lean), [Out4n](L20/Out4n.lean), [Out4e](L20/Out4e.lean), [Out5](L20/Out5.lean) | 4,966 of the triangulations do not occur. | `L20.out4f`, …, `L20.out5` |
| [LocK00](L20/LocK00.lean), [LocK01](L20/LocK01.lean), [Loc](L20/Loc.lean) | In the neighbourhood $1/4000$ of $X$ there is no other configuration, for each of the triangulations of $X$. | `L20.IsX.local_unique00`, … |
| The modules `Reg…`, [Region00Wide](L20/Region00Wide.lean), [Region01Wide](L20/Region01Wide.lean) | The same for the neighbourhood $1/50$. Linear relations between the differences of the inner products lead from the larger neighbourhood to the smaller one: `RegFunnel…` the first steps, `RegArea…` and `RegSlab…` the parts after a case distinction, `RegCover…`, `RegJoin…` and `RegEnds…` the case distinction. | `L20.IsX.region00Wide`, `L20.IsX.region01Wide` |
| [Region](L20/Region.lean) | The neighbourhoods of the two places where $X$ appears among the lengths of the edges of each of its triangulations. | `L20.IsX.reg00_0`, …, `L20.IsX.reg01_1` |
| [Best0G](L20/Best0G.lean), [Best0B](L20/Best0B.lean), [Best0A](L20/Best0A.lean), [Best0D](L20/Best0D.lean), [Best0End](L20/Best0End.lean) and the same for `Best1` | A configuration with one of the triangulations of $X$ is congruent to $X$: 16,939 and 15,045 inequalities lead to 114 and 104 parts, and trees of boxes lead from there to the neighbourhoods of $X$. | `L20.Best0End.fin`, `L20.Best1End.fin` |
| [FBase](L20/FBase.lean), [MapF2](L20/MapF2.lean) to [MapF6](L20/MapF6.lean), `F2G` to `F6G`, [F2Reg](L20/F2Reg.lean), [F3Reg](L20/F3Reg.lean), [F5Reg](L20/F5Reg.lean), [F6Reg](L20/F6Reg.lean), [F4Z](L20/F4Z.lean), [F4ZB](L20/F4ZB.lean) | Five triangulations that arise from those of $X$ if one or two of the almost flat edges are replaced by the other diagonals, and the neighbourhoods of $X$ for them, by the change of a diagonal. | |
| [F2End](L20/F2End.lean), [F3End](L20/F3End.lean), [F4ZEnd](L20/F4ZEnd.lean), [F5End](L20/F5End.lean), [F6End](L20/F6End.lean) | A configuration with one of these five triangulations is congruent to $X$: 65,675 inequalities lead to 336 parts, and trees of boxes lead from there to the neighbourhoods of $X$. | `L20.F2End.fin`, …, `L20.F6End.fin` |
| [End](L20/End.lean), [Half5](L20/Half5.lean), [Final](L20/Final.lean), [Proof](L20/Proof.lean) | The end of the proof. The comment of `Proof` counts the 5,081 entries of the lists. | `L20.lines20` |

The showcase file [Showcase20_WithProofs.lean](../Showcase20_WithProofs.lean) imports `L20.Proof` and
translates `L20.lines20` into angles.
