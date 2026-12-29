# LeanCode

The readable Lean modules of the proof for 22 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L22`: 61 modules are stored here as they are, and `unpack.py`
writes the data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L22/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L22.Lines22` |
| [RefD](L22/RefD.lean), [RefA](L22/RefA.lean), [RefB](L22/RefB.lean), [RefC](L22/RefC.lean), [Ref](L22/Ref.lean) | The best configuration exists. Its coordinates are a solution of a system of polynomial equations near the table. | `L22.exists_X` |
| [Map](L22/Map.lean) | The triangulation of the hull of the 44 points of $X$. | `L22.h44` |
| [Base](L22/Base.lean) | The rational number $c_0=0.84892383$, slightly larger than the cosine $c$ of the least angle. | `L22.c0_lt_one` |
| [Low](L22/Low.lean) | There are no 23 lines with angles of at least $\arccos c_0$. Every vertex has between four and eleven neighbours, every closed path of three edges is a triangle of the hull, and no path of three edges leads from a point to its antipode. | `L22.none23`, `L22.degrees`, `L22.clique`, `L22.no_path3` |
| [Fours](L22/Fours.lean), [Diamond](L22/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours. | `L22.Fours.neighbours`, `L22.Diamond.sum19` |
| [Budget](L22/Budget.lean), [SparseL](L22/SparseL.lean) | The budget for the lengths of all edges, and the lengths that the triangles around a vertex and the paths from a point to its antipode need. | `Rows.Budget22.budget`, `Rows.Sparse.N22.bounds` |
| [CutsK](L22/CutsK.lean), [Cuts](L22/Cuts.lean), [PT32K](L22/PT32K.lean), [Classes](L22/Classes.lean) | The possible lists of the numbers of lines with four, five, …, eleven neighbours: 42 lists remain. | `L22.lists`, `L22.classes_of` |
| [Main](L22/Main.lean), [Facts](L22/Facts.lean) | The theorem from its parts, and the facts before the search. | `L22.lines22_of_parts`, `L22.known` |
| [Forbid](L22/Forbid.lean), [ForbidK](L22/ForbidK.lean), [ForbidFast](L22/ForbidFast.lean), [ForbidFK](L22/ForbidFK.lean), [ForbidG](L22/ForbidG.lean), [ForbidGK](L22/ForbidGK.lean) | An accepted inequality excludes a small map at the angle $\arccos c_0$. | `L22.Fb.partF`, `L22.Gb.blkG_ok` |
| [Fam4](L22/Fam4.lean), [Fam5](L22/Fam5.lean) with [Fam4K](L22/Fam4K.lean), [Fam4G](L22/Fam4G.lean), [Fam4GK](L22/Fam4GK.lean) and so on | The two families: 32 lists with a vertex with four neighbours, and 10 lists in which every vertex has at least five neighbours. The small maps are excluded for all lists of a family at once. | `L22.Fam4.part`, `L22.Fam4.blkG` |
| [N4J](L22/N4J.lean), [N5J](L22/N5J.lean) | None of the small maps that the two searches use occurs. | `L22.N4J.tabs`, `L22.N5J.tabs` |
| [F4K](L22/F4K.lean), [F4R](L22/F4R.lean), [F4M](L22/F4M.lean), [F4E](L22/F4E.lean) and [F5K](L22/F5K.lean) to [F5E](L22/F5E.lean) | One search for each family: its beginning, its hypotheses, the list of the triangulations that it finds, and its result. | `L22.F4.ok`, `L22.F4.result` |
| [Search](L22/Search.lean) | The result: every triangulation that can occur is one of 14; one of them is that of $X$. | `L22.search` |
| [CTree](L22/CTree.lean), [CTreeChk](L22/CTreeChk.lean), [CTreeOK](L22/CTreeOK.lean) | The test of a triangle first with coarse tables, then with the finest one. | `L22.CTree.good` |
| [NoneFRows](L22/NoneFRows.lean), [NoneSG](L22/NoneSG.lean), [NoneFOut](L22/NoneFOut.lean) | The triangulation with three other diagonals does not occur: 5,435 inequalities lead to 61 parts, and trees of boxes exclude them. | `L22.NoneFOut.all` |
| [Out5](L22/Out5.lean) | The 13 other triangulations do not occur. | `L22.out5` |
| [LocK](L22/LocK.lean), [Loc](L22/Loc.lean) | In a small neighbourhood of $X$ there is no other configuration. | `L22.IsX.local_unique` |
| [Region](L22/Region.lean) | The neighbourhoods of the two places where $X$ appears among the lengths of the edges of its triangulation. | `L22.IsX.reg0`, `L22.IsX.reg1` |
| [RegTG](L22/RegTG.lean), [RegTB](L22/RegTB.lean), [RegTC](L22/RegTC.lean), [RegEnd](L22/RegEnd.lean) | A configuration with the triangulation of $X$ is congruent to $X$: 7,121 inequalities lead to 93 parts, and trees of boxes lead from there to the neighbourhoods of $X$. | `L22.RegT.best`, `L22.RegEnd.fin` |
| [End](L22/End.lean), [Final](L22/Final.lean), [Proof](L22/Proof.lean) | The end of the proof. | `L22.lines22` |

The showcase file [Showcase22_WithProofs.lean](../Showcase22_WithProofs.lean) imports `L22.Proof` and
translates `L22.lines22` into angles.
