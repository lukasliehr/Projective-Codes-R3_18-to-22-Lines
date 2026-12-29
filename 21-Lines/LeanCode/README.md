# LeanCode

The readable Lean modules of the proof for 21 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L21`: 109 modules are stored here as they are, and `unpack.py`
writes the data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository. The proof also uses modules of the case of
[22 lines](../../22-Lines), the library `L22`.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L21/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L21.Lines21` |
| [RefD](L21/RefD.lean), [RefA](L21/RefA.lean), [RefB](L21/RefB.lean), [RefC](L21/RefC.lean), [Ref](L21/Ref.lean) | The best configuration exists. Its coordinates are a solution of a system of polynomial equations near the table. | `L21.exists_X` |
| [Map](L21/Map.lean) | The triangulation of the hull of the 42 points of $X$. | `L21.h42` |
| [Base](L21/Base.lean) | The rational number $c_0=0.846043766$, slightly larger than the cosine $c$ of the least angle. | `L21.c0_lt_one` |
| [None22](L21/None22.lean) | There are no 22 lines with angles of at least $\arccos c_0$. The search and the exclusions of the case of 22 lines leave only the triangulation of the best 22 lines, and [Low22](L21/Low22.lean) excludes it at the smaller threshold. | `L21.none22` |
| [LowK](L21/LowK.lean), [LowT](L21/LowT.lean), [Low](L21/Low.lean), [Ess](L21/Ess.lean) | Every vertex has between four and eleven neighbours, every closed path of three edges is a triangle of the hull, and no path of three edges leads from a point to its antipode. | `L21.degrees`, `L21.clique`, `L21.no_path3` |
| [Fours](L21/Fours.lean), [Diamond](L21/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours. | `L21.Fours.neighbours`, `L21.Diamond.sum19` |
| [Budget](L21/Budget.lean), [SparseL](L21/SparseL.lean) | The budget for the lengths of all edges, and the lengths that the triangles around a vertex and the paths from a point to its antipode need. | `Rows.Budget21.budget`, `Rows.Sparse.N21.bounds` |
| [CutsK](L21/CutsK.lean), [Cuts](L21/Cuts.lean), [PT32K](L21/PT32K.lean), [Classes](L21/Classes.lean) | The possible lists of the numbers of lines with four, five, …, eleven neighbours: 140 lists remain. | `L21.lists`, `L21.classes_of` |
| [Main](L21/Main.lean), [Facts](L21/Facts.lean) | The theorem from its parts, and the facts before the search. | `L21.lines21_of_parts`, `L21.known` |
| [Forbid](L21/Forbid.lean) and the other modules `Forbid…` | An accepted inequality excludes a small map at the angle $\arccos c_0$; [ForbidV](L21/ForbidV.lean): the form of the test that treats all vertices at once; [ForbidR](L21/ForbidR.lean): the test with own weights for the triangles next to the small map. | `L21.Fb.partF`, `L21.Gb.blkV_ok`, `L21.Gb.blkR_ok` |
| [Fam4](L21/Fam4.lean), [Fam5](L21/Fam5.lean) with [Fam4K](L21/Fam4K.lean), [Fam4V](L21/Fam4V.lean), [Fam4R](L21/Fam4R.lean) and so on | The two families: 115 lists with a vertex with four neighbours, and 25 lists in which every vertex has at least five neighbours. The small maps are excluded for all lists of a family at once. | `L21.Fam4.part`, `L21.Fam4.blkV`, `L21.Fam4.blkR` |
| [N4J](L21/N4J.lean), [N5J](L21/N5J.lean) | None of the small maps that the two searches use occurs. | `L21.N4J.tabs`, `L21.N5J.tabs` |
| [D4B](L21/D4B.lean), [D4K](L21/D4K.lean), [D4T](L21/D4T.lean), [D4R](L21/D4R.lean), [D4M](L21/D4M.lean), [D4E](L21/D4E.lean) | The search for the first family: its beginning, its hypotheses, the list of the triangulations that it finds, and its result. The search was checked in ten rounds with growing lists of excluded stars (`D4K0`, …), and `D4T` puts the rounds together. | `L21.D4.ok`, `L21.D4.result` |
| [F5K](L21/F5K.lean), [D5R](L21/D5R.lean), [D5M](L21/D5M.lean), [D5E](L21/D5E.lean) | The search for the second family. | `L21.F5.ok`, `L21.F5.result` |
| [Search](L21/Search.lean) | The result: every triangulation that can occur is one of 766; one of them is that of $X$. | `L21.search` |
| [CTree](L21/CTree.lean), [CTreeChk](L21/CTreeChk.lean), [CTreeOK](L21/CTreeOK.lean) | The test of a triangle first with coarse tables, then with the finest one. | `L21.CTree.good` |
| [Out5](L21/Out5.lean), [Out4](L21/Out4.lean) | 759 of the triangulations do not occur: 439 of the second family, and all 320 of the first one. | `L21.out5`, `L21.out4` |
| [LocK](L21/LocK.lean), [Loc](L21/Loc.lean) | In a small neighbourhood of $X$ there is no other configuration. | `L21.IsX.local_unique` |
| [MapF1](L21/MapF1.lean) to [MapF6](L21/MapF6.lean), [LocKF1](L21/LocKF1.lean) to [LocKF6](L21/LocKF6.lean), [LocF1](L21/LocF1.lean) to [LocF6](L21/LocF6.lean) | Six triangulations that arise from that of $X$ if some of its almost flat edges are replaced by the other diagonals, and the same local theorem for each of them. | `L21.IsX.uniqueF1`, …, `L21.IsX.uniqueF6` |
| [F1G](L21/F1G.lean) to [F6G](L21/F6G.lean), [F1End](L21/F1End.lean) to [F6End](L21/F6End.lean) | A configuration with one of these six triangulations is congruent to $X$: inequalities lead to 334 parts, and trees of boxes lead from there to the neighbourhood of $X$. | `L21.F1End.fin`, …, `L21.F6End.fin` |
| [RegionG0](L21/RegionG0.lean), [RegionX](L21/RegionX.lean) | The neighbourhoods of the 12 places where $X$ appears among the lengths of the edges of its triangulation. | `L21.IsX.reg0`, …, `L21.IsX.reg11` |
| [BestG](L21/BestG.lean), [BestB](L21/BestB.lean), [BestA](L21/BestA.lean), [BestD](L21/BestD.lean), [BestEnd](L21/BestEnd.lean) | A configuration with the triangulation of $X$ is congruent to $X$: 202,756 inequalities lead to 421 parts, and trees of boxes lead from there to the neighbourhoods of $X$. | `L21.Best.best`, `L21.BestEnd.fin` |
| [End](L21/End.lean), [Half5](L21/Half5.lean), [Final](L21/Final.lean), [Proof](L21/Proof.lean) | The end of the proof. | `L21.lines21` |

The showcase file [Showcase21_WithProofs.lean](../Showcase21_WithProofs.lean) imports `L21.Proof` and
translates `L21.lines21` into angles.
