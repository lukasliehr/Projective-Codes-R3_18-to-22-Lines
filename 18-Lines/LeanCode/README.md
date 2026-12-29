# LeanCode

The readable Lean modules of the proof for 18 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L18`: 67 modules are stored here as they are, and `unpack.py`
writes the data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L18/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L18.Lines18` |
| [RefD](L18/RefD.lean), [Ref](L18/Ref.lean) | The best configuration exists. Its coordinates are given by a root of a polynomial of degree 16. | `L18.exists_X` |
| [Map](L18/Map.lean) | The triangulation of the hull of the 36 points of $X$. | `L18.h36` |
| [Base](L18/Base.lean) | The rational number $c_0=0.825026957$, slightly larger than the cosine $c$ of the least angle. | `L18.c0_lt_one` |
| [None19K](L18/None19K.lean), [None19](L18/None19.lean) | There are no 19 lines with angles of at least $\arccos c_0$. | `L18.none19` |
| [EssK](L18/EssK.lean), [EssT](L18/EssT.lean), [Ess](L18/Ess.lean) | No path of three edges leads from a point to its antipode, and no vertex has more than eleven neighbours. `EssK` contains the numbers, `EssT` the checks of the kernel. | `L18.no_path3`, `L18.le11` |
| [LowK](L18/LowK.lean), [LowT](L18/LowT.lean), [Low](L18/Low.lean) | Every vertex has at least four neighbours, and every closed path of three edges is a triangle of the hull. | `L18.degrees`, `L18.clique` |
| [Fours](L18/Fours.lean), [Diamond](L18/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours. | `L18.Fours.neighbours`, `L18.Diamond.sum19` |
| [Budget](L18/Budget.lean), [SparseL](L18/SparseL.lean) | The budget for the lengths of all edges, and the lengths that the triangles around a vertex and the paths from a point to its antipode need. | `Rows.Budget18.budget`, `Rows.Sparse.N18.bounds` |
| [CutsK](L18/CutsK.lean), [Cuts](L18/Cuts.lean), [PT32K](L18/PT32K.lean), [Classes](L18/Classes.lean) | The possible lists of the numbers of lines with four, five, …, eleven neighbours: 146 lists remain. | `L18.lists`, `L18.classes_of` |
| [Main](L18/Main.lean), [Facts](L18/Facts.lean) | The theorem from its parts, and the facts before the search. | `L18.lines18_of_parts`, `L18.known` |
| [Forbid](L18/Forbid.lean), [ForbidK](L18/ForbidK.lean), [ForbidFast](L18/ForbidFast.lean), [ForbidFK](L18/ForbidFK.lean), [ForbidG](L18/ForbidG.lean), [ForbidGK](L18/ForbidGK.lean) | An accepted inequality excludes a small map at the angle $\arccos c_0$. | `L18.Fb.partF`, `L18.Gb.blkG_ok` |
| [Fam4](L18/Fam4.lean), [Fam5](L18/Fam5.lean) with [Fam4K](L18/Fam4K.lean), [Fam4G](L18/Fam4G.lean), [Fam4GK](L18/Fam4GK.lean) and so on | The two families: 124 lists with a vertex with four neighbours, and 22 lists in which every vertex has at least five neighbours. The small maps are excluded for all lists of a family at once. | `L18.Fam4.part`, `L18.Fam4.blkG` |
| [N4J](L18/N4J.lean), [N5J](L18/N5J.lean) | None of the small maps that the two searches use occurs. | `L18.N4J.tabs`, `L18.N5J.tabs` |
| [F4K](L18/F4K.lean), [F4R](L18/F4R.lean), [F4M](L18/F4M.lean), [F4E](L18/F4E.lean) and [F5K](L18/F5K.lean) to [F5E](L18/F5E.lean) | One search for each family: its beginning, its hypotheses, the list of the triangulations that it finds, and its result. | `L18.F4.ok`, `L18.F4.result` |
| [Goal](L18/Goal.lean), [Search](L18/Search.lean) | The result: every triangulation that can occur is one of 1,216; one of them is that of $X$. | `L18.search` |
| [CTree](L18/CTree.lean), [CTreeChk](L18/CTreeChk.lean), [CTreeOK](L18/CTreeOK.lean) | The test of a triangle first with coarse tables, then with the finest one. | `L18.CTree.good` |
| [COut4C](L18/COut4C.lean), [COut5S](L18/COut5S.lean), [COut5V](L18/COut5V.lean), [Out4](L18/Out4.lean), [Out5](L18/Out5.lean) | The other triangulations do not occur. | `L18.out4`, `L18.out5` |
| [HNSK](L18/HNSK.lean), [HNS](L18/HNS.lean), [HC337](L18/HC337.lean) | The regions around the second local maximum contain no configuration. | `L18.HC337.none` |
| [HBS](L18/HBS.lean), [CBestEnd](L18/CBestEnd.lean) | A configuration with the triangulation of $X$ is congruent to $X$. | `L18.CBestEnd.fin` |
| [LocK](L18/LocK.lean), [Loc](L18/Loc.lean) | In a small neighbourhood of $X$ there is no other configuration. | `L18.IsX.local_unique` |
| [End](L18/End.lean), [Final](L18/Final.lean), [Proof](L18/Proof.lean) | The end of the proof. | `L18.lines18` |

The showcase file [Showcase18_WithProofs.lean](../Showcase18_WithProofs.lean) imports `L18.Proof` and
translates `L18.lines18` into angles.
