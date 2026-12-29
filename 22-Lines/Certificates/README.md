# Certificates

The computational part of the proof for 22 lines: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). The data are 1365 Lean modules and 289 data files in 13 compressed archives.
The archives are assets of the release `certificates` of this repository, with names of the form
`22-Lines-DegreeLists.tar.xz`; `unpack.py` writes them into this folder without the first part of the name.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](../../../../releases/download/certificates/22-Lines-AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32, 64 and 128 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `GT…`, `CTab…`) (Section 3) | 68 | 1.1 | `L22.T64x64.cov`, `L22.tabs_good` |
| [DegreeLists](../../../../releases/download/certificates/22-Lines-DegreeLists.tar.xz) | Inequalities for the numbers of lines with four, five, …, eleven neighbours (`Cut0`), and three lists that do not occur by the prices of the neighbourhoods (`Empty…`) (Section 6) | 7 | 0.01 | `L22.Cl.cut` |
| SmallMaps [1](../../../../releases/download/certificates/22-Lines-SmallMaps-1.tar.xz) [2](../../../../releases/download/certificates/22-Lines-SmallMaps-2.tar.xz) | The 91,821 small maps that do not occur in the triangulations of a family, with one inequality for each of them (Section 8) | 300 | 31.4 | `L22.N4J.tabs`, `L22.N5J.tabs` |
| [Triangulations](../../../../releases/download/certificates/22-Lines-Triangulations.tar.xz) | The stored searches for the two families of lists (`S4…`, `S5…`), and the theorems that put their parts together (`F4J`, `F5J`) (Section 7) | 528 | 16.2 | `L22.F4.it`, `L22.F5.it` |
| [Exclusion](../../../../releases/download/certificates/22-Lines-Exclusion.tar.xz) | The certificates for 12 of the 13 other triangulations: six with one inequality each, six with a division into parts (Section 9) | 4 | 0.08 | `L22.COut.all`, `L22.COut2.all` |
| FlippedTriangulation [1](../../../../releases/download/certificates/22-Lines-FlippedTriangulation-1.tar.xz) [2](../../../../releases/download/certificates/22-Lines-FlippedTriangulation-2.tar.xz) [3](../../../../releases/download/certificates/22-Lines-FlippedTriangulation-3.tar.xz) | The triangulation of $X$ with three other diagonals: 5,435 inequalities that lead to 61 parts (`NoneT`, `NoneF_…`), and the trees of boxes that exclude these parts (`NoneSK…`) (Sections 9 and 10) | 228 | 68.5 | `L22.NoneTC.none`, `L22.NoneFOut.all` |
| BestTriangulation [1](../../../../releases/download/certificates/22-Lines-BestTriangulation-1.tar.xz) [2](../../../../releases/download/certificates/22-Lines-BestTriangulation-2.tar.xz) [3](../../../../releases/download/certificates/22-Lines-BestTriangulation-3.tar.xz) | The triangulation of the best configuration: 7,121 inequalities that lead to 93 parts (`CBest…`), and the trees of boxes for these parts (`RegT…`) (Sections 9 and 10) | 229 | 63.2 | `L22.RegT.best`, `L22.RegEnd.fin` |
| [Neighbourhood](../../../../releases/download/certificates/22-Lines-Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 11) | 1 | 0.004 | `L22.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules and
the data files have 415.3 MB in unpacked form. The theorems are in the modules of the archives or in
the modules of [LeanCode](../LeanCode) that import them. The sections are those of
[AnalyticArguments](../AnalyticArguments).

The digit after the first letter of a search module is the family, that is, the least number of
neighbours: four or five. The rest is the number of a part of the search. For the part 12 of the
family 4, `S412D` contains the states where units of the search start, and `S412U1` the steps of
these units; `S412` collects their results. In `N412S` the kernel evaluates the inequalities of the
small maps that this part of the search uses. Their numbers are in the modules `N4X…`, and `N4T0`, …
put the parts together. The module `NoneSK10_0` contains the first trees of boxes for the part 10 of
the triangulation with the other diagonals, and `RegT10_0` those for the part 10 of the
triangulation of $X$. In the comments a box of such a tree is called a state.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nats% "N4X3.bin"`): 289 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L22](../LeanCode/L22), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 22
```

This fetches the archives that are not in this folder yet, compares them with
[ARCHIVES.sha256](ARCHIVES.sha256), writes the modules, and then compares every Lean module of the
case and of the common libraries with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the
SHA-256 of the 1426 modules of the library `L22` and of the data files, of an archived file in its
unpacked form. `python3 unpack.py 22 --check` only compares the modules, and
`python3 unpack.py 22 --clean` removes the unpacked modules again.
