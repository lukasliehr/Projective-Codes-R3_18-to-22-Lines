# Certificates

The computational part of the proof for 21 lines: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). The data are 6794 Lean modules and 2,266 data files in 26 compressed archives.
The archives are assets of the release `certificates` of this repository, with names of the form
`21-Lines-DegreeLists.tar.xz`; `unpack.py` writes them into this folder without the first part of the name.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](../../../../releases/download/certificates/21-Lines-AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32, 64 and 128 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `GT…`, `CTab…`) (Section 3) | 58 | 1.1 | `L21.T64x64.cov`, `L21.tabs_good` |
| [DegreeLists](../../../../releases/download/certificates/21-Lines-DegreeLists.tar.xz) | Inequalities for the numbers of lines with four, five, …, eleven neighbours (`Cut…`) (Section 6) | 3 | 0.001 | `L21.Cl.cut` |
| SmallMaps [1](../../../../releases/download/certificates/21-Lines-SmallMaps-1.tar.xz) [2](../../../../releases/download/certificates/21-Lines-SmallMaps-2.tar.xz) [3](../../../../releases/download/certificates/21-Lines-SmallMaps-3.tar.xz) [4](../../../../releases/download/certificates/21-Lines-SmallMaps-4.tar.xz) [5](../../../../releases/download/certificates/21-Lines-SmallMaps-5.tar.xz) [6](../../../../releases/download/certificates/21-Lines-SmallMaps-6.tar.xz) [7](../../../../releases/download/certificates/21-Lines-SmallMaps-7.tar.xz) [8](../../../../releases/download/certificates/21-Lines-SmallMaps-8.tar.xz) [9](../../../../releases/download/certificates/21-Lines-SmallMaps-9.tar.xz) [10](../../../../releases/download/certificates/21-Lines-SmallMaps-10.tar.xz) [11](../../../../releases/download/certificates/21-Lines-SmallMaps-11.tar.xz) [12](../../../../releases/download/certificates/21-Lines-SmallMaps-12.tar.xz) | The 916,102 small maps that do not occur in the triangulations of a family, with one inequality for each of them (Section 8) | 2335 | 342.3 | `L21.N4J.tabs`, `L21.N5J.tabs` |
| Triangulations [1](../../../../releases/download/certificates/21-Lines-Triangulations-1.tar.xz) [2](../../../../releases/download/certificates/21-Lines-Triangulations-2.tar.xz) [3](../../../../releases/download/certificates/21-Lines-Triangulations-3.tar.xz) | The stored searches for the two families of lists (`S4…`, `S5…`), the lists of the triangulations (`SReg4`, `SReg5`), and the theorems that put the parts together (`D4J`, `F5J`) (Section 7) | 3283 | 113.5 | `L21.D4.it`, `L21.F5.it` |
| [Exclusion](../../../../releases/download/certificates/21-Lines-Exclusion.tar.xz) | The certificates for 759 of the 766 triangulations: 337 with one inequality each, 422 with a division into parts, 66,586 inequalities together (Section 9). `Low22K`: the certificate that excludes the triangulation of the best 22 lines at the threshold of 21 lines | 228 | 32.4 | `L21.COutA.all`, `L21.COutX.all`, `L21.CF44Out.all` |
| RelatedTriangulations [1](../../../../releases/download/certificates/21-Lines-RelatedTriangulations-1.tar.xz) [2](../../../../releases/download/certificates/21-Lines-RelatedTriangulations-2.tar.xz) [3](../../../../releases/download/certificates/21-Lines-RelatedTriangulations-3.tar.xz) [4](../../../../releases/download/certificates/21-Lines-RelatedTriangulations-4.tar.xz) | The six triangulations that arise from that of $X$ by other diagonals: 226,704 inequalities that lead to 334 parts (`F1R_…` to `F6R_…`), and the trees of boxes for these parts (`F1T…`, `F1U…`, …) (Sections 9 and 10) | 479 | 127.0 | `L21.F1End.fin`, …, `L21.F6End.fin` |
| BestTriangulation [1](../../../../releases/download/certificates/21-Lines-BestTriangulation-1.tar.xz) [2](../../../../releases/download/certificates/21-Lines-BestTriangulation-2.tar.xz) [3](../../../../releases/download/certificates/21-Lines-BestTriangulation-3.tar.xz) | The triangulation of the best configuration: 202,756 inequalities that lead to 421 parts (`CBest…`), and the trees of boxes for these parts (`BestT…`, `BestC…`) (Sections 9 and 10) | 407 | 110.6 | `L21.Best.best`, `L21.BestEnd.fin` |
| [Neighbourhood](../../../../releases/download/certificates/21-Lines-Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 11) | 1 | 0.004 | `L21.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules and
the data files have 1259.2 MB in unpacked form. The theorems are in the modules of the archives or
in the modules of [LeanCode](../LeanCode) that import them. The sections are those of
[AnalyticArguments](../AnalyticArguments).

The digit after the first letter of a search module is the family, that is, the least number of
neighbours: four or five. The rest is the number of a part of the search. For the part 12 of the
family 4, `S412D` contains the states where units of the search start, and `S412U1` the steps of
these units; `S412` collects their results. In `N412S` the kernel evaluates the inequalities of the
small maps that this part of the search uses. Their numbers are in the modules `N4X…`, and `N4T0`, …
put the parts together. The module `BestT10` contains trees of boxes for the triangulation of $X$,
`F1U1` such trees for the first of the six others. In the comments a box of such a tree is called a
state.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nats% "N4X4.bin"`): 2,266 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L21](../LeanCode/L21), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 21
```

This fetches the archives that are not in this folder yet, compares them with
[ARCHIVES.sha256](ARCHIVES.sha256), writes the modules, and then compares every Lean module of the
case and of the common libraries with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the
SHA-256 of the 6903 modules of the library `L21` and of the data files, of an archived file in its
unpacked form. `python3 unpack.py 21 --check` only compares the modules, and
`python3 unpack.py 21 --clean` removes the unpacked modules of `L21` again, but not those of `L22`;
`python3 unpack.py --clean` removes those of all cases.
