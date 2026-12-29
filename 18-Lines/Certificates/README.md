# Certificates

The computational part of the proof for 18 lines: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). The data are 2439 Lean modules and 540 data files in 13 compressed archives.
The archives are assets of the release `certificates` of this repository, with names of the form
`18-Lines-DegreeLists.tar.xz`; `unpack.py` writes them into this folder without the first part of the name.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](../../../../releases/download/certificates/18-Lines-AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32, 64 and 128 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `GT…`, `CTab…`) (Section 3) | 70 | 1.1 | `L18.T64x64.cov`, `L18.tabs_good` |
| [DegreeLists](../../../../releases/download/certificates/18-Lines-DegreeLists.tar.xz) | Inequalities for the numbers of lines with four, five, …, eleven neighbours (`Cut…`), and five lists that do not occur by the prices of the neighbourhoods (`Empty…`) (Section 6) | 12 | 0.03 | `L18.Cl.cut` |
| SmallMaps [1](../../../../releases/download/certificates/18-Lines-SmallMaps-1.tar.xz) [2](../../../../releases/download/certificates/18-Lines-SmallMaps-2.tar.xz) [3](../../../../releases/download/certificates/18-Lines-SmallMaps-3.tar.xz) | The 193,233 small maps that do not occur in the triangulations of a family, with one inequality for each of them (Section 8) | 560 | 68.9 | `L18.N4J.tabs`, `L18.N5J.tabs` |
| [Triangulations](../../../../releases/download/certificates/18-Lines-Triangulations.tar.xz) | The stored searches for the two families of lists (`S4…`, `S5…`), the theorems that put their parts together (`F4J`, `F5J`), and the triangulations that the searches leave (`SReg4`, `SReg5`) (Section 7) | 904 | 26.8 | `L18.F4.it`, `L18.F5.it` |
| [OneMoreLine](../../../../releases/download/certificates/18-Lines-OneMoreLine.tar.xz) | The certificate which shows that there are no 19 lines at the angle $\arccos c_0$ (`None19D`) (Section 4) | 1 | 0.03 | `L18.none19` |
| Exclusion [1](../../../../releases/download/certificates/18-Lines-Exclusion-1.tar.xz) [2](../../../../releases/download/certificates/18-Lines-Exclusion-2.tar.xz) | The certificates for the 1,215 other triangulations: 571 with one inequality each, 644 with a division into parts (`CA…`, `CR…`, `CS…`, … contain several triangulations each, `CT…`, `CU…`, `CF…` one large division) (Section 9) | 372 | 60.3 | `L18.out4`, `L18.out5` |
| [SecondMaximum](../../../../releases/download/certificates/18-Lines-SecondMaximum.tar.xz) | The 36 regions around the second local maximum: 1,016 cells, each with a reference configuration of its own (`HN…`) (Section 10) | 219 | 5.1 | `L18.HC337.none` |
| BestTriangulation [1](../../../../releases/download/certificates/18-Lines-BestTriangulation-1.tar.xz) [2](../../../../releases/download/certificates/18-Lines-BestTriangulation-2.tar.xz) | The triangulation of the best configuration: 25,153 inequalities that lead to 60 regions (`CBest…`), and the 1,197 cells of these regions (`HB…`) (Sections 9 and 10) | 300 | 18.8 | `L18.CBestEnd.fin` |
| [Neighbourhood](../../../../releases/download/certificates/18-Lines-Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 11) | 1 | 0.004 | `L18.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules and
the data files have 368.2 MB in unpacked form. The theorems are in the modules of the archives or in
the modules of [LeanCode](../LeanCode) that import them. The sections are those of
[AnalyticArguments](../AnalyticArguments).

The digit after the first letter of a search module is the family, that is, the least number of
neighbours: four or five. The rest is the number of a part of the search. For the part 12 of the
family 4, `S412D` contains the states where units of the search start, and `S412U1` the steps of
these units; `S412` collects their results. In `N412S` the kernel evaluates the inequalities of the
small maps that this part of the search uses. Their numbers are in the modules `N4X…`, and `N4T0`, …
put the parts together.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nats% "N4X3.bin"`): 540 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L18](../LeanCode/L18), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 18
```

This fetches the archives that are not in this folder yet, compares them with
[ARCHIVES.sha256](ARCHIVES.sha256), writes the modules, and then compares every Lean module of the
case and of the common libraries with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the
SHA-256 of the 2506 modules of the library `L18` and of the data files, of an archived file in its
unpacked form. `python3 unpack.py 18 --check` only compares the modules, and
`python3 unpack.py 18 --clean` removes the unpacked modules again.
