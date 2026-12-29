# Certificates

The computational part of the proof for 20 lines: exact data on which the Lean kernel evaluates the
checkers of [LeanCode](../../LeanCode). The data are 9147 Lean modules and 3,069 data files in 30
compressed archives. The archives are assets of the release `certificates` of this repository, with
names of the form `20-Lines-Triangulations-1.tar.xz`; `unpack.py` writes them into this folder
without the first part of the name.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](../../../../releases/download/certificates/20-Lines-AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `CTab…`) (Section 3) | 29 | 0.32 | `L20.T64x64.cov`, `L20.tabs_good` |
| [DegreeLists](../../../../releases/download/certificates/20-Lines-DegreeLists.tar.xz) | Inequalities for the numbers of lines with four, five, …, eleven neighbours (`Cut…`) (Section 6) | 2 | 0.001 | `L20.Cl.cut` |
| SmallMaps [1](../../../../releases/download/certificates/20-Lines-SmallMaps-1.tar.xz) [2](../../../../releases/download/certificates/20-Lines-SmallMaps-2.tar.xz) [3](../../../../releases/download/certificates/20-Lines-SmallMaps-3.tar.xz) [4](../../../../releases/download/certificates/20-Lines-SmallMaps-4.tar.xz) [5](../../../../releases/download/certificates/20-Lines-SmallMaps-5.tar.xz) [6](../../../../releases/download/certificates/20-Lines-SmallMaps-6.tar.xz) [7](../../../../releases/download/certificates/20-Lines-SmallMaps-7.tar.xz) [8](../../../../releases/download/certificates/20-Lines-SmallMaps-8.tar.xz) [9](../../../../releases/download/certificates/20-Lines-SmallMaps-9.tar.xz) [10](../../../../releases/download/certificates/20-Lines-SmallMaps-10.tar.xz) [11](../../../../releases/download/certificates/20-Lines-SmallMaps-11.tar.xz) [12](../../../../releases/download/certificates/20-Lines-SmallMaps-12.tar.xz) [13](../../../../releases/download/certificates/20-Lines-SmallMaps-13.tar.xz) [14](../../../../releases/download/certificates/20-Lines-SmallMaps-14.tar.xz) [15](../../../../releases/download/certificates/20-Lines-SmallMaps-15.tar.xz) | The 915,924 small maps that do not occur in the triangulations of a group, with one inequality for each of them (Section 8) | 3165 | 443.1 | `L20.N4fJ.tabs`, …, `L20.N5J.tabs` |
| Triangulations [1](../../../../releases/download/certificates/20-Lines-Triangulations-1.tar.xz) [2](../../../../releases/download/certificates/20-Lines-Triangulations-2.tar.xz) [3](../../../../releases/download/certificates/20-Lines-Triangulations-3.tar.xz) [4](../../../../releases/download/certificates/20-Lines-Triangulations-4.tar.xz) [5](../../../../releases/download/certificates/20-Lines-Triangulations-5.tar.xz) | The stored searches (`S4f…`, `S4g…`, `S4h…`, `S4i…`, `S4n…`, `S4e…`, `S5…`) and the lists of the triangulations (`SReg4f`, …, `SReg5`), 5,081 entries for 4,973 different triangulations (Section 7) | 4459 | 172.1 | `L20.J7.result`, `L20.J8.result`, `L20.D4e.result`, `L20.D5.result` |
| Exclusion [1](../../../../releases/download/certificates/20-Lines-Exclusion-1.tar.xz) [2](../../../../releases/download/certificates/20-Lines-Exclusion-2.tar.xz) [3](../../../../releases/download/certificates/20-Lines-Exclusion-3.tar.xz) [4](../../../../releases/download/certificates/20-Lines-Exclusion-4.tar.xz) [5](../../../../releases/download/certificates/20-Lines-Exclusion-5.tar.xz) | The certificates for 4,966 of the 4,973 triangulations: 2,451 with one inequality each, 2,515 with a division into parts, 460,196 inequalities together (Section 9) | 1223 | 217.5 | `L20.out4f`, …, `L20.out5` |
| [RelatedTriangulations](../../../../releases/download/certificates/20-Lines-RelatedTriangulations.tar.xz) | The five triangulations that arise from those of $X$ by other diagonals: 65,675 inequalities that lead to 336 parts (`F2R_…` to `F6R_…`), and the trees of boxes for these parts (`F2T…`, `F2U…`, …) (Sections 9 and 10) | 164 | 34.4 | `L20.F2End.fin`, …, `L20.F6End.fin` |
| [BestTriangulation](../../../../releases/download/certificates/20-Lines-BestTriangulation.tar.xz) | The two triangulations of the best configuration: 31,984 inequalities that lead to 218 parts (`CBest…`), the trees of boxes for these parts (`Best0T…`, `Best1T…`, …) (Sections 9 and 10), and the linear relations in the neighbourhood of $X$ (`RegFunnel…`, `RegArea…`, `RegSlab…`) (Section 11) | 103 | 17.7 | `L20.Best0End.fin`, `L20.Best1End.fin`, `L20.IsX.region00Wide` |
| [Neighbourhood](../../../../releases/download/certificates/20-Lines-Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood $1/4000$ of the best configuration (`LocData…`) (Section 11) | 2 | 0.005 | `L20.IsX.local_unique00` |

The third column gives the number of modules, the fourth the size of the archive. The modules and
the data files have 1517.0 MB in unpacked form. The theorems are in the modules of the archives or
in the modules of [LeanCode](../LeanCode) that import them. The sections are those of
[AnalyticArguments](../AnalyticArguments).

The letters after the digit in the name of a search module give the part of the search; the README
of [LeanCode](../LeanCode) explains them. The rest is a number. For the part 12 of the search `4g`,
`S4g12D` contains the partial triangulations where the evaluations of the kernel start, and
`S4g12U1` the steps of these evaluations; `S4g12` collects their results. In `N4g12S` the kernel
evaluates the inequalities of the small maps that this part of the search uses. Their numbers are in
the modules `N4bX…`, `N4cX…`, `N4fX…` and `N5X…`, and `N4gT0`, … put the parts together. The module
`Best0T1` contains trees of boxes for the first triangulation of $X$, `F2U1` such trees for the
first of the five others. In the comments a box of such a tree is called a state.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nats% "N4bX4.bin"`): 3,069 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L20](../LeanCode/L20), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 20
```

This fetches the archives that are not in this folder yet, compares them with
[ARCHIVES.sha256](ARCHIVES.sha256), writes the modules, and then compares every Lean module of the
case, of the cases of 21 and 22 lines that it uses, and of the common libraries with the manifests.
[MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 9358 modules of the library `L20` and of
the data files, of an archived file in its unpacked form. `python3 unpack.py 20 --check` only
compares the modules, and `python3 unpack.py 20 --clean` removes the unpacked modules of `L20`
again, but not those of `L21` and `L22`; `python3 unpack.py --clean` removes those of all cases.
