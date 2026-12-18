# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 4,844 Lean modules, stored compressed.

The modules of this folder are modules of the Lake library `T22`. The file
`Certificates/<folder>/<Name>.lean.xz` is the module `T22.<Name>`, and Lean needs it as
`LeanCode/T22/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The folders
only sort the packed files, and the name of a module is unique.

The proof uses sixteen statements about a minimizer, the fields of the structure
`T22.Census.Certificates` of [LeanCode/T22/Evidence.lean](../LeanCode/T22/Evidence.lean). The
table names for each folder the fields whose proofs need its modules; a module is counted for the
first field, in the order of the proof, whose theorem imports it. The sizes are those of the
packed files.

| Folder | Field | Data | Modules | MB |
| --- | --- | --- | ---: | ---: |
| [Force](Force) | `contacts` (178 modules), `degreeCap` (7) | Polynomial inequalities for the first properties of a configuration in equilibrium with an energy of at most $185.28753615$ (Section 6): the separation of the points, the crossing of two contacts, the numbers of neighbours, the four counting inequalities and the covering of the sphere. They are checked on boxes by subdivision of Bernstein coefficients | 185 | 9.4 |
| [Two](Two) | `contacts` | The bounds with two marked points for the common neighbours of a pair (Section 6) | 38 | 6.3 |
| [Tight](Tight) | `contactCount` | A fifth counting inequality for the contact graph: at most three points have four or seven neighbours (Section 8) | 109 | 5.3 |
| [Param](Param) | `degreeCap` (4), `first` (2) | The polynomial inequalities of the bound that excludes a vertex of degree eight in the mesh (Section 8, files `ParamPole…`), and two tables for the functions of a triangle | 6 | 0.4 |
| [Chart](Chart) | `degreeCap` | Polynomial approximations with certified errors of the functions of a spherical triangle that the charts of Section 11 use, among them its angles and the heights above its sides, as functions of the three inner products | 15 | 4.7 |
| [Pregraph](Pregraph) | `degreeCount` | The counting inequality for the mesh: at most three vertices have degree four or seven (Section 8) | 166 | 5.2 |
| [Pregraph/Insert](Pregraph/Insert) | `inserted` | The counting inequality that bounds the number of the inserted edges by five (Section 8) | 166 | 6.0 |
| [Split](Split), [Split/Next](Split/Next), [Split/Blend](Split/Blend), [Split/Double](Split/Double), [Face/Crown](Face/Crown), [Rank/Census](Rank/Census) | `census` | The census of the triangulations (Section 9): the lists of the graphs with 6 to 22 vertices that arise from the octahedron by vertex splittings, and for every splitting of a member either a reason why it need not be followed or a permutation that maps the result to a member of the next list. `Split/Next` contains the splittings of the 158,428 graphs of order 17. The other folders and the files of `Split` for the orders above 17 follow the graphs of the orders 18 to 22, in the eight parts into which the proof divides them | 272, 203, 125, 131, 82, 208 | 10.2, 9.8, 1.8, 3.3, 3.6, 4.5 |
| [Face](Face) | `census` (5), `strong` (1) | Lists of graphs of the census (files `FaceDeck…`) and one table of the bounds of Section 12 | 6 | 0.5 |
| [Pool](Pool) | `census` (8), `first` (60), `second` (4) | The eight lists of the 1,570,068 graphs (files `Pool0` to `Pool7`), and for the members that satisfy the conditions on the degrees the reasons of the two passes of Section 10 (files `PoolWindow…` and `PoolStage…`) | 72 | 14.8 |
| [Site](Site) | `first` | The tables of the site test of Section 10 | 17 | 1.7 |
| [Rank](Rank) | `degreeCap` (26), `direct` (24), `allContact` (4), others (5) | The tables of the bound of Section 10 that uses the rank of the Gram matrix: the four inequalities for triples on their boxes (files `RankBox…`), the supporting lines of the functions of one variable (files `RankTiltBank…`), the lists `residual`, `split`, `weak` and `strong` of 114,763, 98,282, 16,060 and 62 graphs (file `Streams`), and the reduction of the graphs all of whose edges are contacts (files `RankThin…`, Section 12) | 59 | 14.6 |
| [Price](Price) | `first` (39), `degreeCap` (1), `weakBounds` (1) | Tables of the prices of Section 11 | 41 | 3.6 |
| [Moment](Moment) | `marked` (13), `first` (7), `degreeCap` (6), `strong` (6), `census` (3) | Tables that the bounds of Sections 10 to 12 share, and the inequalities for four points of two neighbouring triangles | 35 | 13.1 |
| [Local](Local) | `direct` (43), `strong` (10), `degreeCap` (3), `marked` (2) | The graphs that can be realized with an inserted edge: for the members of the list `split` that satisfy the conditions on the degrees, a position in the list `weak` or an exclusion (Section 11, files `LocalSubset…`); and tables of polynomial approximations | 58 | 11.9 |
| [Face/Marked](Face/Marked), [Local/Rim](Local/Rim), [Moment/Marked](Moment/Marked), [Rank/Marked](Rank/Marked) | `marked` | The bounds for the nine graphs with an inserted edge that are treated by conditions on the inserted edges (Section 11): for each of the 110 conditions one module of the families `FaceMarkedData…`, `LocalRimSample…`, `MomentMarkProof…`, `RankMarkedData…` and `RankMarkedRun…`, and tables that they share | 110, 126, 121, 220 | 11.5, 5.1, 105.2, 70.3 |
| [Price/Calibration](Price/Calibration), [Price/ChartPages](Price/ChartPages), [Price/CutsB](Price/CutsB), [Price/CutsR](Price/CutsR) | `weakBounds` | The bounds for the other graphs with an inserted edge (Section 11): the calibrated prices, the charts, and the trees of case distinctions | 23, 505, 311, 144 | 6.4, 16.7, 7.2, 5.8 |
| [Face/Wide](Face/Wide), [Local/Wide](Local/Wide), [Moment/Wide](Moment/Wide), [Rank/Wide](Rank/Wide) | `weakBounds` | Bounds of the same form as those of the nine graphs for 148 members of the list `weak`; the number in the name of a file is the index of the graph in this list | 148, 148, 298, 296 | 12.2, 15.4, 71.8, 59.9 |
| [Local/Strong](Local/Strong) | `forest` (97), `strong` (96), `degreeCap` (18) | The subdivision trees for the 21,575 graphs of the list `fullLeft`, all of whose edges are contacts (files `LocalStrongZone…`); the trees of the bounds with the angles for 48 of the 62 graphs of the list `strong` (files `LocalStrongTree…`, `LocalStrongPass…`); and tables (Section 12) | 211 | 40.8 |
| [Local/Cube](Local/Cube) | `strong` | The inequalities for a triangle of contacts on the cube of its three inner products, for graphs of the list `strong` (Section 12) | 109 | 0.4 |
| [Ref](Ref) | `weakBounds` (47), `marked` (18), `strong` (13), `second` (1), `exception` (1) | The data of single graphs: the bounds for the contact graph of the candidate with an inserted edge (files `RefOrbit…`, Section 11), tables of the bounds of the nine and of the 148 graphs (files `RefGate…`, `RefWideGate…`), the twelve graphs whose angles are compared with signs and the exceptional graph (files `RefSigned…`, `RefStrong…`, Section 12), and the lists `fullLeft` and `sieve` of 21,575 and 63 graphs (file `FullData`) | 80 | 52.7 |

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), which
states each of the sixteen fields as a certificate. Two points are *in contact*, or neighbours,
if their inner product is at least $0.475$; a *minimizer* is a global minimizer of the energy; the
*candidate* is the configuration of the theorem; the *mesh* of a configuration is the
triangulation of the sphere that arises from the drawing of its contact graph when a diagonal is
inserted into every quadrilateral face, and these diagonals are the *inserted edges*.

The statements about the candidate itself (the critical parameter with its decimal places, the
energy, the equilibrium, the symmetry group, the faces of the polyhedron, and the constants of the
local analysis of Section 4) and the field `comparison` of Section 13 have their data in the
modules of [LeanCode/T22](../LeanCode/T22).

The folders that serve only the fields `census`, `marked` and `weakBounds` contain 72 % of the
modules. The folders `Moment/Marked`, `Moment/Wide`, `Rank/Marked`, `Rank/Wide`, `Ref` and
`Local/Strong` contain two thirds of the 0.6 GB.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`),
definitions that arrange them, and theorems that the Lean kernel proves by evaluating a checker on
the data: theorems of the form `check data = true := by decide +kernel`. Some modules of the
folders only join the statements of other modules of their family. All of them were written by
programs. Some headers name the program or its input; the programs are not part of this
repository, and nothing in the verification depends on them: Lean checks the modules as they are.

The unpacked modules have 2.7 GB. The largest packed file has 7.6 MB, and the largest unpacked
module 40 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T22`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `LeanCode/T22/<Name>.lean` for every `<Name>.lean.xz` below this folder and then
compares all 8,232 modules of the three libraries with [MANIFEST.sha256](MANIFEST.sha256), which
lists the SHA-256 of every module, a data module in its unpacked form. The program needs Python 3
only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T22/.gitignore](../LeanCode/T22/.gitignore) keeps the unpacked modules out of the
repository.
