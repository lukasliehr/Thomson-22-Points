# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the enumeration of
the triangulations, and the analytic part of the proof. The folder is the source directory of
three Lake libraries; the module `T22.Candidate` is the file `T22/Candidate.lean`.

| Path | Contents |
| --- | --- |
| [T22](T22) | The proof of the theorem for 22 points. The folder holds 3,314 modules with 249,876 lines: definitions, soundness theorems, the analytic arguments, and the certificates with little data. All modules lie in this one folder; the table below sorts them by the steps of the proof. The 4,844 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to 22 points, from the library Lean4CAP: evaluation in the kernel and packed arithmetic (`Core`), finite enumeration (`Enum`), interval arithmetic (`Interval`), the passage from a positive definite matrix to a bound near a critical point (`LocalMin`), positive definite matrices (`PSD`), isolated zeros of a function of one variable (`Root`), the three-point bound (`Schema`), the sign of a polynomial on a box by subdivision of Bernstein coefficients (`Subdivision`), a polynomial below the Coulomb potential on an interval (`UniPos`), and weighted sums of squares (`Wsos`). 72 files with 18,429 lines. |
| [CAPNumeral](CAPNumeral), [CAPNumeral.lean](CAPNumeral.lean) | The notation `hex% "…"` for large natural numbers. It is an elaborator that Lake compiles to native code; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson22.thomson_22_points` from `T22.candidate` of
[T22/Candidate.lean](T22/Candidate.lean), from `T22.Census.verified` of
[T22/Classify.lean](T22/Classify.lean) and from the theorems of this library on the symmetry group
and the faces.

The three libraries consist of the modules that `Showcase_WithProofs.lean` imports, directly or
through other modules, and of the file `CAPNumeral.lean`. They are byte for byte the modules of
the verified build, and for this reason no import was removed: about 220 of the modules, among
them some modules of `CAP/Schema` and `CAP/Wsos`, are imported by other modules and contain no
declaration on which the theorem depends.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborator `hex%` only writes number literals, which the kernel checks
like every other term. Six modules of `T22` define eight further elaborators of this kind:
`chartLanes%` (`ChartFitNat`), `sparseLanes%` and `narrowLanes%` (`ForceLanes`), `stage%` and
`start%` (`ForcePropose`), `cubeLanes%` (`ForceUnitLanes`), `rimIndex%` (`LocalRimSparse`) and
`chartTicket%` (`ParamChartTicket`). They unpack or recompute packed numbers and return `Nat`
literals (`chartTicket%` a record of such literals), and the kernel checks every statement about
them. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T22

The proof derives the theorem from statements about the configuration $X(s)$ and from sixteen
statements about an arbitrary minimizer, the fields of the structure `T22.Census.Certificates` of
[T22/Evidence.lean](T22/Evidence.lean). The table follows the order in which the proof uses them.
A module is counted in the first row whose theorem imports it, directly or through other modules;
so a row also contains the definitions and checkers that later rows share. The sections are those
of [AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
third column gives the number of the modules that are stored in this folder, and the fourth the
number of the data modules of [Certificates](../Certificates).

| Statement | Section | Modules | Data modules | Theorem |
| --- | ---: | ---: | ---: | --- |
| The configuration $X(s)$: configurations, energy and congruence (`Basic`); the energy of $X(s)$ as a function of $s$ (`Formula`, `Spectrum`); the critical parameter with its decimal places and those of the energy (`Param…`); existence of a minimizer and the equations of equilibrium (`Minimizer`, `Stationary`); the equilibrium of $X(s)$ (`LocalStationary`); the symmetry group (`Sym…`, `Symmetry`) and the faces (`Face…`, `Faces`) | 3, 15 | 30 | 0 | `T22.candidate` |
| Field `contacts`: the first properties of a configuration in equilibrium with an energy of at most $185.28753615$: separation, common neighbours, no crossing, the numbers of neighbours, four counting inequalities, the covering of the sphere (`Force…`, `Two…`, `Early`); the drawing of the contact graph on the sphere (`Face…`) | 6, 7 | 454 | 217 | `T22.Census.contact_tests` |
| Field `contactCount`: at most three points have four or seven neighbours (`Tight…`) | 8 | 81 | 109 | `T22.Drawing.three_contact` |
| Field `degreeCap`: every vertex of the mesh has a degree of at most seven (`ParamDegree7`, `SevenOrdinary`). The row also contains what the later rows share: the realization of a graph by a minimizer (`State`), relabellings (`Transport`), the tables of the bounds for pairs and triples (`Rank…`, `Price…`, `Chart…`, `Moment…`), and the local analysis at the candidate (`Local…`) | 4, 7, 8 | 296 | 80 | `T22.Drawing.degree7` |
| Field `degreeCount`: at most three vertices of the mesh have degree four or seven (`Pregraph…`) | 8 | 42 | 166 | `T22.Drawing.mesh_extremes` |
| Field `inserted`: at most five edges of the mesh are inserted (`PregraphInsert…`) | 8 | 28 | 166 | `T22.Pregraph.at_most_five` |
| Field `census`: the triangulations that arise from the octahedron by vertex splittings, with the restrictions of Section 8, and the list of 1,570,068 graphs (`Split…`, `Enumerated`, `Pools`) | 9 | 198 | 1,037 | `T22.Split.Strict.complete` |
| Field `first`: the first bound from the statistics of a graph and from the rank of the Gram matrix (`Site…`, `Direct…`, `Hybrid…`, `Bill…`, `Pool…`) | 10 | 303 | 126 | `T22.Census.Sweep.first` |
| Field `second`: the second bound of this kind (`Rank…`, `PoolSecond`) | 10 | 37 | 7 | `T22.Census.Compact.second` |
| Field `direct`: the graphs that can be realized with an inserted edge (`LocalSubset…`) | 11 | 26 | 67 | `T22.Price.Subset.consolidate` |
| Field `marked`: bounds for graphs with a marked inserted edge (`MomentMark…`, `FaceMarked…`, `RankMarked…`, `LocalRim…`) | 11 | 766 | 610 | `T22.Moment.Marked.all_solved` |
| Field `weakBounds`: the bounds for the other graphs with an inserted edge (`PriceChart…`, `PriceCut…`, `FaceWide…`, `RankWide…`, `MomentWide…`, `LocalWide…`) | 11 | 706 | 1,921 | `T22.Price.Chart.Cap.completed` |
| Field `allContact`: a first reduction of the graphs all of whose edges are contacts (`RankThin`) | 12 | 2 | 4 | `T22.Census.thin_reduction` |
| Field `forest`: subdivision trees for these graphs (`LocalStrongForest`, `LocalStrongAll`) | 12 | 11 | 97 | `T22.Strong.Ordinary.forest` |
| Field `exception`: one graph that is treated separately (`RefStrong…`) | 12 | 15 | 1 | `T22.Census.sieve47` |
| Field `strong`: the bounds for the remaining graphs all of whose edges are contacts (`RefSigned…`, `LocalCube…`, `LocalStrongFinal`) | 12 | 254 | 236 | `T22.Strong.signed`, `T22.Strong.Signed.toInputs` |
| Field `comparison`: the bound with a quadratic penalty for the contact graph of the candidate (`Ref…`, `ReferenceCase`) | 13 | 58 | 0 | `T22.Reference.penalty_claim`, `T22.Census.reference_case` |
| The assembly: the sixteen statements (`Evidence`), the proof that every minimizer is congruent to $X(s)$ (`Analytic`), the proofs of the sixteen statements (`Inputs`, `Classify`), and the theorem in a second form (`Conditional`) | 14 | 7 | 0 | `T22.Census.Certificates.classify`, `T22.Census.verified` |

The names of the modules grew with the proof. The beginning of a name is the name of a family of
modules, which often serves several statements, because the same checker and the same tables are
used in several places; the modules in parentheses are examples of each row and not complete
lists.

The module [T22/Conditional.lean](T22/Conditional.lean) proves the theorem in a second form,
`T22.ofInputs`: there the equality case is stated with a rotation in place of an orthogonal
transformation, the symmetry group by its number of elements, and the polyhedron by the numbers of
the faces with two and with three points. The theorem of [Showcase.lean](../Showcase.lean) does
not use this module.

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) numbers the points as the library does: the
point `X s i` is the point `T22.P s i`. The vertices of the octahedron have the labels 0, 3, 6, 7,
11, 17, the vertices of the tetrahedron the labels 5, 8, 13, 20, and the other twelve points the
remaining labels. The list `edges` of the statement is the list `T22.Face.pairs` of
[T22/FaceCliques.lean](T22/FaceCliques.lean). The list `triangles` contains the triples of
`T22.Face.triples` of that file in the same order, each with its three labels in increasing order;
the library lists the labels of 20 of the 40 triples in another order. The theorems `edges_eq` and
`triangles_eq` of [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) compare the lists.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| the candidate, the reference | The configuration $X(s)$ of the theorem at the critical parameter. Its contact graph is the reference graph `T22.Census.refCode`. |
| `C01` to `C18`, `Section …`, `§…` | The numbers of the certificates and of the sections of the reference proof, an earlier computer-assisted proof of the theorem that does not use Lean. |
| contact, mesh, inserted edge | Two points are in contact if their inner product is at least $0.475$. The mesh of a configuration is the triangulation of the sphere that arises from the drawing of its contact graph when a diagonal is inserted into every quadrilateral face; the diagonals are the inserted edges. |
| weak, strong, full | A graph is treated as weak if some edge of the mesh is inserted, and as strong or full if all edges of the mesh are contacts. |
| key, word, row, bank, pool | A graph on the 22 labels is encoded by a natural number, its word, in the format graph6. The lists of graphs are stored in rows, banks and pools of such numbers. |
| price, score, ticket, ledger, receipt | The price or score of a graph is a lower bound for the energy of the configurations that realize it; tickets, ledgers and receipts are the records by which the parts of a long list are checked and joined. |
| leaf, forest, tree | A leaf is a box of a subdivision on which a test succeeds; a tree or a forest records a subdivision. |
| generated modules | The data modules of [Certificates](../Certificates). |
| `T17.…`, `Thomson17-Verify`, "the server proofs", `T18.…`, `Thomson18.…`, `N11.…`, `N14.…`, `N15.…`, `N16.…`, `Lean4CAP … (f307423)` | The Lean proofs for other numbers of points and the library Lean4CAP at a revision of its development, from which some modules of `T22` were adapted. The comments record the origin only: every module that the proof uses is in this repository. |
| `tools/…`, `scratch/…`, `work/…`, `cap/…`, `upstream/…`, `finish22/…` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
