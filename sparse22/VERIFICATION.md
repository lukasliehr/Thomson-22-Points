# Verification record

All compilation, proposal searches and proof arithmetic for this continuation ran on Worldstream. The project root was `~/thomson22_route`. Searches ran in `math-vdYa1fKz` and separate agent directories. The independent replay tree `verify-small-ZYCF5r9W` started as a copy of the preceding clean four-mesh checkpoint. All earlier recorded input checksums passed before the new files were added. The original triangulation census was inherited from [the preceding records](../continuation/VERIFICATION.md), including the use of plantri. It was not regenerated in this continuation.

## Which calculations are needed

The [replay interface](../HANDOFF.md#replay-depths) permits different starting assumptions. The following calculations were checked by stage. Each computational energy comparison uses exact integer or rational arithmetic, including the cost of the residual coefficients. All strict comparisons use $U=185.28753615$.

| Record | Scope |
|---|---|
| [Candidate](logs/reference.log) | Root, reference products, local basin and contact-graph comparison |
| [36 to nine](logs/from36.log) | 27 strict comparisons and the partition. The nine superseded energy floors are unnecessary |
| [From nine](logs/from-nine.log) | 40 earlier comparisons, then the structural and labelled exclusions to the three-case checkpoint. Includes the initial floors |
| [Four-cell proof](logs/shape.log) | Starting from four, 28 comparisons before the 119-marking table and 14 structural branch comparisons |
| [Three-case checkpoint](logs/stage3.log) | The intermediate two-cell theorem, before removing the singleton at $(3,11)$ |
| [Latest replay](logs/tail.log) | Starting from four, all added strict comparisons, the final energy floors and the two-cell geometry |
| [Absent-state regression](logs/states.log) | Three witnesses evaluated with both charging rules. An incomplete labelling was rejected |
| [Three omissions](logs/inverse35.log) | Optional 35-product result on the older four-family list |
| [Four omissions](logs/inverse33.log) | Placement, fixed and moving force estimates. Includes the new placement using only contacts |
| [Geometric exclusions](logs/distance.log) | Small-circle, Procrustes and contact-star bounds |

The nine-to-four historical proof has 48 comparisons. For this route six old floors and the two count rules for 455 are omitted. The remaining forty establish five strict exclusions and all contact and count hypotheses used here. The original 46,221 orbit list need never be traversed. The [runner](replay.py) checks the source graph digest and the contact hypotheses against the actual arithmetic before proceeding from nine. Starting from four instead accepts the previous results and checks the SHA-256 digest of their restrictions.

## Arithmetic and coverage

The [first ledger](ledger.tsv) contains 28 strict comparisons. The [119-marking table](orbits.tsv) is generated twice, by fixed-set counting and enumeration of canonical images. The [branch ledger](cover.tsv) has one line per additional certificate and all translations of its hypothesis. The union of the excluded sets is taken independently within each mesh. Tests may overlap. The 32 tests cover 117 marking orbits and the [residual stream](open.tsv) contains the complement. The two-cell check reconstructs the common graph and verifies the listed face orientations. The [final energy table](bounds.tsv) is produced only after verifying that every remaining marking is covered by a checked inequality. Every bound in the ledgers is rounded down at $10^{-16}$.

The latest calculation therefore needs **60 strict comparisons after the four-family checkpoint**, plus two optional bounds. The four-cell theorem alone needs 42. The direct continuation from 36 uses 27 earlier strict comparisons, followed by 40 and then 60. This saves 17 obsolete comparisons and bypasses the old marking list. These counts exclude the inherited work required to reach 36. The separate inverse, distance and regression checks do not enter the count.

The final four-mesh continuation with the two floors took 2 min 54.162 s with six workers on the shared machine. This is replay time for this stage. It excludes searches, earlier stages and the original graph census. The recorded bound on the weaker case is $185.2840895078812939$, leaving a gap below $.003447$ to the strict reference upper bound. The proof of global optimality and uniqueness is still incomplete.

Running `python3 -B sparse22/prune.py` finds a smallest subcover among the stored final branch tests, minimizing file size after the number of tests. This is a finite calculation about the supplied certificates. It makes no claim that a different inequality could not cover several cases.

The solver and its stopping criteria are outside the acceptance path. In particular a numerical lower estimate above the cutoff can fall below it on export. Conversely, an intermediate iterate can be refined and verified after later iterations become unstable. The files with suffixes `.out` and `.fit` in the logs directory are proposal records. See [the search notes](SEARCH.md).
