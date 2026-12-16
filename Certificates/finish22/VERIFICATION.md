# First verification of the final reduction

> This record describes the staged run. See the [subsequent audit](../verification/README.md) for the later checks.

## What the proof depends on

The [theorem](../../AnalyticArguments/PROOF.md) is a computer-assisted conclusion based on the analytic implications, exhaustive enumeration and checked energy comparisons in this project. The trusted components include plantri 5.8, the final graph filters, the code implementing the inequalities and coverage checks, the recorded early batch runs, and the integer, rational and outward-rounded interval arithmetic libraries. The result has not been formalized in a proof assistant or independently peer reviewed. The [full route](../README.md) is available for external reproduction.

The last step needs ten stored factor files. No numerical optimization is required to verify these files. Each bound is a lower bound for all configurations under its stated restrictions. The two covers include all cut endpoints. The graph action and cut conditions can be read separately by the [inventory](inventory.py). The [geometry around a coplanar center](../cell22/README.md) is an optional additional exclusion. The global proof uses neither that center nor the earlier inverse or distance estimates.

## Computations repeated on Worldstream

Runs in this continuation used the local SSH alias and the Python environment in the [handoff](../README.md). Main directory names under `~/thomson22_route` were `finish-two-ikAcRWDV` and `recheck22-grSoqOwD`. The two-insertion calculation also passed in a clean tree named `replay-double-YUoTWTJp`. The table records separate runs on a shared machine. Some ran concurrently. Times do not include searching for certificates.

| Record | Scope | Elapsed |
|---|---|---:|
| [Analytic checks](logs/prereqs.log) | Candidate, local basin, candidate graph, separation, planarity, incidence, covering, completion and first spectral supports | 6 min 35 s |
| [Enumeration](logs/plantri.log) | Recompiled the pinned source with the degree filter, regenerated all eight parts and compared the 62,083,314-row digest | 4 min 28 s |
| [Archived batch audit](logs/history.log) | Reconciled 678 chunk reports and their output streams with the distributed lists | — |
| [Post-census](logs/through160.log) | Started with 16,060 weak and 62 strong rows and checked the post-census tests through the 160-mesh stage | 7 min 25 s |
| [Through 36](logs/through36.log) | Started at the 160-mesh checkpoint. Includes the weak reference cover and the last all-contact exclusion | 11 min 39 s |
| [From 36](logs/from36.log) | 27, then 40, then 60 strict comparisons, with all required earlier contact hypotheses. Ends at the two markings | 12 min 21 s |
| [One insertion](logs/record.log) | Eight exact inequalities, both symmetry images and all 64 closed grid cells | 35 s |
| [Two insertions](logs/double.log) | Two exact inequalities meeting at .550 | 38 s |
| [Second contraction](logs/direct.log) | Reevaluated all ten inequalities using separate exact moment assembly | 65 s |
| [Spectrum](logs/spectrum.log) | Matched every reference product to the table and independently summed the energy | — |

The older post-census scripts overlap at some intermediate checks. A row is counted once in the union. Older programs print the status at their own stage. The statements of what remains open in their logs have that historical meaning.

The first copy used to check the 36-to-two stage excluded tarballs, which also omitted `maps/plantri58.tar.gz`. The initial manifest check in [that log](logs/from36.log) records the omission. The 36-to-two calculation reads the existing graph streams and does not use this archive. The pinned archive was restored from the preceding clean project, all three manifests were checked again, and the generator was compiled and rerun successfully. The final distribution includes the archive.

## Which results are inherited

No single uninterrupted invocation from the original enumeration to the final conclusion is claimed. In particular, the large intermediate screens from 62,083,314 triangulations to 16,060 weak and 62 all-contact rows were **not rerun in full in this continuation**. Their original computations are part of the proof. See the [earlier record](../verification/README.md), [rank pass](../maps/pass.log), [second pass](../finish/pass2.log), [all-contact replay](../verification/strong.log) and [weak pass](../families/weak.log) with its [retry](../families/retry.log).

The [first historical replay](../verification/first.log) stopped at a missing copy of the reference graph after producing the second-pass output. Its digest is the one used in the subsequent corrected run. The [stream audit](../verification/audit.py) checks identities, containment and the branch crossing. In this continuation [history.py](history.py) compared selected screening sources with the older working directory and reassembled the ordered outputs of 226 first-pass chunks, 58 second-pass chunks, 29 complete-graph chunks, 27 univariate chunks, 13 and 17 tree chunks, and 179 and 129 family chunks. The old working directory is needed only for that retrospective audit. The archive contains the full regeneration route. Matching a digest or a report is a data integrity check. Reproducing each inequality requires the corresponding arithmetic run.

## Independent checks of the last comparisons

The primary checkers are [verify.py](verify.py) and [the two-insertion verifier](../double22/verify.py). The [second implementation](direct.py) uses the separate state polynomial routines to assemble the forms with rational coefficients and FLINT integer matrices to contract the dyadic factors. It explicitly checks the involution, reconstructs the pair bounds, enumerates all neighbor subsets for the lower endpoints, verifies every block dimension and coefficient, and tests the residual charge again. The secondary proof shares the graph decoder, the angular support tables, the mathematical comparison and some polynomial helpers. It is not a wholly independent proof of the earlier route.

Small differences in the final charges are expected. The direct calculation eliminates a quartic monomial in each patch before contraction. The primary method can use a different determinant pivot and cancel its coefficient afterwards. The two lower bounds can differ because absolute values are taken only after the cancellation. Both are strict for every witness. The least direct floor rounded down is $185.2876447772419329$, still more than $.00010862$ above $U$.

The [rejection tests](test_rejections.py) checked that deleting any single box or moving the first cut by .001 in the wrong direction breaks the cover. They also tested the wrong marking, a duplicate cut, zero factors and a surplus block. See [the results](logs/negative.log). The [proposal reproduction](logs/reproduction.log) rebuilt one numerical trial with new libraries and reproduced its packed witness byte for byte. Discovery is optional and its numerical stopping rules are outside acceptance.
