# Verification record

The [proof](../../AnalyticArguments/PROOF.md) is a computer-assisted argument. Its mathematical conclusion is subject to the geometric reductions and the correctness of the enumeration, implementations and arithmetic described here. The proof has not been independently peer reviewed.

## Full replay

On 16 December 2026, a single invocation of `bash replay.sh --full` on Worldstream ran from 17:50:32 to 19:04:13 UTC and exited successfully. It used the [original proof inputs](https://github.com/lukasliehr/Thomson-22-Points/tree/ad371acedc0cd131aa5a1155e14b782ea036769e). All four input manifests still matched after the run. The [environment record](runs/environment.log) includes the command, versions, worker settings and transcript digest. The workstation lost its monitoring connection during the family comparison. The same process continued on the server and finished without a restart.

The [full transcript](runs/full.log) follows the computation from the local estimates through the graph census to the last two exclusions. Counts of open cases printed by intermediate stages describe the input to later ones. The final check reports no unresolved competitors. The [transcript audit](runs/transcript.log) checks 39 milestones in order, all nine residual graph streams and the ten final lower bounds against the separate runs.

To check the archived transcript from the repository root, run `python3 -B Certificates/verification/check_run.py`. To compare a new run with this record, pass the path to its log as an argument. Checking a transcript alone cannot establish the energy bounds. The [replay guide](../README.md) gives the commands to recompute them.

## What is trusted

1. **Enumeration.** The proof uses the bundled [plantri 5.8 source](../maps/plantri58.tar.gz) for the exhaustive enumeration of unlabelled 4-connected sphere triangulations. The [filter](../maps/screen.c) tests completed degrees at the final level. The eight residues must form an exhaustive partition. This argument assumes the generator is correct. There is no second independent enumeration algorithm.
2. **Mathematical implications.** The proof uses the [contact, incidence and completion lemmas](../maps/GEOMETRY.md), the force equations, positive kernel inequalities, interval reductions and finite covering arguments. Every cut must cover its boundary. Energy bounds on a mesh require its specified hypotheses. Isomorphism of the unmarked contact graphs alone does not transfer supporting-plane inequalities.
3. **Implementations.** The checkers and their numerical libraries are part of the trusted computation. The floating-point proposal routines can influence which candidate matrices are tried. A certificate is accepted through integer, rational or outward-rounded interval comparisons, with explicit residual error charges. The graph streams are compared in order. A changed stream has to be reconciled before using dependent results.

## Reorganization and provenance

The [audit snapshot](https://github.com/lukasliehr/Thomson-22-Points/tree/ad371acedc0cd131aa5a1155e14b782ea036769e) preserves the exact input tree and four original checksum manifests. The [file comparison](compare_release.py) checked all 1,373 digests from the original manifests and then matched 1,280 implementation and data files under `Certificates/` byte for byte. It also checked that the full-route commands are unchanged. See [the comparison log](runs/mapping.log). The new entry point adds the inventory and supplementary checks, and the documentation links reflect the new locations.

The original working tree, solver state and machine-specific directories are unnecessary for reproduction. To compare this checkout with the audit snapshot, run the following from the repository root in a clone containing the snapshot commit.

```bash
old=$(mktemp -d)
git archive ad371acedc0cd131aa5a1155e14b782ea036769e | tar -xf - -C "$old"
python3 -B Certificates/verification/compare_release.py "$old"
```

## Graph census and screening

The [batch table](runs/batches.tsv) contains one row per fresh batch with input, exclusion and retention counts, the SHA-256 digest of the ordered retained bytes and a lower bound where the original checker reports one. Rows are in graph-stream order. [batches.py](batches.py) checks that each segment of the distributed output has the recorded digest, their lengths exhaust the file, the counts reconcile and the reported lower bounds exceed the cutoff. The [cross-check](runs/reconciled.log) compared the new retained bytes with the original working files, batch by batch. All 678 outputs agreed.

| Screen | Inputs | Excluded | Retained |
|---|---:|---:|---:|
| Rank-three test | 62,083,314 | 61,968,551 | 114,763 |
| Second rank and star test | 114,763 | 16,481 | 98,282 |
| All-contact rank test after degree filtering and removal of the reference | 22,473 | 898 | 21,575 |
| All-contact Legendre comparison | 21,575 | 20,742 | 833 |
| Short all-contact trees | 833 | 734 | 99 |
| Deeper all-contact trees | 99 | 36 | 63 |
| Nonempty marking, first family pass | 98,282 | 77,743 | 20,539 |
| Nonempty marking, second family pass | 20,539 | 4,479 | 16,060 |

The [other all-contact comparison](../endgame/README.md) reduces 63 to 62 before the post-census checks. The nonempty-marking branch starts again from 98,282. The two branches are disjoint as conditions on realizations, even when they use identical completed graphs. These counts are computational case counts, not counts of stationary configurations.

## Cross-checks in the published layout

| Check | Result |
|---|---|
| [Integer-only reference calculation](runs/reference.log) | Bisection and outward integer intervals reproduced the 104 parameter places, the 100 energy places and all adjacencies in the reference graph |
| [Combinatorial audit](runs/coverage.log) | Reconstructed the last nine meshes and the logical implications of 100 certificate headers without reading the intermediate restrictions or lists of surviving markings. Only three labelled markings survived, giving two orbits |
| [Final arithmetic](runs/last.log) | Verified all eight boxes for one insertion and both halves for two insertions, including their common endpoints |
| [Second implementation](runs/direct.log) | Recomputed the ten inequalities by a separate polynomial assembly and integer Gram multiplication |
| [Rejection tests](runs/negative.log) | Rejected omitted boxes, an uncovered interval, a wrong marking, duplicate cuts, zero factors and a surplus block |

The [finite audit](endgame.py) enumerates graph symmetries by propagating the image of a face. It first removes forced contacts from the set of possible insertions. It then tries every remaining subset and tests the exclusion conditions directly. To check the last closed boxes it tests every endpoint and a midpoint of every intervening interval in each coordinate. This suffices because the truth value of membership in a box is constant on each of the resulting strata. In the single-insertion case there are 2,025 strata. These finite checks test coverage, not the energy estimates themselves.

The two final arithmetic implementations share the graph data, mathematical hypotheses, angular tables and some utilities. They can choose different monomials to eliminate using a vanishing four-point Gram determinant. The absolute coefficient charges can consequently differ. The least primary floor is $185.2876450505785061$. The least floor in the other calculation is $185.2876447772419329$. Each exceeds $185.28753615$.

## Earlier records

The [first census record](initial.md), [post-census handoff](../finish9/records/README.md), [four-mesh stage](../continuation/VERIFICATION.md), [two-marking stage](../sparse22/VERIFICATION.md) and [initial final comparison](../finish22/VERIFICATION.md) describe the separate runs during development. Their scopes and stopping points differ. In particular, a missing staging file interrupted an early replay, and one later working copy initially omitted the bundled generator archive. The corrected files and their provenance are recorded in those notes.
