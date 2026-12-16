# Verification record

All mathematical checks in this round ran on Worldstream with assertions enabled and single-thread BLAS per worker. The starting files were the previous GitHub handoff extraction at `~/thomson22_route/publish-handoff/github-QXGDIN5X`. Its input checksums and residual stream passed. The old graph census was **not regenerated** in this round. Coverage through the 36-mesh checkpoint is inherited from [the earlier records](../finish9/records/README.md), including the use of plantri.

The proof can be replayed from the original nine-family result with `JOBS=6 bash replay.sh --four`, or from 36 weak and zero all-contact cases with `JOBS=6 bash replay.sh --delta`. Run from the `Certificates` directory with the [Worldstream environment](../README.md#replay-depths).

| Record | Scope |
|---|---|
| [Candidate](logs/local.log) | `bash check.sh --local` checked the root, symmetry, local basin and contact-graph comparison |
| [Through nine](logs/through-nine.log) | Previous nine-family distribution in a clean directory, verifying its 27 strict comparisons from 36 and all nine lower bounds |
| [Through four](replay.log) | Fresh continuation replay with 48 exact comparisons, the 37-product theorem, both enumerations and the stored work list |
| [Rejection tests](logs/negative.log) | Missing prerequisites, damaged data and invalid or ineffective cut terms |

The previous 36-to-nine check took 1 min 33.475 s and the new nine-to-four check took 1 min 27.361 s, both with six workers. These timings exclude proposal searches and earlier stages. The second and third runs used `~/thomson22_route/verify-four-qVdyqsRf`. The old stage was checked first, before adding the continuation to the clean directory. The continuation checked the same input partition and the new stored factors. The [ledger](ledger.tsv) contains five strict whole-family exclusions, six floors and 37 conditional tests. All reported lower bounds include the arithmetic error charge. Parallel workers may report the checks in a different order.

The 46,221 orbit representatives form an upper bound on the discrete work still needed. Their enumeration is exact for the listed necessary conditions. It makes no claim that every set can be realized. The largest remaining analytic problem is excluding every stationary realization on these four meshes at the trial energy. This is a staged computer-assisted result. The replay uses the geometric arguments, trusted integer and interval arithmetic, and the preceding coverage proof.

A separate proposal with fresh numerical libraries used `D=6 PRIOR=4,6,7,8,10,12,14 GE=1:0 BITS=28 bash continuation/search.sh 12279 w0` and an empty output directory. It reproduced [the stored archive](rules/12279-strong-a.qx) byte for byte. This checks the search entry point. The proof uses the exact verification of the archived inequalities.
