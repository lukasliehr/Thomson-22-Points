# The earlier 160-mesh checkpoint

> Historical checkpoint. The [handoff](../HANDOFF.md) records the completed searches and nine remaining cases.

**Historical checkpoint.** For the later four-point bounds, updated strong rows and resolution of the reference mesh see [the new calculation](../third/README.md). The counts and search status below describe the earlier stage.

**The computer-assisted proof is incomplete.** The tetrahedral candidate gives the strict upper endpoint below. The new lower endpoint is an unconditional bound for the minimum under the same verification assumptions as the census. The gap is less than $0.052264$.

$$
 185.2352723384 < E_{22} < 185.28753615 .
$$

The [local proof](../local/LOCAL.md) gives the candidate energy as $185.287536149307582043997206980445\ldots$. The [candidate comparison](../candidate/README.md) already handles **every** configuration with that actual contact graph at threshold $.475$. Neither a symmetry assumption nor a numerical classification of local minima is used.

The [input to the next pass](weak.g6) has 160 families. Each has at least one inserted edge. The intermediate strong stream had 2 cases with 60 actual contacts. The strong meshes also occur on the weak list, giving **160 distinct unresolved triangulations**. Their conditions on a configuration are disjoint. Among the 160 open meshes, 109 have trivial automorphism group. A surviving graph need not have any actual realization.

## What changed mathematically

The earlier [strategy](../ROUTE.md) passes from separation and stationary identities to a labelled mesh with at most six weak diagonals. The number of potential weak sets on a 60-edge mesh is over 56 million before geometry. The crucial saving is still proving a statement for **all** choices on a mesh at once.

1. Reuse the stationary triple inequality *inside* the labelled Legendre comparison. If $E-U\ge B+\sum p_{ij}$, use $f+wp_{ij}$ as the new potential with constant $wB$. This gives a lower bound for $(1+w)E-wU$. One can recover an absolute energy bound even when strict exclusion fails. The [additional certificate](global/lower.log) forces the lower endpoint above by setting the multiplier for the existence of an inserted edge to zero. Consequently it also covers the surviving strong meshes.
2. On each edge put both opposite corners into one orthonormal frame. Their heights have opposite signs. The norms of their sum and difference depend on just **one nonedge product**. Applying Cauchy–Schwarz against two free vectors splits a five-product compatibility test into two three-product face functions and a one-product term. Combine with the exact angle sums and the linear angle inequality from a Delaunay diagonal. This [face comparison](charts/README.md) is the biggest reduction after the new stationary pass.
3. Where necessary, bisect the choice of diagonal, a nonedge product or a mesh-edge product. The [forests](cells/README.md) check both children. Splitting a product above the contact threshold can force the corresponding edge strong and simultaneously restrict both incident face functions.
4. For harder meshes use [conditional moment certificates](hybrid/README.md). Decompose a face into its all-strong state and up to three possible weak positions, sharing the weak moments on the common edge. Average **the products and indicators together** over automorphisms. A nonnegative expectation of a squared polynomial remains nonnegative. This handles nonsymmetric realizations. Only the exact affine residual after rational reconstruction decides acceptance.
5. On complete graphs a direct angle comparison removes most of the residuals. One-sided polynomial supports of the spherical angle can then be added to the [labelled three-point checks](strong/README.md), separately for each vertex orbit and sign.

## Accounting

The first computation produced [62 strong graphs](../endgame/strong.g6) and [16,060 nonempty-weak families](../families/weak-open.g6) from the 765,598,927 triangulations. See the [earlier replay record](../verification/README.md). The following counts are successive within each branch.

| Branch and test | Input | Excluded | Left |
|---|---:|---:|---:|
| Weak, [stationary polynomial](global/README.md) | 16,060 | 10,334 | 5,726 |
| Weak, [oriented face functions](charts/store.log) | 5,726 | 5,365 | 361 |
| Weak, [marking and nonedge cuts](cells/direct.log) | 361 | 156 | 205 |
| Weak, [deeper marking trees](cells/deep.log) | 205 | 27 | 178 |
| Weak, [mesh-edge cuts](cells/slices.log) | 178 | 12 | 166 |
| Weak, [whole-family moment checks](last.log) | 166 | 6 | **160** |
| Strong, [angles](strong/replay.log) | 62 | 48 | 14 |
| Strong, [higher-degree comparisons](strong/README.md) | 14 | 10 | 4 |
| Strong, [additional angle supports](additional.log) | 4 | 2 | **2** |

Rows are zero-based in the two original input streams. [weak.txt](weak.txt) and [current-strong.txt](current-strong.txt) preserve those indices. The [main audit](last.log) and [current strong corrections](additional.log) record the successive checks. Duplicated discoveries are counted only at their first use. Independent angle-only and earlier spectral tests were redundant on this input and their approximately 30 MB of certificates are omitted.

The second numerical trial mesh was original weak row 11323. A degree-ten comparison now puts its entire weak case strictly above the cutoff. Its [all-contact case](../endgame/README.md) was already excluded. The candidate mesh, row 10157, still needs a proof when the first weak edge belongs to the twelve-edge orbit represented by $(0,5)$ in candidate labels. The [three other first-occupied orbit cases](candidate/README.md) have passed strict rational comparisons. They are partial results on a single mesh and do not subtract three rows.

## Replay

Both archives extract to a directory named `Thomson22`. Use separate empty directories. The direct archive includes every post-census witness. The compact one regenerates the first two large numerical witness streams and submits them to the same exact checkers. This trades more time and hardware dependence for a saving of 49,740,744 bytes of stored witness data. The [regeneration test](regenerate.log) reproduced both large files byte for byte in 8 minutes 38 seconds and 8 minutes 47 seconds, respectively, including table generation and acceptance. The three forests also admit [lossless packing](cells/packing.log) from 14,183,344 to 9,823,076 bytes. The compact replay restores the original digests before verifying them. The direct archive is preferable when comparing machines.

The tests used the existing Python environment and C++ toolchain in the dedicated Worldstream project under `/home/lukas/thomson22_route`. From the extracted root on Worldstream run

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
JOBS=6 bash next/check_all.sh --checkpoint
```

Omit `--checkpoint` for the whole calculation, including graph generation. The checkpoint option assumes the two input lists have exhaustive coverage. It checks their digests, verifies the later inequalities and compares the residual lists byte for byte. Predicted margins from optimizers do not enter the proof. A successful replay with nonempty lists does not establish optimality.

## The day target

[The measured costs and proposed search](DAY.md) distinguish search, verification and the remaining mathematical gap. The [machine-readable schedule](plan.tsv) gives one test for every unresolved weak row. The [driver](day.py) controls the time spent on new proposals and independently checks the accepted exports. Run it without `--run` to print the projected cost.

There is room to test the current queue within a day on the full server. A single projected solve can miss the threshold even after convergence. The decisive question is how often a much more expensive second test or a large tree will be needed. No one-day completion claim follows from these timings.

## Verification and running searches

The [main post-census replay](checkpoint160.log) took 6 minutes 19 seconds with six workers on Worldstream and left 160 weak and four strong rows. The [additional replay](additional.log) took 13 seconds, certifying rows 0 and 10 with lower bounds above 185.2915064056 and 185.2877841199, respectively. Both replay paths are included in the wrapper. These are elapsed times for checking the saved post-census reductions. They exclude the earlier census, witness discovery and the ongoing experiment. The [original computation](../verification/README.md) was verified in stages. The entire chain has not been run as one uninterrupted computation.

At the time of this snapshot the separate [six-hour experiment](sweep.sh) was running in `/home/lukas/thomson22_route/sweep160` on Worldstream. Its input has the same 160-row digest as this release. It uses ten low-priority workers on 159 ordinary rows and checks the independently computed first-orbit file if available. The [plan](plan.log) estimates 4.09 hours for initial attempts on ten fully available workers with the degree-twelve trial running separately. That estimate covers only the first pass. The [time limit](DAY.md) is followed by independent acceptance checks. A file named `results/status` records the run state. The remaining stream in `results/remaining.g6` is meaningful after `CHECKED` appears. The ongoing computation is separate from the verified counts above.

The only remaining strong rows are 2 and 11, corresponding to original weak IDs 264 and 455. The stronger attempts on these two rows and the reference-orbit trial have their own logs on the server. No numerical status counts as an exclusion. The reference trial required a restart from iteration 26 after a numerical pivot failure at 28. The scaled solver passed that step. The [acceptance test](candidate/check.py) is unchanged.

The follow-up [collection step](DAY.md#combining-certificates-after-the-live-run) rechecks new witnesses in a separate directory and preserves the published inputs. An extension is useful only after its own successful verification. In particular `CHECKED` means the residual streams were computed successfully, irrespective of how many rows remain.
