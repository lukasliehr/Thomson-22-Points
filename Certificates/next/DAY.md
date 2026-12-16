# Timing model at the earlier checkpoint

> Historical checkpoint. The [handoff](../README.md) summarizes the complete route and the final exclusions.

This page records the initial proposal strategy. The [four-point update](../third/README.md) contains the latest results and explains the stronger comparisons.

There are two different costs. Searching for a dual certificate can require many floating-point iterations. A checker can read the certificate and verify one inequality. The current checks are comfortably within a day. The current evidence does not establish that all the missing inequalities can be found within a day. The number of cases that need a second or third comparison is the main unknown. See also the [profile measurements](hybrid/PERFORMANCE.md).

## What the pilot actually tested

The host has 32 physical cores and 64 hardware threads. One full day corresponds to 2,764,800 physical core-seconds at full utilization. The machine was shared. Some of the recorded runs had a one-minute load average above 150. A calculation should use measured CPU seconds and a conservative number of available cores, especially for dense matrix factorizations.

* The stationary comparison used roughly 1,700 CPU seconds for proposals on 16,060 rows. The coordinate comparison used about 2,680 CPU seconds on 5,726. Those timings include unsuccessful proposals. The first marking trees used about 3,270 CPU seconds plus an early pilot, and the deeper trees used about 6,020. The first 178 product-cut trials used about 5,020 CPU seconds. These stages are readily replayed from stored data.
* At degree six, [row 6003](hybrid/proofs/6003.xz) closes every weak choice with one 644,440-byte certificate. On row 11323 the degree-six and degree-eight comparisons were insufficient. The degree-ten proposal required about 892 seconds elapsed on one worker. The [exact witness](hybrid/proofs/11323.xz) occupies 1,508,936 bytes. Both rational rechecks together took about 25 seconds on one worker.
* [A twofold-symmetric row, 15604](hybrid/pilot15604.log), took 280 seconds for degree six with the `thin` feature set and 8,155 shared columns. Its best numerical value was 185.27587864. [An asymmetric row, 14088](hybrid/pilot14088.log), took about 512 seconds for degree six with ten selected roots and about 9,500 shared columns. Its best numerical value was 185.27141574. **Both misses leave a genuine proof obligation.** A separate edge-product tree on row 14088 gave a much better result in about 53 CPU seconds. Its successful 179-node search is an example of a case worth switching to a different comparison.
* On the strong branch the uncompressed degree-four system may already have 23,614 shared columns. The [strong driver](strong/search/README.md) implements angular supports, optional directed force terms and packed factorization. The [projection experiments](projection/README.md) reduce the matrix dimensions on asymmetric meshes further, but lose important information.

On [row 1556](hybrid/pilot1556.log), the first degree-six solve using `thin` converged about .00080 below the cutoff. The `focus` profile retains more information at degree-four and degree-seven vertices. It raised the verified lower bound to 185.28835173 in a second solve of about 341 seconds plus packing and acceptance. On [row 6676](hybrid/pilot6676.log) the degree-six `blend` profile was insufficient. Raising the degree to eight with the same profile gave a verified lower bound above 185.29017674. Both successful profiles are now used for the initial queue.

## Why selected roots are mathematically legitimate

At a root $i$ and order $k$, the exact Gram block has features $\zeta_i(j)^k T_p(x_{ij})$ with the normalized interval variable $x_{ij}$. Dropping any rows and their matching columns preserves positivity. Different roots can use different subsets. Dropping every feature at a particular root also preserves the comparison. The supported exponents of the opposite variable in the tangent kernel are at most $k$. At opposite exponent $z$, with feature caps $d_1,d_2$ on the two endpoint columns, the remaining exponents are bounded by $d_1-z,d_2-z$. This follows by the two-step recurrence for the real part of the angular power. Consequently the set of mixed moments that has to appear in the global matrix can be counted before constructing the solver. [columns.py](hybrid/columns.py) takes the union over retained root and endpoint choices, including permutations of a triple's axes.

The expensive comparison thus admits a menu of exact tests. All 231 pair bounds, the geometric faces, conditional weak indicators, ordinary triple tests and Legendre blocks are kept. Most of the time saving comes from the choice of which endpoint features share mixed moments. The row selection affects only the strength of the certificate one might find.

## A bounded experiment

From the `Certificates` directory on Worldstream, after replaying the supplied proof, the following commands print a cost plan, test a limited part of the weak stream, or run the larger search. Use a fresh output directory for a different input stream.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
python3 -B next/day.py --tsv estimate.tsv
python3 -B next/day.py --run --weak-only --take 4 --jobs 2 --hours 1 --out trial-four
python3 -B next/day.py --run --jobs 10 --hours 20 --out trial-day
```

[day.py](day.py) uses one BLAS thread per weak job. It sets an address-space limit of 6,400 MiB per weak child by default. A separate sequential strong worker asks its solver to respect a 14 GiB working-memory estimate. These leave space for the system on a free 125 GiB host. Reduce `--jobs` on a shared host. The clock stops new proposal attempts at the requested horizon, terminates a still-running attempt in its own process group and performs a separate replay of the saved results. Building, final checks and cleanup can extend beyond the search horizon. The default horizon reserves four hours in a nominal day for that work and prior verification. It is not a hard bound on the entire calculation.

[The strong update](additional.log) leaves just 2 and 11 to search. The weak queue reads the [current original IDs](weak.txt). The reference mesh uses a separate one-thread degree-twelve solve on the one outstanding orbit. To reuse an independent search, pass `--case1 /path/to/case1.xz`. A missing or failed input leaves 10157 in the output. The [reference acceptance test](reference.py) verifies the mesh isomorphism and all four comparisons. Allow an extra 7 GiB of physical memory for this worker. In the live workspace the case-1 job writes to `/home/lukas/thomson22_route/next/candidate/product/next/candidate/case1.xz`. Use that path with `--case1` to avoid starting a second copy.

For symmetry groups of order at least three, first try degree eight with `blend` if its estimate is at most 14,000 shared columns. For the other meshes use the largest set of roots fitting 12,500 shared columns in degree six with `focus`, giving preference to degree-four and degree-seven vertices. The second pass adds angular information. The third uses degree eight or ten subject to the feature and memory limits. The strong worker uses the remaining original all-contact IDs. The driver deliberately leaves the supplied proof untouched. The files `trial-day/remaining.g6` and `trial-day/strong.g6` describe what still needs proof after replay. An interrupted or missing certificate cannot discard a row. A pilot with `--take` covers only that subset.

For scheduling, use the [per-row plan](plan.tsv). The time model for a first ordinary weak attempt is
$$
 \left\lceil 55(1+(n/5000)^3)+170/|\operatorname{Aut}(T)|+55\right\rceil
$$
CPU seconds for $n$ estimated shared columns at degree six. At degree eight replace 170 by 560 to allow extra local block work. This is a rough extrapolation of factorization cost plus local assembly. It assumes sufficient memory bandwidth. For the separate degree-twelve solve the plan allows 3,600 CPU seconds, an order-of-magnitude estimate based on initial steps. With the optional external input its cost is already incurred outside the queue. [The schedule](plan.log) estimates elapsed time for ten fully supplied workers and the separate reference job. The other passes, the strong worker, final verification, contention and the possibility that no tested profile succeeds are outside that forecast.

## Where to invest the remaining work

1. **Treat the reference as one problem.** The current three strict tests leave only the orbit with representative $(0,5)$. The ongoing degree-twelve trial uses all rooted blocks. A failure of this averaged test warrants fixing one actual weak edge in that orbit and using its stabilizer. All other edges remain free subject to their incidences. This strengthening removes the dilution from averaging over twelve possible positions. It is more expensive, so use selected angular columns and keep every root at the two endpoints and the two opposite corners.
2. **Use marked product intervals on the cheap cases.** Where an existing search has nearly completed a shallow tree, extend it before a large degree increase. Both endpoints of each interval cut must be covered, and the weak flag is automatically forbidden in any child whose lower product exceeds $.475$. The Lagrange multipliers from the parent make good numerical initial data.
3. **Target the defects on asymmetric meshes.** On the 178-record checkpoint 134 meshes have at least one degree-four vertex. Its four spokes must be strong, every other particle is a nonneighbor of that vertex, and the four spherical sectors sum to $2\pi$. Keep the full angular rows there and at degree-seven vertices. Add the most violated omitted directions as needed. The projection pilot shows that aggregation by adjacency alone loses too much on hard rows.
4. **Escalate only after checking the exact residual.** If the degree-six and degree-eight values remain below $U$ after a solve which is close to convergence, spending additional time polishing such a proposal is unlikely to prove the claim. Use a tighter moment relaxation or an actual geometric cut. Before declaring completion, merge only verified new certificates, repeat every branch and list comparison, and require no unresolved records in either branch.

## The live first-pass experiment

The launch from this snapshot uses `--weak-only --passes 1 --hours 6 --jobs 10`, at lowered scheduling priority, with the separate reference job supplied through `--case1`. Its working directory is `/home/lukas/thomson22_route/sweep160` on Worldstream. The shell entry point is [sweep.sh](sweep.sh). The 160-row input is immutable. The run log, per-row numerical logs and newly checked witnesses are written to `results/run.log`, `results/logs/` and `results/weak/`. A failed attempt can leave temporary files but cannot contribute an exclusion. The following commands inspect progress.

```bash
ssh worldstream 'cd ~/thomson22_route/sweep160; cat results/status; tail -12 results/run.log; find results/weak -maxdepth 1 -name "*.xz" | wc -l'
ssh worldstream 'cd ~/thomson22_route/next/candidate; cat stable12.status; tail -2 stable12.log'
```

The [three-row driver test](day-test.log) used existing certificates on 6003 and 11323 and deliberately supplied no case-1 certificate. It rechecked the first two and correctly retained 10157. The test used the earlier uncompressed factors. The latest rounded versions are verified in the final post-census replay.

## Combining certificates after the live run

The four strong rows at the main checkpoint had independent searches in `next/strong` on Worldstream. The three angle refit jobs for 0, 2 and 11 put checked files in a `verified` subdirectory of `replay/refit0`, `replay/refit2` and `replay/refit11`. The higher-order row-10 trial starts in `high/legr10`. The C++ optimization runs do not qualify as certificates. The extension builder reopens proposed strong factors with the independent checker before copying them. The current snapshot already includes 0 and 10 in an additional pass. The later collection rechecks them from the common four-row input.

After the weak run reaches `CHECKED`, [after-sweep.sh](after-sweep.sh) performs a second collection step. It uses [extra.py](extra.py) to combine newly accepted strong rows, whole-family weak rows and, only if available and verified, the remaining reference orbit. Each count starts from the published snapshot. It writes the following artifacts below `/home/lukas/thomson22_route/sweep160` on Worldstream.

| File | Meaning |
|---|---|
| `collect.status` | `WAITING`, `CHECKING`, `CHECKED`, or a failure code |
| `collect.log` | Acceptance tests and residual digests |
| `extension/weak.txt` and `extension/strong.txt` | Original row numbers after the additional tests |
| `extension-checked.tar.xz` and `extension.sha256` | Extra witnesses, replay script and checksum after successful collection |

This is a checkpoint. Only proofs actually available when collection begins can enter it. If a separate search is still running then, a later collection in a fresh directory can include its results. An extension operates on the original 160 weak and four strong rows. It never rewrites those lists. To verify a completed extension with the supplied release, extract both archives into the same empty directory, rerun the snapshot proof, then run

```bash
cd Thomson22
python3 -B next/extra.py next/extension
```

Even a completely successful extension replay proves the global result only if its two residual lists are empty and the earlier coverage and proof steps have all been established.
