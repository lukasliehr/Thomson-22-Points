# Search for a labelled certificate, followed by an independent check

Run from the root of the N22 workspace. The solver needs Python 3, NumPy, SciPy, python-flint, gmpy2, a C++20 compiler and a Linux host. The scripts use one thread by default, compile two small discovery libraries in a temporary directory, and place all other outputs under the specified work directory. There is no dependency on a proprietary solver. The example paths are relative to the project root.

A short reproducible test on row 14 uses its existing one-sided angular supports and rediscovers the other factors.

```bash
python3 -B next/strong/search/run.py 14 --prices next/strong/support-14.json --fit 0 --out trial14
```

For a new search, omit `--prices`. First estimate the dense matrix size, then solve. The default list consists of the records in `next/strong/open.g6` indexed in `endgame/strong.g6`. The commands below process several rows sequentially. SciPy 1.18.1 was used on Worldstream.

```bash
python3 -B next/strong/search/run.py --estimate --out estimate
python3 -B next/strong/search/run.py --degree 4 --zonal 14 --fit 1 --out trials
```

A direct solve uses all degree-four labelled rooted and triple inequalities with Legendre degrees through 14. For each vertex orbit and either sign the solver can also use a nonnegative multiplier on a polynomial bounded by that signed face angle. If the first comparison fails, the default second pass uses the computed triple moments to fit sharper supports separately for the orbits. The degree-four fit is a linear program in 35 variables with tensor Bernstein inequalities on the contact cube. If both the old and new solve have degree at least six, a fit can also use 81 tensor terms through total degree six, with each axis degree at most five. Both the fit and the subsequent numerical solver are proposal methods. The exact test rechecks every polynomial independently.

Set `--fit 0` to skip this second pass or `--fit-order 4` to retain the smaller angular basis. Use `--refit-degree 6` to raise the rooted and triple degree for the second solve, or `--refit-zonal 14` to increase the Legendre degree after a first pass with eight Legendre orders. The `--plain` option omits the angle constraints. For example, row 28 used `--plain --degree 8 --zonal 8`. If a previous solve left the floating-point data for `step0`, use `--seed /absolute/path/to/step0 --fit 0` with that single row to fit fresh supports and do one more solve. Provide the filename prefix without an extension.

The artifacts in the `verified` subdirectory have passed the same strict test used by the main replay. A successful discovery stores either an ordinary labelled `.xz` or a matched pair of angle-support `.json` and labelled `.xz` files. Only a separate Python process, reading the rounded and compressed result, can accept a proposed exclusion. The search prints progress and retains numerical arrays in uniquely named per-trial subdirectories. Redirect standard output and error to a log file to retain the timings. Search returns code 0 for successful checks or estimates, 1 for an unresolved row and 2 for a failed computation. Failure of a search never discards a row.

## Settings for the saved labelled checks

| Rows | Labelled degree | Legendre through | Angle model |
|---|---:|---:|---|
| 28 | 8 | 8 | Ordinary comparison with `--plain` |
| 26, 45 | 4 | 8 | Initial common supports |
| 3, 32, 54 | 4 | 14 | Initial common supports |
| 14, 33 | 4 | 14 | One fit using the degree-four moments |
| 41 | 4 | 14 | One fit from a degree-four solve with Legendre through 8 |
| 53 | 8 | 14 | Degree-six angular supports, noncontact order at most three |

To reproduce an angle-augmented search using its already checked coefficients, supply `--prices next/strong/support-K.json --fit 0` with that single row $K$ and the appropriate degrees. Numerical differences can affect the search, which is why the replay uses the saved factors. In a separate run on row 14 the supplied driver took 91.8 CPU seconds and under 900,000 KiB of peak memory including the fresh arithmetic check. It resulted in the independently verified lower bound $185.289126461435772212$.

## Smaller dense systems

The `--packed` option switches the shared matrix to LAPACK rectangular full packed storage. Native assembly accumulates just the lower triangle in this format. Its diagonal scaling, Cholesky factorization and solves all use the same storage. A separate exact check on row 14 passed with the packed solver after 87 seconds and 576,468 KiB peak memory on Worldstream.

Row 53 passed using `--prices next/strong/support-53.json --degree 8 --zonal 14 --far-order 3 --packed --fit 0`. It needed 1,161 seconds of wall time, 2,440 CPU seconds, and a peak below 3.7 GiB with three threads.

The `--far-order K` option limits the sum of angular order and radial degree to $K$ on noncontacts. This removes terms from the candidate positive squares, leaving the full energy inequalities and exact checker unchanged. At degree eight on row 53, using three for this order gave a shared matrix of dimension 17,060, or 1.084 GiB packed, even with degree-eight sum-of-squares tests on the triples. A useful way to investigate a hard row is to fit on degree four and then increase degree selectively.

```bash
python3 -B next/strong/search/run.py 53 --degree 4 --refit-degree 8 --far-order 3 --packed --threads 3 --out restricted
```

The `--enrich` switch can add a second set of supports fitted at a trial embedding. To export only the validated polynomials, add `--prices-only`. The output can later be supplied via `--prices`.

These commands search for strict bounds. The authoritative list of accepted exports and remaining rows is given in the [replay](../replay.log).

## Resource estimates

The main cost is factoring a dense positive matrix. The `--estimate` option constructs the model, identifies the exact number $n$ of shared moment variables, and stops before the dense allocation. Its matrix uses $8n^2$ bytes. This becomes $4n(n+1)$ bytes when packed. The factorization can overwrite that matrix. The modified elimination code releases the previous factor before assembling the next one and uses 64-bit offsets for very large Schur complements. The `--memory-gib` option defaults to 24 and rejects an estimated peak above this limit. It is an estimate, so leave margin when running multiple processes.

Measured orders and representative costs on Worldstream with its EPYC 9355P under shared load are below. The time column is CPU time per numerical iteration, before the final exact replay. The first three rows used one BLAS thread. Values vary with load and model size.

| Labelled degree | Graph automorphisms | Shared dimension | CPU seconds per step |
|---:|---:|---:|---:|
| 4 | 4 | 5,700–6,500 | 1.6–2.6 |
| 4 | 2 | 11,400–12,200 | 8–12 |
| 6 | 4 | 14,000–14,500 | 17–22 |
| 4 | 1 | 23,614 | about 90 on three threads |
| 6 | 2 | 27,874–28,442 | 120–180 on two threads |

The estimate printed by the driver uses $45(1+(n/5400)^3)$ CPU seconds **per solve**, calibrated to these observations. A typical solve needs 30–55 iterations, then up to four polishing steps. A refit includes another solve. The forecast excludes the linear program, compression and exact replay. Local block assembly can add noticeable work for high-degree models with a heavily reduced shared matrix. A search can still leave the row unresolved. Use `--threads` to request more BLAS workers per solve. For parallel runs, launch independent row commands with separate output paths and budget the peak memory of all jobs.

The optional solver sources under `ref` are adapted from the N15/N16 campaign solver and the Worldstream candidate and endgame experiments. They use block elimination and a Nesterov–Todd predictor-corrector iteration. They are separate from the exact checker.

For a search on rows still unresolved by the bundled proof, verify the union of both sets of witnesses and write its residual stream with

```bash
python3 -B next/strong/verify.py --additional trials/verified --out trials/open.g6
```

The additional directory must contain at most one certificate for each row and only rows still open after the bundled checks. If running the example on a row already proved by the bundled checks, its independent acceptance in `run.py` is the appropriate test.

## Directed force extension

Add `--forces` to incorporate stationary opening forces on the directed contacts. It is compatible with the angle terms and orders through 24 for the Legendre basis. A third file, ending in `.force`, then accompanies the checked witness. The expansion centers are proposed from a constrained numerical embedding and the factorization is checked using the exact [directed-force comparison](../README.md).

## Prepared row 2 input

[prices-2.json](prices-2.json) contains signed angular minorants for row 2. They passed the polynomial checks in the support preparation step. The energy comparison on this graph is still open. To run the corresponding degree-eight search from the `Certificates` directory, use

```bash
python3 -B next/strong/search/run.py 2 --prices next/strong/search/prices-2.json --packed --degree 8 --zonal 14 --threads 6 --fit 0 --far-order 3 --out refit2
```

The measured shared dimension before extra angle supports is 34,370. The packed matrix needs 4.401 GiB, with estimated peak 8.36 GiB for the process. The model forecasts about 11,650 CPU seconds before factoring in the overhead of the local degree-eight moment systems. These are scheduling estimates. Only a passing exported witness eliminates this row.
