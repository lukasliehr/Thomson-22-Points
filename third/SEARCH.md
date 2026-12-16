# Proposing four-point witnesses on Worldstream

> Historical checkpoint. The [handoff](../HANDOFF.md) records the completed searches and nine remaining cases.

[The proof](FOUR.md) uses exact arithmetic. Numerical search choices have no bearing on the verification of a stored witness. The commands below run on Worldstream in a fresh extraction. They compile the two proposal libraries in the output directory. Set `JOBS` for the number of independent one-thread searches.

## Reproducing individual attempts

The following settings target three different verified examples. A changed optimizer, CPU or BLAS may change the result. The driver accepts a proposal only after reopening the rounded factors with [verify4.py](verify4.py).

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
D=4 PROFILE=focus bash third/run4.sh example-basic 5849
D=4 PROFILE=spokes LOCAL=1 REDUCE=1 bash third/run4.sh example-light 15405
D=4 PROFILE=spokes LOCAL=1 REDUCE=1 RIMS=1 GATES=1 RICH=A COMPOUND=2 LEVEL=2 bash third/run4.sh example-split 263
```

As a compact description of the untrusted optimization, `D` is the maximum total degree of the **triples**. The four-label part stays at degree four even when this is raised. `PROFILE` chooses the [retained endpoint features](../next/hybrid/README.md). `spokes` uses only mesh neighbors in the root blocks while still keeping all pair terms, triples and Legendre matrices. It has a much smaller dense Newton matrix.

`LOCAL=1` adds the six conditional angle supports. `RIMS=1` uses the strong rim and weak slope matrices. Use it with `LOCAL=1`. `GATES=1` adds loss-count distributions for nonedges. `COMPOUND=12` tests both the vector and the cross-product Gram matrices, and `COMPOUND=2 RICH=A` replaces the ordinary vector test by both endpoint weights on every axis. Appending `T` to `RICH` includes the symmetric traceless Gram. `LEVEL=1` disintegrates the edge distributions into two states. `LEVEL=2` uses all four states in (6). The default patch list uses every mesh edge orbit and the opposite vertices.

The [ledger](ledger.tsv) gives the settings used for each stored row. A row is described by the **accepted** factors even when several searches succeeded. Some of the smaller witnesses use the separate [conditional angle solver](CONDITIONAL.md) with no four-point blocks. They have zero patches in the ledger. A row can have a different search cost from another with the same settings. In particular shared column count is more informative than block count for forecasting the matrix factorization.

## Eliminating local variables

In the numerical system let $A$ be the derivative of all affine matrices in symmetric vectorization. After removing global rows, partition the remaining rows into local pairs, triples and four-label patches. A moment entering two such blocks stays shared. A moment entering only one local block can nevertheless touch global rows, for example through a vertex angle.

At one local block let $R$ be the global columns of its otherwise private variables. Select columns $R_P$ spanning the range of $R$ by pivoted QR. Write $R_D=R_P Z$. In the substitution
$$
 y_P=\widetilde y_P-Z\widetilde y_D,\qquad y_D=\widetilde y_D,
$$
the dependence of global rows on $\widetilde y_D$ cancels. Local normal equations on those coordinates can then be eliminated before factoring the shared system. This triangular change of variables preserves all feasible physical configurations. [reduce.py](reduce.py) makes the substitution with an estimated rank. The exported dual multipliers still attach to the same original matrices. The verifier expands those matrices from the graph and exact polynomial data, without the numerical QR transform.

For example, on [asymmetric row 15405](logs/15405.log), retaining only the spoke root features gave 7,388 shared columns. Local compression reduced this to 4,940. The one-thread proposal reached a passing candidate in about 96 seconds. Using the [larger root profile](logs/focus15405.log) gave 11,355 columns even after compression and took about 468 seconds before polishing. Both choices found an exclusion. The smaller matrix is preferable when its bound suffices.

## What to measure next

Try the light degree-four calculation first when earlier bounds are close, then the four-state split with the endpoint-weighted matrices on difficult cases. Raise the triple degree or enlarge root sets only after verifying the actual residual. Original row 263 illustrates why this order matters. Degree six in the earlier program missed by about .0455. Degree four with conditional geometry, the weighted four-point matrices and the four-state edge split crossed the cutoff. The numerical fit at level two took about 35 seconds for that threefold-symmetric row. A direct extrapolation from that row to the hardest low-symmetry cases is unreliable.

The ongoing searches and their eventual outputs are distinct from the fixed replay set. An optimizer exit code or a file in a scratch directory never suffices for exclusion.

## Why the four states matter

On original row 263 the following search sequence used triple degree four. These are exploratory values except for the final exact comparison, which is rounded down. The early tests use `focus`. The last three use the smaller `spokes` basis with the endpoint-weighted vector test. The changes between rows are explicit because an improvement after several changes cannot be attributed to just one of them.

| Trial on 263 | Numerical value |
|---|---:|
| [Labelled triples](logs/p263.log) | 185.23132 |
| [Add determinant, sign and scalar four-point moments](logs/b0.log) | 185.23315 |
| [Add vector Gram](logs/b1.log) | 185.24665 |
| [Add cross-product Gram](logs/b12.log) | 185.24931 |
| [Add conditional angles](logs/angle263.log) | 185.25535 |
| [Spokes, endpoint-weighted vector Gram and rim tests](logs/rims263.log) | 185.27557 |
| [Also nonedge path tests and a two-state edge split](logs/shell1.log) | 185.28448 |
| [Change only the last split to four states](logs/shell2.log) | 185.28811 |

The independently accepted lower bound for this last test was $185.2880976902910926$. The split shares the weak mass with the same two faces and determines which high-order one-variable moments can contribute to the energy. Its usefulness is not captured by just shortening the interval on whichever side is weak.

On [row 7965](logs/7965.log) the stronger four-state test used 6,230 shared columns and took 214 seconds through polishing. The difficult [row 10334](logs/10334.log) needed degree six, 9,594 shared columns and about 564 seconds through polishing. The 23-bit export on this row did not pass. Re-exporting the same positive factors with 31 fractional bits passed after all losses.

## Active comparison and independent collection

The older six-hour run, the current low-priority four-point run, and the 69-mesh stronger trial use separate output directories. The latter runs at most three hours of proposal search with six one-thread workers, followed by arithmetic verification. They share inputs, so counts from different runs cannot be added.

The [combination checker](combine.py) starts with the published weak and strong lists. It separately verifies any new labelled or four-point proofs and removes their union from those lists. It also checks a strong witness against the correct input row and does not infer a strong result from a weak exclusion. The [collection script](finish.sh) waits for the bounded searches and writes a separate archive. Only its final checked lists are meaningful. A blank proposal, timeout or numerical failure cannot exclude a graph.

The active Worldstream project is `/home/lukas/thomson22_route`. The new status files are `third/union.status` and `third/union.log` below that directory. The follow-up archive is `third/followup.tar.xz` when collection has reached `CHECKED`. From the extracted root with that archive overlaid, recheck with

```bash
python3 -B third/combine.py third/followup
```

The overlay contains additions to this specific snapshot. Do not mix residuals from different snapshots. The collection is a timed computation, with no assurance that any particular unresolved row will pass.
