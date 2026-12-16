# Size of the reduced Newton system

The numerical search factors a dense matrix on shared moment variables.
Each pair orbit contributes at most $\max(D,10)$ columns. The weak
flags and restricted face coordinates contribute five per eligible edge
orbit and at most seven per eligible position in a face representative.
For a root with two selected endpoints, let $X,Y$ be the allowed maxima
of angular order plus radial degree at the endpoints. Write $z$ for the
degree on the opposite pair in a monomial of its angular kernel.
The other two degrees are at most $X-z$ and $Y-z$ respectively. This
follows by induction from the recurrence for $Q_k$. Take the union of
these mixed Chebyshev indices after transporting each triple back to its
representative. The optional angle constraints can use every mixed index
of a face. Counting their support before coefficient cancellation gives
the upper bounds in `columns.py`.

## Asymmetric pilot

Of the 178 rows in `next/cells/weak.txt` at the time of this test, 120
had trivial automorphism group. These are counts of possible shared
columns. The last three rows select root representatives in order of
decreasing $|2D_i-11|$, then increasing label. Here $D_i$ is the completed
degree at vertex $i$.

| Degree | Endpoint profile | Roots | Minimum | Median | Maximum |
|---:|---|---:|---:|---:|---:|
| 4 | full | 22 | 23,242 | 23,394 | 23,470 |
| 6 | full | 22 | 55,582 | 55,734 | 55,810 |
| 6 | spokes | 22 | 7,662 | 7,764 | 7,830 |
| 6 | thin | 22 | 15,096 | 15,220 | 15,291 |
| 6 | thin | 16 | 12,337 | 12,640 | 12,933 |
| 6 | near | 6 | 11,380 | 12,545 | 13,714 |
| 6 | blend | 8 | 13,000 | 13,936 | 15,315 |

Run `python3 -B size.py 22` in this directory and vary the root count
for the different profiles. Use `python3 -B columns.py 257 6003 11323`
for row-specific estimates including symmetry.

The [single-thread pilot on row 257](pilot257.log) used `6:thin@16`.
The actual shared dimension was 12,653. Setup and two iterations took
33.045 s in total, with a peak of 2,239,736 KiB, on the shared
Worldstream host. Releasing the previous Newton factor before assembly
reduced the observed peak from 3,621,196 KiB. Timings depend on contention.
A smaller system usually gives a weaker bound. These timings measure the
cost of one attempted solve and give no guarantee of exclusion.

For the pilot, the asymmetric shared dimensions were counted independently
from the actual model and then compared with the column estimates.
The degree-six solve on the 20-element symmetry group of row 11323 had
3,326 shared columns, whereas `6:blend` had 1,708. The smaller basis
reduced runtime from about 27 s to 9 s. The respective **numerical**
proposals were about $185.25848$ and $185.24983$, both too low.
A degree-eight full proposal also fell short there by about $.00866$.
This was the reason for the degree-ten comparison. In contrast, the
six-element group on row 6003 permitted a successful degree-six
comparison with 10,422 shared columns.

For a reproducible timing comparison, keep the same machine and BLAS
thread limit, then record separate values for matrix assembly, dense
factorization, and the predictor and corrector steps in `pilot.py`.
The two-iteration measurement cannot predict the final iteration count
or the number of degree levels needed for a new row.

A longer trial of the restricted `6:thin@16` basis on row 257 ended
without exclusion. The numerical proposal reached about $185.26277$,
below the cutoff. The pilot demonstrates that a shared dimension below
14,000 is feasible on an asymmetric mesh. It does not show that such a
basis suffices on every row.
