# Discovery and the degree-twelve test

The [separate four-orbit replay](../../../third/reference/README.md) completed this test. The notes below describe its setup.

The [main checker](../check.py) is independent of these search programs.
Use the C++17 compiler and Python environment on Worldstream with NumPy,
SciPy and gmpy2. This example starts a fresh proposal search for case 4 at
degree six and finishes by checking its newly generated factors. Run from
the project root, with the last argument naming a scratch directory.

```sh
bash next/candidate/search/run.sh 4 6 /path/to/scratch
```

The corresponding inputs for the open case are `1 12`. The output is a
new candidate certificate. Only passing the final arithmetic test proves
exclusion. The numerical script can produce different factors on different
machines. Its status and convergence estimates alone imply no theorem.
To resume a search in the same directory with the same case and degree,
set `RESUME=1` before rerunning. The script checkpoints the iterates after
every second completed step.

The solver builds the moment matrices in affine coordinates, identifies
columns shared by the rooted and zonal blocks and eliminates the remaining
variables in independent local blocks. It uses a Nesterov–Todd
predictor-corrector iteration. After the solve, a few Newton corrections
reduce the residual on polynomial coefficients, then a Gram factorization
and orthogonal triangularization produce dyadic factors. The linear
algebra kernels in `core.py`, `nt.cpp`, `jac.cpp` and `polish.py` are
adapted from the N18 bridge search and its N15/N16 campaign code. The
conditional face and orbit coordinates are specific to this reduction.

The [managed driver](managed.sh) records the original invocation in the existing
Worldstream search workspace, which has its historical solver module paths.
The portable command above compiles its own local copies. The managed run
uses one thread, caps virtual memory at 22,500,000 KiB and writes
`weak12.log`, `weak12.status`, and periodic `weak12.snapshot.npz` files.
It invokes the same exact checker on `product/next/candidate/case1.xz`
after packing. An exit at the strict bound test is recorded as `OPEN`.
Only `PROVED` designates a passed certificate.

## Open orbit and computation sizes

The all-orbit relaxation at degree ten, imposing at least one weak edge,
gave a numerical lower proposal near $185.28070$. Adding an approximate
angle-sum constraint moved this to about $185.28083$. Even restricting
weak edges to the first orbit gave a numerical value near $185.28550$.
These three solver diagnostics are below the required cutoff and exclude
no case. They motivate the degree-twelve trial, which permits all later
orbits but requires a weak edge in the first.

The degree-twelve setup has 36,561 affine moment variables and 873
positive matrix blocks, with 15,623 variables in the global linear
system. A separate dry run checked that the search and exact verifier
use the same matrix orders. The first checkpoint was written after two
iterations. Once a passing case-1 certificate is available, place the
verified `case1.xz` alongside the others and run all four checks with

```sh
python3 -B next/candidate/check.py 1 2 3 4
```

In the live Worldstream workspace this run was resumed from the step-ten
checkpoint under the prefix `resumed12`. The two step-eleven reports
agreed. Read `stable12.status`, `stable12.log` and, on completion,
`stable12.verify.log` there. The proposed certificate goes to
`product/next/candidate/case1.xz`. It must be checked before being
included in any later release.

The original degree-twelve solve lost a Cholesky pivot at iteration 28
and had no usable export. The current `stable12` search starts at the
saved iteration 26. With `STABILIZE=1`, [core.py](core.py) scales the
local matrices by their diagonals and forms the Schur correction as a
Gram product after a triangular solve. It also retries failed Cholesky
factorizations with a small diagonal shift in the scaled coordinates.
The shifts affect only the proposal, so a successful exact check
still uses the original unshifted moment inequalities. Use
`STABILIZE=1 RESUME=1` with [run.sh](run.sh) in a scratch directory
containing a compatible `search.snapshot.npz` to resume the portable
version after a similar numerical failure.
