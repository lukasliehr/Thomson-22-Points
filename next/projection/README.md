# Smaller linear systems for proposals on asymmetric meshes

This is an experimental solver. Its contribution to the count of verified meshes is zero. It tests a possible route past the size of the full labelled degree-six moment system. The [conditional solver](../hybrid/README.md) provides the full forms and the independent checker.

Let $B_i(y)$ denote one full positive matrix at a root. For any rectangular real $Q_i$ the smaller constraint $Q_iB_i(y)Q_i^T\succeq 0$ is valid. An arbitrary positive dual multiplier $Z_i$ in that problem lifts to the positive multiplier $Q_i^TZ_iQ_i$ in the full problem. [small.py](small.py) explicitly performs this lift via the transpose of the symmetric-vectorization map. The initial rows of $Q_i$ group feature columns by radial order and by whether their other endpoint is adjacent. The optional `GROUP=cn` further groups nonedges by common-neighbor counts. [pursue.py](pursue.py) tries adding negative eigendirections of the current unprojected moment matrices.

Restricting to linear combinations preserves contributions from distant labels. There is a trap in simply forming the Hessian. A single projected matrix entry can depend on thousands of distinct mixed moments. Moving all of them into the dense system would erase the size reduction.

## Eliminating the coupling

Write $H=H_0+R^T C R$ for a Newton matrix. Here $R$ is the derivative of the projected entries and a few other global rows, $C$ is the block diagonal positive metric on these entries, and $H_0$ includes the remaining constraints. In the ordering of shared variables $a$ and local variables $v_j$ for each pair or triple, write $A$ for the shared diagonal block, $B_j$ for the local-to-shared block and $D_j$ for the local diagonal blocks of $H_0$. There is no coupling between distinct local blocks. Put
$$
 G=A-\sum_j B_j^TD_j^{-1}B_j,\qquad
 L=R_a-\sum_j R_jD_j^{-1} B_j,\qquad
 W=C^{-1}+\sum_jR_jD_j^{-1} R_j^T.
$$
After factoring $G$ and $W+L G^{-1}L^T$, the Woodbury identity gives
$$
 y=H_0^{-1}r,\quad z=(W+L G^{-1}L^T)^{-1}Ry,\quad
 x=y-H_0^{-1}R^Tz .
$$
Each triple participates in the projected blocks at at most three roots. Only rows with actual incidence are assembled into its dense products. This computation needs no inverse of a large matrix containing all mixed moments. A random-vector residual test on the first Newton matrix is implemented.

## Pilot and its limits

For row 454 at degree six the full system had 55,734 shared columns. The two remaining factorizations had orders 2,590 and 1,420. The initial random-vector residual was below $10^{-10}$. Sixty proposal steps and construction used about 198 CPU seconds on Worldstream. The resulting bound was too low. On row 6003 the projected degree-six solve without refinement proposed about 185.2454. The full degree-six witness checks above 185.29224. On row 11323 adding eight directions per root over four refits raised the numerical proposal from about 185.2308 to 185.2374. Even at full degree six that case required a stronger relaxation. These tests motivate more selective feature design, and the negative results rule out relying on radial grouping alone. Ill-conditioned final iterations can lose accuracy. The method is deliberately outside the verification path.

To run the proposal experiment under the Worldstream Python environment from this directory, first build the two kernels and link them in a fresh scratch directory.

```bash
bash ../hybrid/build.sh
source_dir="$PWD"
scratch=$(mktemp -d)
ln -s "$PWD/../hybrid/nt.so" "$scratch/nt.so"
ln -s "$PWD/../hybrid/jac.so" "$scratch/jac.so"
cd "$scratch"
export ROW=6003 D=6 TAG=trial OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B "$source_dir/pursue.py"
```

If this produces a usable `trial.pol.npy`, the full labelled conversion and exact acceptance are separate.

```bash
python3 -B "$source_dir/../hybrid/pack.py" trial "$ROW" "$D" 40 0 trial.xz
python3 -B "$source_dir/../hybrid/check.py" trial.xz "$ROW"
```
