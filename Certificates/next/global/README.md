# Adding a stationary inequality to the labelled comparison

This pass takes the ordered 16,060 nonempty-weak families in [weak-open.g6](../../families/weak-open.g6). The [checked output](stored.log) excludes 10,334 of them with one comparison per mesh. It leaves 5,726 in [rest.g6](rest.g6). The row numbers in [indices.txt](indices.txt) are zero-based in the input, a convention retained in the later weak passes.

For a putative global minimizer write $U=185.28753615$, $t_{ij}=x_i\cdot x_j$, $f(t)=(2-2t)^{-1/2}$. The [reusable triple inequality](../../spectral/README.md) gives
$$E-U\ge B+\sum_{i<j}p_{ij}(t_{ij}).$$
The polynomial depends on adjacency, the two completed degrees and the common-neighbor count. [poly.py](poly.py) calls the earlier verifier with $1/\eta=1$, adds back the quadratic it had removed for its rank test and undoes the grid substitution. The replay recomputes all four errors in the triple inequality. The degrees of these pair polynomials are at most nine.

Use the [family comparison](../../families/README.md) with $f$ replaced everywhere by $f+3p_{ij}$ and $3B$ added to the constant. Indeed
$$
 E+3(E-U)\ \ge\ 3B-\sum_{k=1}^7\operatorname{tr}Z_k+
 \sum_{i<j}\left(f(t_{ij})+3p_{ij}(t_{ij})-2\sum_k (Z_k)_{ij}P_k(t_{ij})\right).
$$
Here $Z_k=F_k^T F_k$ and the Legendre matrices are positive semidefinite. The same cancellation of directed prices, lost-common-neighbor prices and degree penalties applies. A strict lower bound above $U$ is impossible for $E\le U$. The multiplier three was chosen by numerical trials and is fixed throughout the checker.

## Arithmetic

Use the positive chord variable $r=\sqrt{2-2t}$. The functions on a pair become polynomials divided by $r$. In particular the new numerator is $r p_{ij}(1-r^2/2)$, of degree at most 19. [exact.py](exact.py) rounds each chord interval outward to multiples of $10^{-9}$, splits it into 32 equal parts and uses degree 19 for both numerator and denominator. Ratios of corresponding Bernstein coefficients bound the function by convexity, since all denominator coefficients are positive. Take each row of ratios **together** before minimizing. Legendre and Coulomb ratios are floored in units of $2^{-26}$, with one unit charged per negative Legendre multiplier. The polynomial ratios and constant are floored in units of $2^{-40}$ and have positive multiplier three.

[stored.py](stored.py) checks the source, recomputes the Gram factors and requires a strict integer comparison in [proof.cpp](proof.cpp) on every record outside the output. The file [witness.xz](witness.xz) contains the factors and prices in that order. Factors are signed 16-bit integers scaled by $2^{-15}$ and prices are signed 32-bit integers scaled by $2^{-30}$. The raw dot product uses the checked absolute coefficient sum below $2^{34}$ and table bound $2^{28}$, hence stays below $2^{62}$. The polynomial contribution, shifts, prices and outer totals use signed 128-bit arithmetic. The last positive lower bound is rounded down in units $2^{-42}$. A missing, extra or failing witness aborts verification.

Run `bash next/global/replay.sh` from the `Certificates` directory. The resulting univariate tables also serve the next pass.

## A common lower bound for the unsolved cases

The small [additional stream](lower.xz) covers all 178 records left after both marking forests. It covers the all-strong case on those very same meshes as well. The [verifier](lower.py) checks that the current all-strong residual is a subset. This extra result can be read independently of the subsequent product cuts and high-degree weak comparisons.

Replace 3 by a nonnegative integer $w$ in the inequality above. Require the price on the lower bound of two weak endpoints to be **zero**. The all-strong assignment now satisfies the comparison too. If the returned integer is $y$, then
$$
 E\ge \frac{2^{-42}y+wU}{1+w}.
$$
Every other mesh is already excluded at energy $U$ or covered by the [candidate theorem](../../candidate/README.md). The certified candidate energy is higher than this common floor. It follows for the unrestricted minimum on the sphere that
$$
 E_{22} >185.2352723384 .
$$
The [least rational bound](lower.log) occurred on the reference completion, with $w=12$. This inequality depends on completion coverage and the previous mesh comparisons. The small stream alone proves only the corresponding restricted statement.
