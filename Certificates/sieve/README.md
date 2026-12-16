# The case of 60 contacts

This branch is only for $G=T$. It is disjoint from the [weak-edge branch](../families/README.md) as a statement about a realization. The underlying graph6 strings can occur in both lists. The matching reference graph has its own checked inequality and is removed before the input to this stage.

## Intervals and bound

For an edge use $[.475,.795]$. A nonedge with no common neighbors has interval $[-1,.115]$. With $c\ge1$ use
$$
 \left[\frac{2c(.475)^2}{1+(c-1)(.795)}-1,\ 
 \begin{cases}.435&c=1,\\.47&c\ge2.\end{cases}\right]
$$
Cauchy–Schwarz proves the left endpoint by summing common neighbors. The [marked bounds](../structure/README.md) give the first two upper bounds. The last follows from planarity at $.47$ and maximality of the 60-edge graph.

For every matrix of real factors $F_\ell$ put $Z_\ell=F_\ell^T F_\ell$. The spherical harmonic addition formula makes $[P_\ell(t_{ij})]$ positive semidefinite. Taking its inner product with $Z_\ell$ gives, for unordered pairs,
$$
 E\ge-\sum_{\ell=1}^7\operatorname{tr}Z_\ell+
 \sum_{i<j}\min_{r\in I_{ij}}
 \left[\frac1r-2\sum_{\ell=1}^7(Z_\ell)_{ij}P_\ell(1-r^2/2)\right].
$$
Here $I$ denotes the **chord** interval corresponding to the specified product interval. The row counts of the factors are $12,5,5,3,3,4,4$, with signed 16-bit integers scaled by $2^{-15}$.

## How a leaf is verified

[table.py](table.py) rounds each chord interval outward using integer square roots and splits it into 32 equal segments. Multiply the expression in brackets by $r$. Both numerator and denominator have Bernstein representations of degree 15 and the denominator coefficients are positive. Their ratio is a convex combination of the coefficient ratios. On each row precompute the 8 component ratios, for $1$ and the seven polynomials $-2rP_\ell$, rounded down in units $2^{-26}$. A negative coefficient on a Legendre component incurs an extra loss of its absolute value in those units.

In [kernel.cpp](kernel.cpp) the operation `check_bound` forms the Gram matrices exactly. The components are bounded in magnitude by $2^{28}$, and the sum of absolute scaled multipliers including $2^{30}$ is checked below $2^{34}$. Hence each dot product fits signed 64 bits. The trace and minima are accumulated in signed 128 bits at scale $2^{56}$, rounded down to units of $2^{-42}$ and tested strictly above $185.28753615$. Proposals come from floating-point L-BFGS. Their convergence and reported values have no role in the test. This adapts the independent N16 and N18 labelled comparison.

## Subdivision and coverage

[tree.py](tree.py) uses a contiguous nonempty range of segments per pair. Its two children cover the parent, including the shared boundary. A graph is discarded only if the root is verified or **both** children pass recursively. A node limit or failed numerical solve retains the entire graph, even if some parts were verified.

| Run | Input | Strict exclusions | Left |
|---|---:|---:|---:|
| [Single inequality](strong.log) | 21,575 | 20,742 | 833 |
| [New factors and up to 11 nodes](trees.log) | 833 | 734 | 99 |
| [Up to 181 nodes](deeper.log) | 99 | 36 | 63 |

The last two successful sets require 789 and 1,065 verified leaves respectively. [strong.g6](strong.g6) contains the final 63 records in input order. They are graph boxes, not 63 stationary configurations. In particular a separate numerical competitor has the graph numbered 47, counting from zero. The [diagnostic script](../finish/remaining.py) checks for graph isomorphism by propagating oriented faces. No information about that trial is used to delete a case.

Run `bash replay.sh`, `bash trees.sh` and `bash deeper.sh` in this directory after the full-contact input has been built. All inputs to successful inequalities are reconstructed, so numerical library or platform differences can change the surviving list. A different list must itself be carried forward.

The [next comparison](../endgame/README.md) removes one of the 63, including the entire all-contact graph of the second numerical trial.
