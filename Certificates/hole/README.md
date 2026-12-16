# A covering certificate with an uncharged pole

Every stationary tuple of 22 charges with $E\le U=185.287536150$ and all distinct products at most $b=.795$ satisfies
$$
 \min_{p\in S^2}\max_i p\cdot x_i > h=.817.
$$
This is a nontrivial restriction on every empty spherical cap. Run `bash hole/check.sh` from the `Certificates` directory. [The certificate](p817.json) was found using a modification of the one-marked-vertex calculation. [The exact verifier](check_degree.py) gives a strict energy lower bound above $185.2887219475$ if the inequality fails. The solver is unnecessary for verification.

## Why this auxiliary point works

Suppose all $u_i=p\cdot x_i$ are in $[-1,h]$. Add $p$ as a 23rd label **with charge zero**. There is no assumed force equation at $p$ and it contributes zero to all 22 physical force sums. The same positive kernel identities still hold on these 23 unit vectors. There are exactly 231 triples containing $p$ and 1,540 others.

Here is the algebra matching the file. The indexing is inherited from the earlier degree calculation. The class with index 0 is empty, the real labels have index 1 and the pole has index 2. Only slots 2 and 3 of the four triple constants are used. All Gram matrices are factored, with factors and scalar coefficients supplied in units of $2^{-48}$.

Write $\zeta_i(j)$ for the complex coordinate of the orthogonal projection of $x_j$ in the unit tangent frame at $x_i$, using $x_{23}=p$. For each angular order $k$, use the nonnegative squared form with Gram matrix $F_k$ on
$$
 S_{ik}=\sum_{j\ne i}\zeta_i(j)^k\phi_{ij,k}(t_{ij}).
$$
The first bank in the file is for a pole root and the second for an ordinary root. At order $k$ use the Chebyshev basis with $\#\text{bank}-k$ terms at $z(t)=(2t+1-b)/(1+b)$, starting with 1. Fill remaining slots by initial terms of this basis multiplied by the indicator that the endpoint is the pole, zero at a pole root. Diagonals have factor $(1-t^2)^k$. Two endpoints with products $u,v$ at a root and mutual product $w$ give cross factor $2Q_k$, where $Q_0=1$, $Q_1=w-uv$ and
$$
 Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
$$
This follows by taking real parts of complex powers. Also subtract the pair terms
$$
 Z_{ij}(t)=\sum_\ell \left[M^\ell_{ij}P_\ell(t)+(M^\ell_{ii}+M^\ell_{jj})/44\right]
$$
with the supplied positive matrices on classes pulled back to the labels. Their sum over unordered pairs is half a nonnegative addition-formula sum, since each label occurs in 22 pairs.

At every real root subtract its tangent force dotted with the sum of the tangent projections weighted by the polynomials `s` on ordinary endpoints and `w` on the uncharged endpoint. This subtracts zero. The diagonal contribution gives the corrected radial potential $f(t)[1-(1+t)s(z(t))]$ on ordinary pairs. Cross contributions are $(w-uv)\lambda(z(u)) f'(v)$ **only when the force endpoint at product $v$ is a real charge**. This rule removes all pole-root force terms as well.

## Triple accounting and error

Distribute each ordinary pair's radial potential, the rooted diagonal terms, and $-Z_{ij}$ equally among the 20 entirely ordinary triples containing that pair. For a pole pair share its rooted diagonals and $-Z_{ij}$ over its 21 triples. The extra polynomial `h` in the file, with zero constant Chebyshev coefficient, shifts a share of each ordinary pair away from its 20 ordinary triples to its unique triple with the pole. Every distinct-endpoint cross term belongs to one triple. Thus the sum of the two kinds of tested residuals is a lower bound for $E$.

The verifier first proves the radial error estimates by univariate Bernstein tests in the positive chord. The inverse-cube error is charged with $|w-uv|\le1$ and the coefficient bound on $\lambda$. A pole product may exceed $b$. For that interval use $|T_j(z)|\le T_j(\max(1,z(h)))$ by the hyperbolic cosine formula. Simply bounding each by 1 would not be justified.

Tensor Bernstein tests check both triple inequalities on closed boxes with $1+2uvw-u^2-v^2-w^2\ge0$, using integer lower coefficients for the slack and upper coefficients for the determinant. The [log](check817.log) records zero further loss at both types. The exact conclusion $231 C_2+1540 C_3>U$ rules out the pole. The minimum over directions is attained by compactness.

The [completion lemma](../maps/GEOMETRY.md) transfers this to a lower bound on every completed face's plane height.
