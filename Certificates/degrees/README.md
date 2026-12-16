# Exact degree and count reduction for 22 points

Assume 22 distinct unit vectors in three dimensions, with unordered Coulomb energy at most $U=185.287536150$, all off-diagonal products at most $b=0.795$, and vanishing tangential forces. For $t_{ij}=x_i\cdot x_j$, define a contact by $t_{ij}\ge a$. At a global minimizer stationarity follows by differentiation. The energy ceiling and product cap require separate proofs.

**Every threshold from 0.45 through 0.48 gives degrees 4 through 7.** At either 0.47 or 0.475, each degree-seven vertex belongs to at least six triangles. The witnesses also force $H=T-2m+80\le0$ at 0.47, 0.475 and 0.48, where $m,T$ count graph edges and triangles. These conclusions use no drawing assumption.

Now suppose the short-arc contact drawing at the chosen threshold, 0.47 or 0.475, has no crossings. The graph is connected, every face is triangular or quadrilateral, and $54\le m\le60$. A degree-seven vertex meets at most one quadrilateral. The table bounds $V=n_4+n_7$ and $n_7$ separately, where $n_j$ counts degree-$j$ vertices.

| Edges | 54 | 55 | 56 | 57 | 58 | 59 | 60 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Quadrilaterals | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
| Maximum V at 0.47 | 4 | 5 | 5 | 5 | 5 | 4 | 4 |
| Maximum V at 0.475 | 5 | 5 | 5 | 5 | 5 | 4 | 4 |
| Maximum degree-seven count at 0.47 | 0 | 1 | 2 | 3 | 3 | 4 | 4 |
| Maximum degree-seven count at 0.475 | 1 | 1 | 2 | 3 | 3 | 4 | 4 |

The entries are upper bounds. No assertion of realizability is needed. This reduction leaves a graph search and the global energy comparison open.

## Replay

Run `bash replay.sh` in this directory using Python 3 with python-flint and a C++20 compiler supporting signed 128-bit arithmetic. Pass `47` or `475` to verify a single branch. The default checks both, sharing the degree bounds and the 0.48 check. The checker uses only `replay.py`, `counts/`, `valence/` and `certs/`. The optional proposal searches are in `discovery/`. The complete output is in `logs/replay.log`. The two-branch check took about 125 seconds on one Worldstream CPU. Use `sha256sum --check CHECKS.sha256` to compare the inputs with this replay. Exact rational comparisons decide passage. Decimal output is for display.

This adapts the N16 Bernstein verifier and the degree and count verifiers of the N17–32 study, following sections 1 and 7–8 of the N18 proof. In particular, a degree-seven vertex must be counted in V.

## Common identities

Write $f(t)=(2-2t)^{-1/2}$ and $f'=f^3$. At root $x_i$, express the tangent projection of $x_j$ in an orthonormal frame as a complex number $\zeta_i(j)$. At angular order $k$, use a real feature vector $\phi_i(j)$ depending on $t_{ij}$ and the directed pair type. Subtract the nonnegative square

$$
\left(\sum_{j\ne i}\zeta_i(j)^k\phi_i(j)\right)^*
F_{ik}\left(\sum_{j\ne i}\zeta_i(j)^k\phi_i(j)\right),
\qquad F_{ik}\succeq0 .
$$

At order zero take the angular factor to be one. The diagonal multiplier is $(1-u^2)^k$. For $u=t_{ij}, v=t_{ih}, w=t_{jh}$ the cross multiplier is $2Q_k$ with

$$
Q_0=1,\quad Q_1=w-uv,\quad
Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
$$

These polynomials are the real parts of powers of $\overline{\zeta_i(j)}\zeta_i(h)$. All matrices are products of dyadic factors and their transposes. The Legendre addition formula also allows subtraction of nonnegative sums $\sum_{i,j} Z_{ij}P_\ell(t_{ij})$ for $Z\succeq0$, including matrices pulled back from label classes.

Dot the zero tangential force at each root with a weighted sum of projections. With directed polynomial weights $\lambda$ the diagonal term is $\lambda(u)(1+u)f(u)/2$, and the cross term is

$$
(w-uv)\big(f'(u)\lambda(v)+f'(v)\lambda(u)\big).
$$

Either sign of this identity can be used. The four-class degree check subtracts the identity and the one-class count check adds it.

## One marked point

For a pole P, partition the remaining labels into classes A and B of sizes $d,21-d$. A degree at most three at 0.48 permits padding the contact set to $d=3$. Only the pole–B pairs need the upper bound 0.48. A degree at least eight at 0.45 permits selecting $d=8$ contacts. Only the pole–A pairs need the lower bound 0.45. For the two link checks $d=7$ is exact and both bounds apply at the specified threshold.

| Witness | Excluded condition | Verified strict energy lower bound |
|---|---|---:|
| d348 | Degree at most 3 at 0.48 | 185.287780544 |
| d845 | Degree at least 8 at 0.45 | 185.310453151 |
| d7t5 | Degree 7 and at most 5 triangles at 0.47 | 185.288102912 |
| d7t5475 | Degree 7 and at most 5 triangles at 0.475 | 185.289562035 |

In `valence/check_degree.py`, one bank of squares is for the pole and one for the other roots. At order k in a bank of length $K+1$, use the first $K+1-k$ Chebyshev polynomials on $[-1,b]$. Additional slots repeat a prefix of these polynomials times an indicator for class A at the pole, or for endpoint P at an ordinary root. The force weights r, o, w and s apply respectively from P to A, P to B, an ordinary point to P and an ordinary point to another ordinary point.

Each unordered pole pair spreads its radial energy and diagonal terms equally across its 20 triples. Each ordinary pair spreads them across its 19 ordinary triples. For classes $i,j$ define

$$
Z_{ij}(t)=\sum_\ell\left(M^\ell_{ij}P_\ell(t)
  +\frac{M^\ell_{ii}+M^\ell_{jj}}{42}\right).
$$

The unordered sum is half a nonnegative addition-formula sum. Pole pairs distribute $-Z_{Pi}$ equally. For a pole pair with ordinary endpoint in class $i$, the additional share polynomial is multiplied by $-(|B|-1_{i=B})/20$ when the third point is in A, and $(|A|-1_{i=A})/20$ when it is in B. These corrections cancel. Ordinary pairs distribute $-Z_{BB}-h$ over the ordinary triples and pay $Z_{BB}-Z_{ij}+h$ in the unique pole triple, so the intended total is $-Z_{ij}$.

The triple types PAA, PAB, PBB and ordinary have multiplicities $\binom d2,d(21-d),\binom{21-d}2,\binom{21}3$. A link check adds $\mu(1_{w\ge a}-5/\binom72)$ in PAA with $\mu\ge0$, where $w$ is the product of the two A endpoints. This sums to a nonpositive term under the excluded condition. Both closed intervals at the threshold are checked. Summing each triple constant less its verified loss with the displayed multiplicities gives the lower bound.

## Counting defects

Set $W=\sum_i\binom{d_i}2$ and $V=W-10m+330=\sum_i(d_i-5)(d_i-6)/2$. The degree bounds give $V=n_4+n_7$, $44\le m\le77$, $0\le V\le22$. The count verifier uses separate radial Chebyshev features and force weights on the two product intervals. It spreads pair terms over 20 triples. For a triple with $j$ edges add

$$
\alpha j/20+\beta\,1_{j=3}+\gamma\binom j2+\delta/1540-C.
$$

Counting edge and wedge incidences gives the exact numbers $N_j$ of triples of each type, in order from zero to three edges,

$$
(1540-20m+W-T,\quad20m-2W+3T,\quad W-3T,\quad T).
$$

In the two witnesses with names starting with `wide`, a nonnegative polynomial in a pair product may also multiply $d_i+d_j-8$, $14-d_i-d_j$ or, on a contact only, $2-c_{ij}$, where $c_{ij}$ is the number of common contacts. Subtract these nonnegative quantities. For a pair of edge indicator $e$ in a triple with $j$ edges, the respective multipliers per triple are $j-e+2(e-4)/20$, $2(7-e)/20-(j-e)$ and $2/20-1_{j-e=2}$. Summing over the third vertex gives the claimed factors.

For losses $L_j$ and nonnegative zonal weights $z_\ell$, the consequence is

$$
E+\alpha m+\beta T+\gamma W+\delta
\ \ge\ 1540 C-22\sum_\ell z_\ell-\sum_jN_jL_j .
$$

Substitution of $E\le U$, $T=2m-80+H$ and $W=10m-330+V$ gives the exact affine inequalities printed by the replay. The H checks use no local multipliers. Each contradicts $H\ge1$ throughout the degree bounds. For the 0.48 witness the crude bound $m\ge44$ matters. The replay then uses the geometric deductions below and tests the residual integer ranges. The reconstruction formulas are $n_4=V-n_7$, $n_6=2m-110+n_4-2n_7$ and $n_5=22-n_4-n_6-n_7$.

## Drawing and deletion

Suppose contacts at 0.47 or 0.475 have a noncrossing short-arc drawing. The short side of every contact triangle is empty. A fourth vertex there would be the normalization of a convex combination $p$ of the three vertices. Its products with them average to $\|p\|$ with the convex weights, yet $\|p\|^2\ge(1+2a)/3>b^2$. The same argument excludes a third vertex on an edge. Each graph triangle is therefore facial on one side, and every contact has at most two common neighbors. A triangle cannot be facial on both sides within its component since the minimum degree is four.

Count faces of each component separately. A facial walk has length at least three, and every triangular facial walk is a triangle of the graph. If $c$ is the component count, Euler's formula gives

$$
H=8(c-1)+\sum_{F,\ |F|\ge4}(|F|-4).
$$

Thus $H\le0$ forces connectivity and $H=0$. Only triangles and quadrilaterals remain, with $60-m$ quadrilaterals. A length-four walk cannot repeat a vertex since that would require backtracking in this simple graph of minimum degree four.

**Weak contacts.** Delete contacts in any order to pass from the chosen threshold to the graph of products strictly greater than 0.48. Each deletion changes H by $2-c_{ij}\ge0$, since the number of common neighbors cannot increase. Both endpoint values of H are zero. The end graph satisfies the same upper bound because all threshold checks cover both designations at equality. Every deleted edge must therefore border two triangles already in the original graph, and two deleted edges cannot share a triangle. In particular every edge bordering a quadrilateral has product strictly above 0.48.

## Arithmetic

All ordinates and entries used for acceptance are rational. The radial estimates for $f$ and $f'$ are checked by multiplying by the positive chord or its cube and applying univariate Bernstein tests on an enclosing chord interval. The error in $f'$ is charged using the absolute sum of the Chebyshev weight coefficients and $|w-uv|\le1$.

For each triple the checker converts the slack and the Gram determinant $1+2uvw-u^2-v^2-w^2$ to degree-24 tensor Bernstein form. It rounds the slack downward and determinant upward. The C++ routine accepts a box if the slack coefficients, after adding the charged loss, dominate a common nonnegative multiple of the determinant coefficients. This proves nonnegativity on the feasible part of that box. Otherwise both children are covered by outward-rounded midpoint subdivision. At the depth limit the routine increases the loss to a proved sufficient value. All preassigned and additional losses are deducted. The input bounds on integer coefficients keep midpoint sums inside signed 64-bit range and cross products inside signed 128-bit range.
