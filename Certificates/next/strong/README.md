# Complete contact graphs after the labelled sieve

The [additional checks](additional/README.md) subsequently remove rows 0, 10 and 11 from this checkpoint. The [current stream](../current-strong.g6) has only row 2.

Run `python3 -B next/strong/verify.py` from the `Certificates` directory. This checks only the branch with 60 contacts. It requires Python 3, NumPy, python-flint, C++20 with 128-bit signed integers, and a little-endian host. Install gmpy2 to speed up the rational labelled checks.

The input [endgame/strong.g6](../../endgame/strong.g6) has 62 rows. The [angular witnesses](angles.xz) prove 48 exclusions, 42 of them without any subdivision of the graph box. The remaining six use 325 leaves combined. A separate [degree-eight comparison](case-28.xz) excludes row 28. Eight degree-four angle-augmented comparisons exclude rows 3, 14, 26, 32, 33, 41, 45 and 54. A degree-eight angular comparison excludes row 53. This leaves rows 0, 2, 10 and 11. The [output](open.g6) is the exact stream left in input order. See [the replay](replay.log). Row indices are zero-based in the input to this stage.

The least angular leaf bound is $814903224365986/2^{42}>185.2875412546$. All the following values count each unordered pair once. Bounds for individual signed-angle witnesses are rounded down from exact rational comparisons.

| Input rows | Test | Lower bound |
|---|---|---:|
| 42 unsplit boxes and rows 4, 13, 16, 19, 46, 52 | Angle and Legendre | 185.2875412546 |
| 28 | Ordinary labelled, degree 8 | 185.2892426974 |
| 3 | Angle-augmented labelled | 185.2887052756 |
| 14 | Angle-augmented labelled | 185.2891264614 |
| 26 | Angle-augmented labelled | 185.2885853603 |
| 32 | Angle-augmented labelled | 185.2884779806 |
| 33 | Angle-augmented labelled | 185.2882502570 |
| 41 | Angle-augmented labelled | 185.2882840219 |
| 45 | Angle-augmented labelled | 185.2895577148 |
| 53 | Angle-augmented labelled, degree 8 | 185.2881087949 |
| 54 | Angle-augmented labelled | 185.2895170221 |

## Face geometry

In this branch the graph is a triangulation. By the [contact proof](../../structure/README.md), every 3-cycle is a face bounded by three short arcs. The spherical angle at a vertex of such a face is
$$
 A(x,y,z)=\arccos\frac{x-yz}{\sqrt{(1-y^2)(1-z^2)}}.
$$
Here $x$ is the product on the opposite edge, and $y,z$ are products at the vertex. At each vertex $i$ the angles in all incident faces sum to $2\pi$. The checker reconstructs the forty faces as the 3-cycles and verifies that every edge occurs twice.

The domains are those of the [all-contact sieve](../../sieve/README.md). Every contact product is in $[a,b]=[0.475,0.795]$. For a nonedge with $c$ common neighbors, use the lower endpoint
$$
 2ca^2/(1+(c-1)b)-1
$$
and upper endpoint $0.115$, $0.435$, or $0.47$ for $c=0$, $c=1$ or $c\ge2$ respectively.

## An angle correction to the labelled Legendre bound

Let $t_e$ be the product on pair $e=ij$, $f(t)=(2-2t)^{-1/2}$, and $Z_k=F_k^T F_k$ for $1\le k\le7$. Write
$$
 R_e(t)=f(t)-2\sum_{k=1}^7 (Z_k)_{ij}P_k(t).
$$
By the spherical harmonic addition theorem $E\ge-\sum_k\operatorname{tr}Z_k+\sum_e R_e(t_e)$. Let $B_e$ be a polynomial of degree at most three in the scaled contact coordinate $(t-0.635)/0.16$. Assign the first and second occurrences of an edge in lexicographic face order the respective signs $-1$ and $1$. Denote these signs by $s_{Te}$. For arbitrary real $\lambda_i$ and face products define
$$
 L_T=\sum_{e\subset T}\big(R_e(t_e)+2s_{Te} B_e(t_e)\big)+2\sum_{i\in T}\lambda_i A_{Ti}.
$$
Since every edge occurs twice, its two share terms cancel. By the angle identities,
$$
 2E\ge -2\sum_k\operatorname{tr}Z_k-4\pi\sum_i\lambda_i
 +2\sum_{e\ \mathrm{nonedge}}\min R_e+\sum_T\min L_T .
$$
Each minimum uses the corresponding closed product interval or the product of the three intervals in its face. In particular this bound assumes no symmetry of the point tuple. The search used smooth approximations and numerical optimization. All factors, multipliers and shares are given explicitly for the replay.

## Polynomial enclosures

The [contact table](angles.py) concerns the cube $[a,b]^3$. Write $D=1+2xyz-x^2-y^2-z^2$. By separate concavity its minimum $\delta$ on the cube occurs at a corner. The checker verifies $\delta>0$. Write $M=\max|x-yz|$ over the corners, also valid throughout. Differentiating gives
$$
 A_x=-1/\sqrt D,\qquad A_y=\frac{z-xy}{(1-y^2)\sqrt D}.
$$
The last derivative follows by exchanging $y,z$. Around any point of the cube, perturb any single coordinate by $s$. Absolute Taylor coefficients of $1/\sqrt D$ are bounded by those of $(\delta-2Ms-s^2)^{-1/2}$. The checker starts with $r_0=3.1\ge1/\sqrt\delta$ and uses
$$
 r_j=\frac{(2j-1)M r_{j-1}+(j-1)r_{j-2}}{j\delta}.
$$
For $(1-y^2)^{-1}$ use the coefficients $s_j$ of $(1-b^2-2bs-s^2)^{-1}$. These majorants follow by substituting the perturbed quadratic in the binomial and geometric series. With $t_j=\sum_{k=0}^j r_k s_{j-k}$, each pure sixth derivative of $A$ divided by $6!$ has magnitude at most $\max(r_5,Mt_5+bt_4)/6$.

Divide each contact interval into eight equal segments. On each segment use degree-five interpolation at six equally spaced nodes, including both endpoints. In the coordinate on $[-1,1]$ the absolute product of the six nodal differences is at most $0.07$ and the sum of absolute Lagrange basis functions at most $3.2$. The checker verifies these bounds by exact univariate Bernstein subdivision. Hence the error of tensor interpolation is bounded by the preceding sixth derivative bound times
$$
 (1+3.2+3.2^2)\,0.07\,(1/50)^6.
$$
Indeed, telescope the error in the three coordinates, using the interpolation operator norm at most $3.2$ on the preceding axes. The resulting angle error is below $1/200000$. The same univariate remainder argument handles $f$ and $-2P_k$, with no factor for tensorization. The share polynomials are reproduced exactly.

The integer tables use scale $2^{26}$. At each node Arb certifies the real value within one unit of an integer at scale $2^{60}$. Convert the rounded nodes to Bernstein coefficients by the exact inverse evaluation matrix. The cube of its maximum absolute row sum times $2^{-60}$ is below $2^{-26}$. Flooring to the table scale costs another unit. The total allowances, in table units, are 338 for $A$, 4 for $f$ and each $-2P_k$, and 2 for each Chebyshev share basis function and $\pi$. The nonedge calculation uses [the chord-ratio Bernstein method](../../sieve/README.md), now with 64 segments.

## Integer checks and tree coverage

Each leaf stores factors of sizes $19,14,9,7,5,4,3$ rows by 22 columns at scale $2^{15}$. The angles and the three nonconstant Chebyshev coefficients for each contact use scale $2^{30}$. The [integer checker](facecheck.cpp) forms the products $Z_k$ exactly. The absolute sums across $k$ at each off-diagonal entry must be at most 2. Each angle multiplier and the absolute sum of the three coefficients of each share must be at most $1/4$. Every input table entry is at most $4\cdot2^{26}$ in magnitude. A doubled face entry thus has magnitude at most $48\cdot 2^{56}$, so midpoint addition fits signed 64 bits. All allowances and final totals use directed rounding. Totals are accumulated in signed 128 bits, and the final lower bound on $E$ is rounded down in units $2^{-42}$.

For a face, an initial lower estimate uses separate extrema of the Bernstein coefficients on each of its cells. A full tensor is needed only for a cell whose estimate is below the current target. In recursive subdivision all midpoint averages are rounded downward. The target decreases monotonically. A pruned box therefore satisfies the final target, and unresolved boxes at the depth limit charge their actual least coefficients. The returned bound is the smaller of the final target and all charged coefficients. None of the search tolerances forgives an unverified loss.

The compressed stream uses a zero or one byte in ASCII for each graph. A zero retains the graph. A one is followed by a preorder tree with leaves marked by byte 255, followed by their packed factors and coefficients. Other markers are unordered pair indices, followed by a cut index and both children. Each cut splits a contiguous segment range, and both closed children include the cut point. The checker consumes the entire stream and tests every leaf strictly above $185.28753615$.

## Labelled three-point comparisons

The additional files named `case-*.xz` use the [ordinary endgame checker](../../endgame/verify.py). Each is checked on the original input row named in the filename and may remove only a row still present after the angular tests. The proof uses the full set of 231 labelled pairs and 1,540 triples. Compression via graph symmetry is expanded before verification.

### One-sided angle supports for a labelled check

For files named `support-*.xz`, the [modified comparison](angle_sos.py) uses a companion JSON table of signed angle minorants. The table stores integer Chebyshev coefficients at scale $2^{30}$, ordered by exponent triples of total degree at most four, or through six with each coordinate degree at most five for the higher-order option. Each $P_{r,s}$ satisfies $P_{r,s}\le s A$ on the entire contact cube for $s\in\{-1,1\}$. The exponent order is lexicographic through total degree four, followed for the higher-order option by the additional lexicographically ordered exponent triples. The vertex orbit $r$ in the input graph provides an index for choosing these polynomials. No permutation restrictions are imposed on the points.

To verify a minorant, convert its tensor to the same piecewise Bernstein coordinates as the angle table. The matrix in [theta_support.py](theta_support.py) uses denominator $320^3$, dividing out only after the comparison. A Chebyshev factor of orders zero through five has scaled Bernstein coefficients of magnitude at most 640. With the verified coefficient 1-norm bound, all products and sums fit signed 64 bits. The right side uses the table for $s A$, decreased by 338 units.

The packed certificate reuses zonal block tags $100+2r$ and $101+2r$ for the negative and positive sign. Additional support sets can repeat the sequence of vertex orbits with the next available consecutive tags below 200. These blocks are removed from the harmonic sum. Their first diagonal entries divided by the orbit size give nonnegative weights $w_{r,s}$. Add to the triple slack for each face containing vertex $i$ in orbit $r$ the terms
$$
 \sum_s w_{r,s}\left(P_{r,s}(x,y,z)-2s\pi/d_i\right),
$$
with $x$ opposite the vertex. Here the arguments of the Chebyshev polynomials are scaled to $[-1,1]$. Use the appropriate side of the enclosure for $\pi$. The sum of the added terms over the graph is nonpositive by the angle sums. The same lower-bound argument therefore applies with these modified triple slacks. The checker recomputes the change in all forty triple lower bounds before testing the strict energy inequality.

The [optional search target](search/README.md) reconstructs the labelled model, can adapt the signed angular bounds to each vertex orbit, and automatically checks every proposed export in an independent process. The exact replay reads only the stored compact witnesses.

### Optional directed force terms in generated witnesses

This extension applies when a generated angular certificate has a matching `.force` file. No such input is needed by a certificate without that file. For a directed contact $ij$, project the zero tangent force at $i$ onto $x_j$. Writing $u=t_{ij}$, $v=t_{ik}$ and $w=t_{jk}$ gives

$$
 0=\frac{1+u}{2}f(u)+\sum_{k\ne i,j}f'(v)(w-uv).
$$

For a polynomial $p_{ik}$ with $|p_{ik}-f'|\le e_{ik}$, either choice $s=\pm1$ therefore gives a nonpositive correction
$$
 s\frac{1+u}{2}f(u)+\sum_{k\ne i,j}\left[s p_{ik}(v)(w-uv)-e_{ik}(v)\right].
$$
Here $|w-uv|\le1$ by Cauchy–Schwarz. The two nonnegative weights come from the diagonal entries of blocks with tags $200+2j$ and $201+2j$ using the index $j$ of a directed-contact orbit, divided by its size. The checker removes these tags from the Legendre sum and adds the mixed terms to the corresponding triple slack. The coefficient on the potential of each pair becomes $1+\delta(1+t)/2$, where $\delta$ is the signed sum of the directed weights on that pair. The error charge on that pair is the sum of the appropriate nonnegative weights times $e$, and is added to the polynomial minorant before testing the chord remainder.

The [force checker](force_check.py) uses a positive rational $R$, $\tau=1-R^2/2$, and the recorded polynomials $q,b$. It takes
$$
 p(t)=R^{-3}+3R^{-5}(t-\tau)+(t-\tau)^2q(t),\qquad e(t)=(t-\tau)^2 b(t).
$$
For $r=\sqrt{2-2t}$ the quotient $(f'(t)-p(t))/(t-\tau)^2$ is the continuous extension of
$$
 \frac{2(2R^3+4rR^2+6r^2R+3r^3)}{r^3R^5(r+R)^2}-q(t).
$$
Clear the positive denominator and use univariate Bernstein subdivision for the two comparisons against $\pm b$. The comparison at $t=\tau$ follows directly as well. These checks do not assume any accuracy or stationarity of the coordinates used to propose $R$.
