# Global separation, common neighbors and planarity for 22 charges

Run `bash replay.sh` in this directory with Python 3, python-flint and a C++20 compiler supporting signed 128-bit integers. Python assertions must be enabled. The script compiles into a fresh temporary directory. The supplied files are self-contained. The default checks both crossing thresholds and the two-common-neighbor result. The latter uses four workers by default, configurable via `N22_WORKERS`. Use `bash replay.sh --primary` to skip the second crossing bound when the graph uses threshold $0.475$.

Let $x_i$ be distinct unit vectors in three dimensions. Write $t_{ij}=x_i\cdot x_j$, $f(t)=(2-2t)^{-1/2}$ and $E=\sum_{i<j}f(t_{ij})$. For every stationary configuration with $E\le U=185.28753615$ we obtain the following conclusions.

* All distinct products are strictly below $b=0.795$.
* Every pair with product in the closed interval $[0.115,0.626]$ has a common neighbor in the graph with threshold $0.475$. Thus a pair without a common neighbor has product below $0.115$ if it is a nonedge, above $0.626$ if it is an edge.
* Every pair with product in $[0.435,0.515]$ has at least two common neighbors at threshold $0.475$, as proved by the [additional marked inequalities](threepoint/README.md). A pair with exactly one common neighbor therefore has product below $0.435$ if it is a nonedge, above $0.515$ if it is an edge.
* At thresholds $a=0.475$ and $a=0.47$, drawing every edge as its shorter great-circle arc gives a plane graph on the sphere. Every triangle bounds an empty face, every edge has at most two common neighbors, and there is no four-clique. These conclusions persist for higher thresholds. The common-neighbor existence assertion persists for lower thresholds.

These statements apply to all global minimizers. Compactness and divergence at collisions give existence. Row-normalizing the integer competitor in `separation/p22.json` gives $E<185.2875361493075973$ by integer square roots. The denominator of a normalized dot product is rounded down for nonnegative numerators and up otherwise, then each reciprocal chord is bounded above at scale $10^{16}$. Differentiation gives
$$
 G_i=\sum_{j\ne i} f'(t_{ij})(x_j-t_{ij}x_i)=0,\qquad f'=f^3.
$$
All bounds written as terminating decimals here denote exact rationals.

## Separation and the first common neighbor

The normalized Legendre kernel $P_\ell(x_i\cdot x_j)$ is positive semidefinite by the spherical harmonic addition formula. An initial polynomial $h=\sum h_\ell P_\ell$ satisfies $h_\ell\ge0$ for $\ell>0$, $h\le f$ everywhere and $h+g\le f$ for products at least $0.86$. A single such pair gives
$$
 E\ge 231h_0-11\sum_{\ell>0} h_\ell+g>U.
$$
The checker multiplies by the chord, substitutes $t=1-r^2/2$ and proves the two polynomial comparisons by Bernstein subdivision.

For a marked pair $X,Y$ put $t=X\cdot Y$ and, for each of the other $M=20$ points $z$, let $u=X\cdot z$ and $v=Y\cdot z$. Projecting the two forces on the opposite anchor gives
$$
 (1+t)f(t)+\sum_z R_z=0,\qquad R_z=(v-tu)f'(u)+(u-tv)f'(v).
$$
Use a new minorant $h$ on the interactions among those 20 points. With $p=(1+t)/2$, $q=(1-t)/2$, set $\alpha=(u+v)/(2\sqrt p)$, $\beta=(u-v)/(2\sqrt q)$, and complete to orthonormal coordinates $(\alpha,\beta,\gamma)$ of $z$. In the addition formula the real mode
$$
 \psi_{\ell k}=P_\ell^{(k)}(\alpha)\operatorname{Re}(\beta+i\gamma)^k
$$
has weight $1/n_{\ell k}$ where $n_{\ell k}=(\ell+k)!/[(1+\mathbf1_{k>0})(\ell-k)!]$. The superscript denotes differentiation. For selected even $k$ with $h_\ell>0$, complete the squares $h_\ell(\sum_z\psi_{\ell k})^2/(2n_{\ell k})$ to obtain a lower bound $\sum_z L_z-C$ with
$$
 L_z=\sum_{\ell,k} w_{\ell k}p^{\ell/2}q^{k/2}\psi_{\ell k},\qquad
 C=\sum_{\ell,k} w_{\ell k}^2 p^\ell q^k n_{\ell k}/(2h_\ell).
$$
It follows that the average over the third points of the following expression is at most $E-U$.
$$
 (1+c(1+t)) f(t)+190h_0-10\sum_{\ell>0}h_\ell-C-U
 +20(f(u)+f(v)+L_z+cR_z).
$$
Since $c\ge -1/2$, the coefficient of $f(t)$ is nonnegative. Replace $f(t)$ by a cubic lower Taylor polynomial at the left endpoint of the band. The leading scale is rounded down and every omitted term is nonnegative. The displayed square-root factors in $L_z$ cancel by parity after substituting the coordinates. Multiply by the cubed chords of $u,v$ and interpolate the two complete polynomial inequalities with linear weights in $t$. These weights agree for all third points.

`separation/check.py` proves positivity of every Bernstein layer in $t$ by integer midpoint subdivision in the other two chords. It discards impossible boxes using $(u\pm v)^2\le 2\pm2t$. The four upper bounds are successively $0.83,0.81,0.80,0.795$. Each uses the preceding bound for the third points. For a pair with no common neighbor, symmetry permits $u\le0.475$ separately at each third point, with $v\le0.795$. The ten intervals in `gap22_475.json` cover $[0.115,0.626]$. The two stages use 1,577 and 3,328 rectangles respectively.

## Crossing geometry

The primary crossing witness is `cross/cross22.json`. The extra witness `cross/cross22_470.json` handles a slightly lower graph threshold. The proof below uses each row separately.

| Threshold $a$ | Weight limit $t$ | $c$ | $\lambda$ | Side lower $S$ | Diagonal upper $D$ | Root order $K$ | Bernstein degree | Energy strictly above |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.475 | 0.254 | 0.1271 | 0.867 | 0.497 | 0.714 | 10 | 24 | 185.292986903 |
| 0.470 | 0.264 | 0.1280 | 0.860 | 0.481 | 0.720 | 11 | 28 | 185.288089677 |

Suppose two arcs of products $u,v\ge a$ cross in their interiors. Denote the four products between different diagonal pairs by $s_i$. At the crossing, a convex combination $y$ of one pair with weights $(1\pm A)/2$ is positively proportional to a convex combination $z$ of the other pair with weights $(1\pm B)/2$. Here $p=(1+a)/2$, $r=(1+u)/2$, $X=A^2$, $Y=B^2$. The squared norm $\|y\|^2=r+(1-r)X$ is at least $p$ and likewise for $z$. Since $\|y\|\|z\|=y\cdot z\le b$, the norms are at most $b/\sqrt p$ and $u,v\le 2b^2/p-1\le D$.

The endpoint of greater weight in $y$ has product $(r+(1-r)|A|)/\|y\|$ with the unit crossing direction. This is at most $b/\sqrt p$ by using $z$. Its square is $1-r(1-r)(1-|A|)^2/(r+(1-r)A^2)$, increasing in $r\ge p>1/2$ and in $|A|$. The test at $r=p$ and $|A|=t$ gives $|A|,|B|<t$.

For $h=t^2$ and $L=X+Y+XY$ one has
$$
 \sqrt{(p+(1-p)X)(p+(1-p)Y)}\ge p+cL.
$$
After squaring, use $XY\le h(X+Y)/2$ and $L^2\le 2h(1+h/2)^2(X+Y)$. Moving $u,v$ up from $a$ at fixed $A,B$, the derivative of $4\|y\|\|z\|$ in $u$ equals $(1-X)\|z\|/\|y\|$. Both derivatives are at least $(1-h)p/b\ge\lambda$. The four weights in $4y\cdot z$ have deviations from one with sum zero and squared sum $4L$. Cauchy–Schwarz and completion of the square yield
$$
 4p+4cL+\lambda(u+v-2a)
 \le 4y\cdot z \le \sum_i s_i+4cL+\sum_i (s_i-p)^2/(4c).
$$
In particular
$$
 G=\sum_i\big(s_i-p+(s_i-p)^2/(4c)\big)-\lambda(u+v-2a)\ge0.
$$

Put $d=(b-S)/4$. A side product below $S$ would imply $y\cdot z<b-d(1-|A|)(1-|B|)$. But, with $w=|A|+|B|$,
$$
 d(1-|A|)(1-|B|)+c(X+Y)
 \ge d-dw+(2c+d)w^2/4\ge 2cd/(2c+d)\ge b-p.
$$
The first difference is $(2c-d)(|A|-|B|)^2/4$. This contradicts $y\cdot z\ge p+c(X+Y)$. All scalar comparisons are rational checks in `cross/verify.py`.

## Four marked vertices and five triple types

The marked endpoints form class $A$, the other 18 vertices class $B$. The pair types are sides $S$, diagonals $D$, interclass pairs $X$ and ordinary pairs $Y$ within $B$. Their multiplicities are $4,2,72,153$, with intervals $[S,b],[a,D],[-1,b],[-1,b]$. The triple types $SSD,SXX,DXX,XXY,YYY$ have counts $4,72,36,612,816$ respectively.

For a root $i$, use a complex orthonormal coordinate $\zeta_i(j)$ for the projection of $x_j$ onto the tangent plane at $x_i$. For order $k$, form a real column $\phi_{ij,k}$ of Chebyshev polynomials $T_0(t_{ij}),\ldots,T_{K-k}(t_{ij})$. For $k\le5$ append slots for $S,D$ at roots in $A$, and $X$ at roots in $B$. Matching slots contain the scaled pair coordinate in $[-1,1]$ for $k=0$ and one for $k>0$. Other slots vanish. Subtract the nonnegative quadratic forms on the sums $\sum_{j\ne i}\zeta_i(j)^k\phi_{ij,k}$ using the witness matrices. For products $u,v$ at a root and opposite product $w$, their cross terms use twice the real angular factor
$$
 Q_0=1,\quad Q_1=w-uv,\quad
 Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
$$
Their diagonal factors are $(1-u^2)^k$. Also subtract the nonnegative class Legendre sums $\sum_{ij}(Z_\ell)_{c_i c_j}P_\ell(t_{ij})$ and $\mu G$ for $\mu\ge0$. Every positive matrix is represented by a rational factor times its transpose.

Add the zero terms $G_i\cdot\sum_{j\ne i}F_{ij}(t_{ij})x_j$ with the directed weights from `st`. The diagonal contribution is $(1+u)f(u)F_{ij}(u)/2$. At the root the off-diagonal term is $(w-uv)(f'(u)F_{ih}(v)+f'(v)F_{ij}(u))$. The radial approximations in `approx` lower-bound the potential together with the diagonal force terms, and bound $f'$ to either side. `general.py` checks the claimed errors using univariate Bernstein comparisons in the chord. The error for each $f'$ is charged using $|w-uv|\le1$ and the coefficient 1-norm of the corresponding Chebyshev weight.

Every pair of type $p$ occurs $m_{pT}=n_T\#_T(p)/n_p$ times in triples of type $T$ by the symmetries of these types. Assign the freely supplied polynomial shares `h` first. The remaining triple type for $p$ receives the radial term minus the assigned shares counted with multiplicity, divided by its own $m_{pT}$. Each pair thus pays exactly once. For every triple type the checker proves the resulting polynomial at least $C_T-\epsilon_T$ where the constants come from `C` and the losses are computed during verification. Restoring the diagonal Legendre contributions proves
$$
 E\ge\sum_T n_T(C_T-\epsilon_T)-\sum_\ell(4(Z_\ell)_{AA}+18(Z_\ell)_{BB})
 >U.
$$

The strict lower bounds for the two rows are given in the table. The checker converts slack and Gram determinant to tensor Bernstein coefficients, rounding the slack down and the determinant up. A box passes if coefficientwise the lower slack plus the charged loss dominates a nonnegative multiple of the upper determinant. Otherwise the checker subdivides with directed integer rounding. At maximum depth it increases the global loss to a verified sufficient value. All coefficient magnitudes are at most $2^{61}$ on input. Averages fit signed 64-bit arithmetic and cross products in the comparisons fit signed 128-bit arithmetic.

## Consequences

The energy contradiction excludes crossings. A third label on an arc would be the normalization of a convex combination of the endpoints, with original norm at least $\sqrt{(1+a)/2}>b$. Its products with the endpoints would average to that norm, which is impossible. This also precludes overlapping arcs. The same convex-combination argument for a contact triangle uses $\sqrt{(1+2a)/3}>b$. The small spherical triangle is therefore empty, and each edge has at most two common neighbors. Four mutually adjacent vertices lie in a common open hemisphere. By central projection they would either have a point inside a triangle or form a convex quadrilateral with crossing diagonals.

Using the second row, for a maximal planar graph selected at $0.475$, every nonedge has product below $0.47$. Otherwise it could be drawn without a crossing at the lower threshold, violating maximality.

More generally, any nonedge of product at least $0.47$ in the $0.475$ graph can be inserted as a shorter arc inside a face. If all faces are triangles and simple quadrilaterals, that pair must be a diagonal of a quadrilateral. At most one diagonal in each quadrilateral can reach $0.47$, since paths between alternating boundary vertices inside a disk must intersect.

## Angular bounds for the common-neighbor graph

The angular argument from §9 of the N18 proof applies at either threshold. Write $a$ for that threshold and $\beta=\arccos(a/(1+a))$. At a root, two neighbors at products $p,q\in[a,b]$ have angular separation greater than $\beta/2$. Indeed its cosine is at most
$$
 C(p,q)=\frac{b-pq}{\sqrt{(1-p^2)(1-q^2)}}.
$$
The partial derivative in $p$ has the sign of $bp-q$, so the maximum on $[0.47,b]^2$ occurs at a corner by checking one variable at a time. The three distinct squared corner values are
$$
 \frac{32959081}{60699681},\quad\frac{446631}{721231},\quad\frac{25281}{128881}.
$$
Each is below $5/8<97/147\le(1+2a)/(2+2a)=\cos^2(\beta/2)$. For nonadjacent neighbors replace $b$ in the numerator by $a$. The resulting function decreases in both variables on $[a,b]^2$ and the product bound is strict, so the angle exceeds $\beta$.

For a nonedge $uv$ with a common neighbor $x$ put $t=u\cdot v$, $p=u\cdot x$, $q=v\cdot x$. Then $t>-1$ as $a>0$. The two unsigned angles $A_x,B_x$ of $uvx$ at $u,v$ are each less than $\pi/2$ since $q-tp,p-tq>0$. In the interior $D=1+2tpq-t^2-p^2-q^2>0$ one has
$$
 \partial_p(A_x+B_x)=\frac{t-pq-1+p^2}{(1-p^2)\sqrt D}<0.
$$
The numerator is at most $-(1-p)(1+p-a)$. The same holds for $q$. The point $(a,a)$ is feasible by $2a\le(u+v)\cdot x\le\sqrt{2+2t}$. The segment to $(a,a)$ lies in the feasible ellipse, and continuity handles boundary points. At $(a,a)$ both cosines are at least $a/(1+a)$, giving $A_x+B_x\le2\beta$.

The angular spans of any subset of the common neighbors, as seen from $u$ and from $v$ within the facing open half-planes, sum to at most $4\beta$. If they all lie on one side of the great circle $uv$, the sum is at most $\pi$. Otherwise, on each side the same common neighbor is outermost at both ends. To see this, project centrally to a plane with normal $u+v$. For two neighbors on the same side, the two-edge paths between the anchors cannot cross, so the triangles on their common base are nested. The projection preserves ray order. Applying $A_x+B_x\le 2\beta$ to the two outermost neighbors gives the required bound.

Consequently any nonedge has at most four common neighbors, any four such neighbors induce a connected subgraph, and no three are independent. Five would force four gaps exceeding $\beta/2$ at each end. Four disconnected neighbors force one gap exceeding $\beta$ and two exceeding $\beta/2$ at each end. Three independent neighbors force two gaps exceeding $\beta$ at each end. All three possibilities contradict the span bound.

## Provenance

The separation and crossing arithmetic is adapted from Lukas Liehr’s N15, N16 and N18 proof files and the local 17–32 study. In particular `cross/bern.cpp` uses the N16 integer subdivision method. The witness data and thresholds here are for 22 points. Optimizers are used only to discover witnesses. The global reductions above place no assumptions on the symmetry or labelling of a minimizer.
