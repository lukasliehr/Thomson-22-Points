# Angle sums for families of completed triangulations

**The integer replay excludes 4,823 of the 5,726 input families.** The angular comparison first excludes 2,797. The Delaunay and weak-rim extension checks all 2,929 [first-pass survivors](angle/left.txt) and excludes another 2,026, leaving [903 open families](left.txt). Both files retain the original zero-based indices in [weak-open.g6](../../families/weak-open.g6). The [replay](replay.log) took 29 seconds on Worldstream with `N22_WORKERS=6`.

All 48 meshes with completed maximum degree eight are excluded. Of the 5,560 meshes with a completed degree-four vertex, 800 remain. The [profile](profile.log) also shows that the reference and the second trial both remain in this weak branch. This calculation alone does not close the global proof.

This comparison covers all allowable nonempty sets of inserted diagonals at once on a fixed mesh. The contact threshold is $.475$. It uses the geometry in [the completion lemma](../../maps/GEOMETRY.md), the [stationary polynomial](../../spectral/README.md) and the [family comparison](../../families/README.md).

The new terms enforce the angle sum at each vertex and the choice of diagonal in each quadrilateral. **Both constraints are linear in the same spherical face angles.** A face test checks all three sides together. Prices on an edge transfer univariate terms between its two faces, with opposite signs.

## Geometry

Write $T$ for the completed mesh, $G$ for its contact subgraph and $W=T\setminus G$ for its nonempty set of weak edges. Assume the completed graph is a 4-connected sphere triangulation with degrees between four and eight, all three-cycles facial, as in this residual stream. A weak edge has product in $[.334978,.475]$, belongs to two triangles with strong rim edges in $[.515,.795]$ and cannot touch a completed degree-four vertex. All other triangles have all three products in $[.475,.795]$. In each face use the smaller spherical angles. The mesh triangles occupy the short convex sides, so these angles sum to $2\pi$ at every vertex.

### An exact angle form of the Delaunay condition

In $ABC$ write $t=A\cdot B$, $u=A\cdot C$, $v=B\cdot C$ and let $\alpha,\beta,\gamma$ be the angles at $A,B,C$. Put $\Delta=1+2tuv-t^2-u^2-v^2$ and let $E_F=\alpha+\beta+\gamma-\pi$ be the area. The spherical triangle solid-angle formula gives
$$
\tan(E_F/2)=\frac{\sqrt\Delta}{1+t+u+v}.
$$
Here $0<E_F<\pi$ since the three products are positive. Equivalently this identity follows from the spherical cosine rule and half-angle identities. The same cosine rule gives
$$
(\cos\gamma,\sin\gamma)=
\frac{(t-uv,\sqrt\Delta)}{\sqrt{(1-u^2)(1-v^2)}}.
$$
Set $\chi=\gamma-E_F/2$. Subtracting these angles, the cosine and sine numerators with the same positive denominator are $(1+u)(1+v)(1+t-u-v)$ and $(1+u)(1+v)\sqrt\Delta$. Thus $0<\chi<\pi$ and
$$
\cot\chi=\frac{1+t-u-v}{\sqrt\Delta}.
$$

If $AB$ is weak, the completion lemma gives $w_C+w_D\ge0$ for the two triangles incident to $AB$. Its slope is $w_C=\sqrt{(1-t)/2}\,\cot\chi_C$, with the same positive prefactor for the other triangle. Since $\sin\chi_C,\sin\chi_D>0$, the sign of their cotangent sum is the sign of $\sin(\chi_C+\chi_D)$. Therefore $\chi_C+\chi_D\le\pi$. Equivalently
$$
\sum_{F\supset AB}(\alpha_F+\beta_F-\gamma_F)\ge0,
$$
where $\gamma_F$ is opposite $AB$. This holds also for a tie in the diagonal selection. We only apply it to weak edges.

### Available sectors at a vertex

For a mesh vertex $i$ let $W_i$ be its weak spokes, $r_i=|W_i|$, $d_i=\deg_T(i)-r_i$, and $R_i$ its weak opposite rim edges. Each quadrilateral at $i$ gives one element of $W_i$ or $R_i$ according to whether the chosen diagonal touches $i$. Thus $r_i+|R_i|$ is the number of quadrilateral sectors at $i$. For $d_i=4,5,6,7$ their upper bounds are $4,3,3,1$ respectively. The bounds for degrees six and seven are in the completion lemma and [degree checks](../../degrees/README.md).

For the degree-five bound, write
$$
L(t,u,v)=\arccos\frac{t-uv}{\sqrt{(1-u^2)(1-v^2)}}.
$$
Use $a=.475$, $b=.795$, $r=.515$, $s=.626$. A strong spoke next to one quadrilateral exceeds $r$, and one next to two exceeds $s$ by the common-neighbor bounds. In a quadrilateral sector the opposite product is below $a$. The angle lower bound $L(a,u,v)$ increases in $u,v$ on $[r,b]^2$. In a triangular sector the minimum of $L(b,u,v)$ on this square is attained at a corner, since the partial derivative of its cosine in $u$ has the sign of $bu-v$. Four quadrilaterals would therefore consume more than
$$
2L(a,r,s)+2L(a,s,s)+\min_{u,v\in\{r,b\}}L(b,u,v)>2\pi.
$$
Five would consume more than $5L(a,s,s)>2\pi$. The function `degree_five` verifies both strict inequalities with Arb. This sector refinement also appears in the [ring calculation](../spectral/geometry.py).

## The comparison

The stationary polynomial supplies $E-U\ge B+\sum_{i<j}p_{ij}(t_{ij})$ with $U=185.28753615$. Fix a nonnegative rational $w$ and Legendre matrices $Z_\ell=F_\ell^TF_\ell$. Put
$$
K_{ij}(t)=f(t)+w p_{ij}(t)-2\sum_{\ell=1}^7 (Z_\ell)_{ij}P_\ell(t).
$$
The addition formula gives
$$
E+w(E-U)\ \ge\ w B-\sum_\ell\operatorname{tr}Z_\ell+\sum_{i<j}K_{ij}(t_{ij}).
$$
It suffices to prove a strict lower bound above $U$ on the right, since $w\ge0$. Use arbitrary prices $p_{i\to j}$ on directed mesh edges and $q_{ij}$ on unordered pairs, with $p_{i\to j}$ independent of the stationary polynomial $p_{ij}(t)$. Also use a signed price $z_{i,e}$ on each face opposite incidence where $i$ is the vertex opposite edge $e$.

**Nonedges.** For a nonedge $ij$ with $c$ common mesh neighbors, let $h$ count the common neighbors lost after weak edges are removed. Charge
$$
\min_{0\le h\le c,\ t\in I(c,h)}(K_{ij}(t)-h q_{ij}).
$$
With $u=c-h$, the interval upper endpoint is $.115,.435,.475$ according as $u=0,1,\ge2$. The lower endpoint is $-1$ for $c=0$. Otherwise it is the larger of $2u a^2/(1+(u-1)b)-1$ and $2(ua+h\cdot.334978)^2/[c(1+(c-1)b)]-1$, by the two common-neighbor sums in the family comparison.

**Faces.** Assign an unrestricted $\lambda_i$ to each vertex and a nonnegative $\mu_e$ to each mesh edge. Let $s_{F,e}$ be opposite signs on the two faces at $e$. Choose a polynomial $Q_e$ of degree at most four and a scalar $c_e$. On face $F$ take the minimum over the all-strong box and each allowed one-weak box of
$$
\begin{aligned}
 &\sum_{e\subset F}\left(\tfrac12 K_e(t_e)
    +s_{F,e}\big(Q_e(t_e)+c_e\,1_{e\in W}\big)\right)
 +\sum_{i\in F}\lambda_i\theta_{F,i}\\
 &\quad -1_{\text{one weak edge}}\left(
 \tfrac12(p_{A\to B}+p_{B\to A})+q_{AC}+q_{BC}+z_{C,AB}
 +\mu_{AB}(\alpha+\beta-\gamma)\right),
\end{aligned}
$$
where $AB$ denotes the weak edge when present. Its other two sides are strong. Each strong edge loses one common contact for each incident face containing a weak rim. A weak edge loses neither of its two common contacts. These facts account for the $q$ terms on the mesh edges, including when both faces at a strong edge have a weak rim.

**Stars.** Set $v_i=1_{d_i\in\{4,7\}}$. Use nonnegative prices $A_0,B_0,C_0$. Minimize
$$
\sum_{j\in W_i} p_{i\to j}+
\sum_{\substack{\{j,k\}\subset N_T(i)\\ \{j,k\}\cap W_i\ne\varnothing}}q_{jk}
+\sum_{e\in R_i}z_{i,e}
+A_0v_i+(C_0-B_0)r_i .
$$
Here $4\le d_i\le7$. The weak spokes end at vertices of completed degree above four and form an independent set in the link. Eligible opposite edges have two strong spokes and neither endpoint has completed degree four. For each fixed spoke set, keep the most negative eligible opposite prices up to the remaining sector capacity.

Sum these minima, add $w B-\sum_\ell\operatorname{tr}Z_\ell$ and subtract
$$
2\pi\sum_i\lambda_i +5 A_0-2B_0+12C_0 .
$$
To verify the lower bound, take the actual states in all minima. The two polynomial shares on each edge cancel. The face angles sum to $2\pi$ at each vertex. Every directed price, lost common-neighbor price and rim price cancels. The remaining star terms are nonpositive since $\sum v_i\le5$ and $2\le\sum r_i\le12$. The Delaunay contribution is nonpositive by the identity above. Independent minimization can only decrease this lower bound.

## Exact verification

Run `bash replay.sh` here after [the preceding pass](../global/). It uses the original zero-based rows of [weak-open.g6](../../families/weak-open.g6) specified by [indices.txt](../global/indices.txt). If needed, the replay regenerates the stationary polynomial and univariate tables through `../global/exact.py --exact`. It checks all input digests before verifying `witnesses.xz`. It checks the ordered complement against `left.txt`. Numerical optimization is unnecessary for acceptance.

The first-pass witnesses may omit 120 rim prices and 60 Delaunay multipliers, interpreted as zeros. Each record starts with a little-endian 16-bit index, a 16-bit numerator of $w$ in units $2^{-8}$ and a one-byte mode. It stores 792 signed 16-bit factor entries in units $2^{-15}$, then the signed prices in units $2^{-30}$. Mode bit zero appends the 180 optional prices. Mode bit one changes price storage from signed 32-bit to signed 64-bit. The factor ranks are $12,5,5,3,3,4,4$. Price order follows `certify.cpp`, with the three global prices after the 120 directed and 231 common-neighbor prices, then 22 angular prices and five transfer coefficients on each of the 60 edges.

### Tensor bounds

Nonedge comparisons use the [preceding univariate lower tables](../global/exact.py). For face comparisons, `domains.py` uses degree-five tensor interpolation on equally spaced nodes. Each strong axis has eight subintervals, the weak axis six and each rim axis twelve. This gives 512 cells for a strong face and 864 for a fixed choice of weak edge. A cyclic permutation puts that edge first.

Here is the error estimate for an angle $\theta(x,y,z)$ opposite the side of product $x$. On both boxes $\Delta$ is positive, as checked at the corners using separate concavity. We have
$$
\partial_x\theta=-\frac1{\sqrt\Delta},\qquad
\partial_y\theta=\frac{z-xy}{(1-y^2)\sqrt\Delta}.
$$
With $\delta$ a lower bound for $\Delta$ and $M$ an upper bound for the absolute values of $x-yz$ and its cyclic variants, the absolute Taylor coefficients of $\Delta^{-1/2}$ in any one coordinate are bounded by
$$
r_0\ge1/\sqrt\delta,\qquad
r_j=\frac{(2j-1)M r_{j-1}+(j-1)r_{j-2}}{j\delta}.
$$
This follows by differentiating $\Delta^{-1/2}$ and comparing coefficients in $\Delta(\Delta^{-1/2})'=(x-yz)\Delta^{-1/2}$. The term of negative index is zero. For $(1-y^2)^{-1}$ use $s_0=1/(1-b^2)$ and $s_j=(2b s_{j-1}+s_{j-2})/(1-b^2)$. With $t=r*s$ denoting convolution, the sixth derivative divided by $6!$ is bounded by $\max(r_5,M t_5+b t_4)/6$.

On $[-1,1]$ the nodal product is bounded in absolute value by $.07$ and the sum of absolute Lagrange basis values by $L=3.2$, as checked by univariate Bernstein subdivision. The interpolation loss is thus bounded by the sixth derivative estimate times $.07$ times the sixth power of the half-width, multiplied by $1+L+L^2$ for three successive interpolations. The analogous one-dimensional derivative estimates cover $f$ and $-2P_\ell$. The transfer polynomials are exact at degree five. For the stationary polynomial, translate to the cell midpoint, truncate after degree five, and deduct the sum of the absolute omitted coefficients times the corresponding powers of the radius.

Arb encloses the interpolation inputs to one unit of $2^{-60}$. The exact inverse of the Bernstein evaluation matrix converts each axis. The checked row-sum norm cubed times $2^{26}$ is below $2^{60}$. Conversion and subsequent flooring therefore cost less than two units of $2^{-26}$ per coefficient. Including interpolation errors the checker allows 1,100 units on angles, four on the radial quantities and two on the polynomial transfer basis.

### Integer comparisons

The C++ verifier works in units $2^{-56}$ on the doubled comparison. It minimizes each angular tensor by lower Bernstein coefficients and midpoint subdivision, rounding children down. A running minimum of corner coefficients can only decrease. A cell pruned when its lower bound reaches this running value less a tolerance therefore meets the final value less the same tolerance. At the depth limit the actual coefficient minimum is retained.

Each face-axis table coefficient has absolute value at most four in real units. The verifier bounds the absolute sum of Legendre factors' pair coefficients by two, the transfer coefficient norm by $1/4$, the absolute adjusted angle multiplier by $1/4$ before doubling, and the weighted stationary polynomial by $6/4$. Thus before scalar corrections the assembled tensor is bounded in absolute value by $3(4+8+2+1.5+2)=52.5$. Midpoint sums fit signed 64-bit integers. The nonedge scalar price correction has magnitude at most $8\cdot4$. The wide totals and scalar corrections use signed 128-bit arithmetic. A positive final integer score is rounded down to units of $2^{-42}$ and tested against the rational ceiling.

The face-angle interpolation follows the corresponding [all-contact calculation](../strong/angles.py). The weak-rim states and degree-five test use the [ring approach](../spectral/). The search programs under `search/` adapt the original family optimizer. Only the exact tables, the C++ integer bound and the coverage checks are needed here.
