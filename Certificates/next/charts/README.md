# Comparing the two sides of each edge in one coordinate system

The [integer result](store.log) excludes 5,365 of the 5,726 weak families left by the [stationary pass](../global/README.md). [open.g6](open.g6) contains 361 survivors. The added inequality in this pass applies to any geometric realization of the [completed mesh](../../maps/GEOMETRY.md) satisfying the established restrictions. It uses no equilibrium equations.

## Coupling two faces without a five-variable polynomial

Fix an edge $AB$ and the opposite vertices $C,D$ of its two faces. These are distinct and nonadjacent in the triangulation. A separating triangle would otherwise occur, since the four vertices would form a tetrahedral triangulation with no space for any others. Orient $A,B$ by increasing label and take $C$ from the first incident face in lexicographic order. Write $t=A\cdot B$, $u=A\cdot C$, $v=B\cdot C$ and $z=C\cdot D$. Use the orthonormal basis
$$
 \frac{A+B}{\sqrt{2+2t}},\quad \frac{A-B}{\sqrt{2-2t}},\quad n
$$
where the normal $n$ points towards $C$. The two incident faces are on opposite sides of the plane of the great circle through the edge. For $\Delta=1+2tuv-t^2-u^2-v^2$ the coordinates are therefore
$$
 r_C=\left(\frac{u+v}{\sqrt{2+2t}},\frac{u-v}{\sqrt{2-2t}},\sqrt{\frac{\Delta}{1-t^2}}\right),
 \qquad r_D=(s_D,p_D,-g_D)
$$
where the positive-height formula for $C$ gives $(s_D,p_D,g_D)$ after replacing $C$ by $D$.

For arbitrary vectors $a_e,b_e\in\mathbb R^3$, Cauchy–Schwarz gives
$$
 a_e\cdot(r_C+r_D)+b_e\cdot(r_C-r_D)
 -\|a_e\|\sqrt{2+2z}-\|b_e\|\sqrt{2-2z}\le 0. \tag{1}
$$
This separates into two functions of three products and a single function of one product. At any fixed realization, the choices parallel to $r_C+r_D$ and $r_C-r_D$ attain equality. The three vector components and the two independent signs in (1) are relevant. In particular the coefficient on the positive third coordinate is $a_3+b_3$ on the first face and $-a_3+b_3$ on the second.

## Angles and the choice of diagonal

Let $\alpha,\beta,\gamma$ be the spherical angles at $A,B,C$. With $t$ opposite $\gamma$,
$$
 \gamma=\arccos((t-uv)/\sqrt{(1-u^2)(1-v^2)}).
$$
All mesh faces occupy their short convex triangles. For each vertex $i$ we may add $\lambda_i(\sum_{F\ni i}\theta_{Fi}-2\pi)=0$. For a weak edge we also have
$$\sum_{F\supset AB}(\alpha_F+\beta_F-\gamma_F)\ge 0. \tag{2}$$
Indeed, writing $E_F=\alpha+\beta+\gamma-\pi$, the half-area formula gives $\tan(E_F/2)=\sqrt\Delta/(1+t+u+v)$ with $0<E_F<\pi$. This follows by the spherical cosine rule and half-angle identities. For $\chi=\gamma-E_F/2$, subtracting the two angles gives positive sine and
$$\cot\chi=(1+t-u-v)/\sqrt\Delta.$$
In detail the two numerators for cosine and sine, after removing a common positive denominator, are $(1+u)(1+v)(1+t-u-v)$ and $(1+u)(1+v)\sqrt\Delta$. The [slope](../../maps/GEOMETRY.md) is $\sqrt{(1-t)/2}\cot\chi$ on either face. Thus the Delaunay choice forces $\cot\chi_C+\cot\chi_D\ge0$, or equivalently $\chi_C+\chi_D\le\pi$ since both angles lie in $(0,\pi)$. Substitution gives (2). The bound includes ties. We subtract a nonnegative multiple of (2) only at a weak side.

## Accounting

Start with $-\sum_k\operatorname{tr}Z_k$ and the [labelled Legendre residual](../../sieve/README.md) $R_{ij}=f(t_{ij})-2\sum_k(Z_k)_{ij}P_k(t_{ij})$, using orders one through seven. Add (1), the angle terms, the [star and pair prices](../../families/README.md) and their three global penalties. The following independent minima give a lower bound.

* Each nonedge receives its whole residual, all negative square roots from (1), and $-q_{ij}h$ for its possible lost common neighbors. Use the same nonedge intervals as in the family check.
* Each star has the original family cost, with no change to the directed prices.
* On an all-strong face use $[.475,.795]^3$. For a face with one weak edge rotate it to the first position and use $[.334978,.475]\times[.515,.795]^2$. Exclude a weak edge meeting a degree-four vertex. Include half of each edge residual, the signed coordinates, the angles and the diagonal term. A weak edge incurs $-(p_{ij}+p_{ji})/2$ on each incident face. Its two rim edges each incur $-q$ on this face.
* An arbitrary combination of the first four nonconstant Chebyshev polynomials of $(t-.565)/.23$, plus a weak-only constant, is transferred between the two occurrences of each edge with opposite signs.

For a consistent marking, each lost common neighbor of a mesh edge corresponds to exactly one face in which another side is weak. No triangle has two weak sides. The $q$ terms therefore cancel with the star prices even on a rim edge bordering two weak faces. All transfers cancel and all terms in (1) and the negative multiples of (2) are nonpositive. This proves the claimed lower bound. In the actual integer checker the entire expression is doubled.

## Certified functions of three variables

[domain.py](domain.py) and [lengths.py](lengths.py) build the tables afresh. Split a strong axis into eight equal segments, a weak axis into six and a rim axis into twelve. This gives 512 and 864 boxes respectively. In each, interpolate in the tensor product of six equally spaced nodes per axis, including the endpoints. Polynomial estimates on the whole closed box follow by Bernstein conversion. The following details justify the errors measured in units $2^{-26}$.

On either original box, $\delta=\min\Delta>0$ follows from the corners by separate concavity. Bound $|t-uv|$ and the two permutations by their largest corner value $M$. A majorant for the Taylor coefficients of $1/\sqrt\Delta$ in any one coordinate is
$$
 r_0\ge 1/\sqrt\delta,\qquad
 r_j=\frac{(2j-1)M r_{j-1}+(j-1)r_{j-2}}{j\delta}
$$
with negative subscripts zero. This follows by expanding $(\delta-2Ms-s^2)^{-1/2}$. Replace $(\delta,M)$ by $(1-.795^2,.795)$ to majorize the inverse square root in the denominator of $g$. For $\sqrt\Delta$ itself use $z_0=1$, $z_j=(M r_{j-1}+r_{j-2})/j$, by differentiating. The sixth coefficient of their convolution bounds the pure sixth derivative of $g$ divided by $6!$. For the other two coordinates the only nontrivial pure sixth derivative comes from the one inverse square root. A common bound is $2(8/5)\binom{12}{6}/(4^6(1-.795)^6)$.

For the angles, use $\gamma_t=-1/\sqrt\Delta$ and $\gamma_u=(v-tu)/((1-u^2)\sqrt\Delta)$. Majorize the second factor by expanding $(1-.795^2-2(.795)s-s^2)^{-1}$. On $[-1,1]$ the sum of absolute Lagrange basis functions is at most 3.2 and the absolute product of nodal differences at most .07, checked by exact subdivision. Telescoping the three interpolation operators gives the common multiplier
$$ (1+3.2+3.2^2)\,.07\,(w/2)^6 $$
for a maximum segment width $w$. For one-variable functions omit the telescoping factor.

Arb at 120 bits encloses each sampled value within one unit of an integer at scale $2^{60}$. The exact inverse Bernstein evaluation matrix has maximum absolute row sum small enough that even its cube times $2^{-60}$ is below $2^{-26}$. Flooring costs one more unit. The budgets are 810 for each coordinate, 1,100 for each angle, 4 per univariate coefficient and 2 for $\pi$. The coordinate allowance also covers the sign used when exchanging the two rim arguments. No numerical optimizer is involved in these bounds.

For the nonedges use the [positive chord ratios](../global/README.md). For $y=4-r^2$ and $y=r^2$ take rational $c>0$ near the midpoint square root, separately on each segment. The majorant $\sqrt y\le(c^2+y)/(2c)$ follows by squaring the difference of the roots. Multiply by $r$ before converting to the common Bernstein basis, and round each ratio upward. The norm in (1) is rounded up by integer bisection. The checker verifies nonnegativity and magnitude limits.

## Integer replay

[check.cpp](check.cpp) first screens boxes by the separate extrema of each coefficient array. It forms the joint Bernstein tensor only in boxes still capable of lowering the current target. Each recursive midpoint average is rounded down. The target only decreases. At depth 21 the actual least coefficient is charged. The final bound is the lesser of the final target and all charged coefficients. A tolerance can only decrease this lower bound.

The scale is $2^{56}$ for twice the energy. The sum of the absolute Gram multipliers over the seven orders is at most 2 per pair. The share coefficient sum per edge is at most $1/4$. The contact table entries have magnitude at most 2, the joint entries at most 4, and the twelve signed face coefficients have absolute sum at most 6. Thus each tensor entry has magnitude at most $(3(2+4+1)+24)2^{56}$ and adding two for subdivision fits signed 64 bits. Norm totals on each nonedge are each at most 1, with table entries bounded by 4, giving ample room there as well. Totals and squared norms use signed 128-bit arithmetic. Integer division rounds the final positive bound down in units $2^{-42}$. [store.py](store.py) requires a strict comparison on every consumed witness and verifies the exact remaining stream.

Run `bash next/charts/replay.sh` after the stationary pass. Only the ordinary univariate tables from that pass are used. The checker is called with weight zero on the stationary pair correction.
