# The final 59-contact case

The input is [the two-marking list](../sparse22/open.tsv). Here we exclude the first representative. The [companion calculation](../double22/README.md) excludes the second. All vertex labels refer to the original graph6 row 264. See the [complete argument](../../AnalyticArguments/PROOF.md) for how this yields the Thomson minimum.

## What fixing the marking buys

Let $T$ be the completed mesh, $B=(8,15)$, $W=\{B\}$ and $G=T\setminus W$. A contact has product at least $a=.475$. The [earlier result](../sparse22/TWO.md) has decided the status of **every edge**. Thus an edge no longer needs a probability of being inserted or separate moments for different numbers of missing incident triangles. In particular we need no price for the event that at least one edge was inserted.

For each allowed tuple, replace it by the uniform distribution over its relabellings under the subgroup preserving $W$ and **every interval condition** of the case. The expected energy is unchanged. For example, an interval condition on $(3,11)$ alone need not hold on its image $(11,19)$. On such a box we use the trivial subgroup. The subgroup is computed from the actual intervals. The full marking stabilizer can still transport the resulting implication to other boxes.

## Four products and eight inequalities

Use the four products
$$
x=t_{3,11},\quad y=t_{11,19},\quad p=t_{0,6},\quad q=t_{6,13}.
$$
They were selected because the trial moment solutions admitted wide distributions on these edges. No bound on a true configuration is inferred from that observation. The mesh involution
$$
(0\ 13)(1\ 14)(2\ 20)(3\ 19)(4\ 12)(8\ 15)(9\ 21)(10\ 18)
$$
fixes $B$ as an unordered pair. It sends $(x,y,p,q)$ to $(y,x,q,p)$. This gives the following exhaustive decision tree, with all inequalities closed.

1. If $x,y\ge.560$, take the single **hi** comparison.
2. If $x,y\le.560$, compare $p,q$ with $.560$. Take **L06** if both are below or equal, **hh8** if both are above or equal, or **M06** for the mixed case. In the mixed case take $p\le.560\le q$ by the involution.
3. If $x,y$ straddle $.560$, apply the involution if necessary to put $x\le.560\le y$. Take the four ordered choices of $p$ at $.552$ and $q$ at $.581$, giving **mm0** through **mm3**.

This last distinction matters. Having chosen an ordering of $x,y$, one cannot then independently exchange $p,q$. The [arithmetic ledger](ledger.tsv) gives each hypothesis in thousandths and the certified floor. The [grid audit](cells.tsv) independently records a witness image for each elementary closed cell. The 64 cells use just eight verified inequalities.

## The comparison on one box

All steps in this section concern necessary conditions. It is harmless for a box to include tuples that do not realize the indicated marking.

### Intervals

Put $b=.795$, $h=.817$, $\ell=2h^2-1=.334978$ and $r=.515$. Use $[\ell,a]$ for $B$, $[r,b]$ on its four rim sides and $[a,b]$ on other contacts. The [marked-pair inequalities](../structure/README.md) justify the rim bound because a side of a quadrilateral loses a common contact. Intersect the contact intervals with the case restrictions before the next step.

For a nonmesh pair $ij$ count its common neighbors in **the actual contact graph** $G$. For zero, one or at least two such neighbors the upper endpoints are $.115,.435,a$ respectively. For the lower endpoint take any $k$ common neighbors in **the completed mesh** $T$. Let $z$ be their vector sum and let $d$ be the sum of the $2k$ known lower bounds on products from $i,j$ to these neighbors. Then
$$
d^2\le((x_i+x_j)\cdot z)^2\le 2(1+t_{ij})k(1+(k-1)b).
$$
For each $k$ the strongest choice takes the $k$ largest two-edge path sums. Maximize the resulting lower bounds together with $-1$. The second checker loops through the subsets explicitly.

### Energy and nonnegative forms

Write $z_e$ for the affine normalization of a pair interval $[l_e,h_e]$ to $[-1,1]$. With $m=(l_e+h_e)/2$ and $s=(h_e-l_e)/2$,
$$
f(m+sz_e)=(2-2m)^{-1/2}(1-\alpha z_e)^{-1/2},
\qquad \alpha=s/(1-m)<1.
$$
The Taylor polynomial through odd degree 99 is a lower bound, by the positive even derivative of order 100. It is positive throughout this interval, as is also seen for negative arguments by grouping consecutive even and odd terms. Round the prefactor down by an integer square root, expand in Chebyshev polynomials and subtract the sum of the absolute discarded coefficients from the constant. This gives a degree-19 minorant. All moments are expectations of products of Chebyshev polynomials with absolute value at most one. A constant is represented by 1. The energy comparison sums over unordered pairs with their orbit multiplicities.

Use degree $D=6$ in seven tests and $D=8$ in **hh8**. We use the following nonnegative forms.

* **Pairs.** For $v=(T_0,\ldots,T_9)$ on a normalized pair, $(1\pm z_e)vv^T$ is positive semidefinite. The Legendre matrices $[P_j(t_{ik})]_{ik}$ for $1\le j\le10$ are positive semidefinite by the addition formula.
* **Vertices.** At a root $i$ project each mesh neighbor $x_j$ onto the tangent plane and use a complex coordinate $\zeta_j$. For $0\le k\le D/2$ use the real Gram matrix of $\zeta_j^k T_d(z_{ij})$, $0\le d\le D/2-k$. At $k=0$ keep one shared constant. The angular cross terms have initial values $1,w-uv$ and recurrence $R_{k+1}=2(w-uv)R_k-(1-u^2)(1-v^2)R_{k-1}$. Here $u,v$ are spoke products and $w$ is the product between the endpoints. Every required triple has at least two mesh edges.
* **Triples.** Only triples with at least two mesh edges receive their own matrix tests. Take all tensor Chebyshev monomials through total degree $D/2$ for the unweighted Gram, through $D/2-1$ with each endpoint weight, and through $D/2-2$ with the three-point Gram determinant. On a face also use the determinant after subtracting $h^2\mathbf1\mathbf1^T$ and rescaling by $1-h^2$. The [plane-height bound](../maps/GEOMETRY.md) gives its sign.
* **Angles.** At each vertex use both signed degree-four [angle supports](../third/CONDITIONAL.md). On each face use the unique known state and transform its supports onto the current box. On $B$ include the two-face Delaunay sum. The support checks use outward-rounded interval arithmetic and integer polynomial comparisons.
* **Four labels.** For each representative mesh edge take the two incident faces. Use [the four-label test](../third/FOUR.md) on their six pair coordinates. The position Gram and the cross-product Gram are both positive semidefinite. The former is tensored with affine monomial products and weighted by each signed endpoint factor. The latter is tensored with the same monomial products. The opposite-side cofactor is at least $.047$ by the face determinant bounds. On $B$ use the [supporting-plane row sums and diagonal inequalities](../geometry/README.md) on the entire measure. In every patch the four-by-four Gram determinant is identically zero. It eliminates one four-label coefficient. The group transports all pair indices when sharing triple moments.

The fact that the moment matrix tests are necessary is sufficient. There is no assumption that a positive truncated moment sequence has a realizing measure.

### Exact acceptance

For each positive form $H_j$ subtract the contraction $\langle Y_jY_j^T,H_j\rangle/2^{64}$ with the supplied integer matrix $Y_j$. In the resulting lower expression $b_0+\sum_\nu c_\nu m_\nu$, every remaining free moment obeys $|m_\nu|\le1$. Thus
$$
E\ge b_0-\sum_\nu |c_\nu|.
$$
The [verifier](verify.py) reconstructs the polynomials from the graph and the box, verifies the angular supports and charges the residual using rational arithmetic. The smallest of the eight certified values is at least $185.2876450505785061>185.28753615$. This excludes the entire one-insertion case. The two-insertion case uses [degree-17 pair bounds and two additional projection matrices per vertex](../double22/README.md).

## Replay and discovery

Run the following from the `Certificates` directory using the [Worldstream environment](../README.md).

~~~bash
python3 -B finish22/inventory.py
JOBS=4 python3 -Bu finish22/cover.py
python3 -Bu double22/verify.py
JOBS=4 bash replay.sh --direct
~~~

The first command audits the graph action and cut metadata only. The next two check every inequality and the covers. The last uses a separate exact implementation of the moment expansion and integer matrix multiplication. It shares the signed angular tables and underlying geometric facts. The two implementations can choose different pivots for the determinant identity, so their final absolute coefficient charges need not be identical. See the [verification record](VERIFICATION.md).

The checked factors are sufficient for replay. To repeat a numerical proposal, run **bash finish22/repeat.sh hi**, substituting another name from the ledger if desired. The example [reproduction](logs/reproduction.log) obtained the same bytes from a clean solve. The exact test remains necessary on every new export.
