# Conditioning both triangles on a shared diagonal

The [exact replay](replay.log) excludes two of the [nine weak families](../finish9/README.md) using the joint four-label restrictions below. Every row number in this directory is a zero-based line of [the original weak stream](../families/weak-open.g6).

| Row | Triple degree | Fractional bits | Certified energy lower bound, rounded down |
|---:|---:|---:|---:|
| [5997](proofs/5997.qx) | 4 | 25 | 185.2878573762790740 |
| [10154](proofs/10154.qx) | 4 | 23 | 185.2876201003772003 |

Both bounds exceed $U=185.28753615$. They cover every admissible nonempty set of inserted edges on the corresponding graph. The bounds still exceed $U$ after dropping the requirement of at least one insertion.

From the `Certificates` directory run

```bash
python3 -B geometry/verify.py geometry/proofs/*.qx
```

[verify.py](verify.py) uses the graph decoder, rational arithmetic, and conditional angle checks of [the previous four-label proof](../third/FOUR.md). The [transport](../third/transport.py) checks a digest while unpacking each file. The proof does not use a solver or optimizer log.

## Two restrictions of the same four-label moments

As in the [completion lemma](../maps/GEOMETRY.md), write $a=.475$, $b=.795$, $h=.817$, $l=.334978$ and $r=.515$. For a mesh edge $AB$ let $C,D$ be the opposite vertices of its two incident triangles. Use local indices $0,1,2,3$ for $A,B,C,D$. Set $G_{ij}=x_i\cdot x_j$, with $x_i$ the unit vectors of this patch. Under uniform relabelling of a putative realization and its flags by the verified automorphism group, let $I$ be the indicator that $AB$ is an inserted diagonal. This uses no symmetry assumption on the actual vectors.

For each eligible mesh edge representative and each tensor Chebyshev monomial $p$ through total degree four on its six pair coordinates, use

$$
 M(p)=\mathbb E[p],\qquad J(p)=\mathbb E[I p],\qquad
 S(p)=M(p)-J(p).
$$

The coordinate in each monomial uses the full pair interval. The old unconditional moments supply $M$ for every pair, each face and the other triples through a specified order (two in the stored exclusions). On either of the two faces, $J$ is the existing face moment for that same weak edge. In particular both faces see the same partial moments on $AB$. A monomial involving both $C$ and $D$ can have a new partial variable. No division by a probability occurs, so either state can have zero mass. An ineligible edge uses the [ordinary patch](../third/FOUR.md).

The equations $M(\det G)=J(\det G)=0$ both hold since the vectors are in three dimensions. In each measure eliminate one term of degree four supported on all four labels with nonzero coefficient. Every other independent variable is an expectation of a product of functions bounded by one in absolute value. When a triple or edge is moved to its representative, the checker moves the pair indices and the distinguished weak edge by the same permutation.

## Positivity for each state

Let $v$ be the constant and the six full normalized pair coordinates. Let $u$ contain all tensor Chebyshev monomials through degree two. For the inserted state the interval of $AB$ is $[l,a]$ and all four rim products are in $[r,b]$. For the strong state use $[a,b]$ on $AB$ and the ordinary pair intervals elsewhere. Always use the ordinary interval on $CD$. Denote the six coordinates normalized separately in these state intervals by $z_e$.

For **each** of $J,S$, take the entrywise expectation of the following positive semidefinite matrices, including the state's indicator in the expectation.

$$
 uu^T,\qquad (1-z_e^2)vv^T,\qquad
 K\otimes vv^T,\qquad
 (1\pm z_e)G\otimes vv^T .
$$

Here $K_{ij,kl}=G_{ik}G_{jl}-G_{il}G_{jk}$ is the Gram matrix of $x_i\times x_j$ for $i<j$. Thus all weights are nonnegative and all entries have degree at most four. Each state also gets $\operatorname{adj}(G)_{23}\ge .047$ by the opposite-side argument and the face determinant test of [the four-point derivation](../third/FOUR.md).

## An exact polynomial sign for the chosen diagonal

On the inserted event $AB$ and $CD$ are the two diagonals of a strictly convex spherical quadrilateral. Its projection to the hemisphere chart in the [completion proof](../maps/GEOMETRY.md) has intersecting diagonals. Lifting the two positive barycentric representations of that intersection gives a dependence $\sum_i w_i x_i=0$ with $w_0,w_1<0<w_2,w_3$. The triple $ABC$ is independent. The dependence is unique up to scale and can be normalized to the signed three-by-three minors of the three-by-four matrix of columns $x_i$, up to simultaneous sign. By Cauchy–Binet,
$$
 \operatorname{adj}(G)_{ij}=w_iw_j.
$$

The selected facet $ABC$ has a unit normal $n$ and height $d>h$ with $n\cdot D\le d$. Taking the dot product of the dependence with $n$ gives
$$
 \sum_i w_i=w_3(1-n\cdot D/d)\ge0 .
$$
Consequently for every $i,e$ and both signs the degree-four polynomial
$$
 (1\pm z_e)\,s_i\sum_j\operatorname{adj}(G)_{ij}\ge 0,
 \qquad (s_0,s_1,s_2,s_3)=(-1,-1,1,1)
$$
is valid in $J$. Equality is permitted, including a planar quadrilateral where either diagonal works. The sign of an individual volume never has to be chosen globally.

## Two further tests on the inserted event

Write $x=A\cdot B$, $y=C\cdot D$ and $R=(A+B)\cdot(C+D)$. The [diagonal bounds](../next/spectral/README.md) give
$$
 513/256+2x-R\ge0,\qquad 9/32+(15/32)x-y\ge0 .
$$
Here each slack is multiplied by $vv^T$ and integrated against $J$. For completeness the scalar verifications are included in [verify.py](verify.py).

Use orthonormal directions along $A+B$, $A-B$, and the normal pointing toward $C$. Write $C=(u,p,z)$, $D=(v,p',-w)$, with $z,w>0$ and $q=\sqrt{(1+x)/2}$. The point $P=(wC+zD)/(w+z)$ lies in the span of $A,B$. The supporting-plane condition for $ABC$ gives $P_1\le q$ because $n$ is perpendicular to $A-B$ and has positive first component. Hence
$$
 u+v-2q\le (u-v)(z-w)/(z+w).
$$
If the left side is positive, exchange $C,D$ if needed so $u>v$, $z>w$ and $v\le q$. Then $q<.86$, $|p|,|p'|<.274$ by the rim intervals, and $w>.43$. With $t=u-v$, the right side is at most
$$
 \frac{t(.274)^2-2h t^2}{(z+w)^2}
 \le \frac{(.274)^4}{4(2h)(2\cdot .43)^2}.
$$
Multiply by $2q$ to bound $R-2(1+x)$ by $1/256$.

For the other test put $j=A\cdot P$, $k=B\cdot P$. Then $r\le j,k\le b$ and $j+k\le1+x$. The midpoint minimizes squared norm on $CD$, so
$$
 y\le 2\|P\|^2-1=\frac{(j+k)^2}{1+x}+\frac{(j-k)^2}{1-x}-1 .
$$
At fixed $x$, convexity reduces the upper bound to the vertices $(r,r),(r,b),(b,1+x-b)$ and their interchanges. Each resulting function is convex in $x$ by convexity of squared affine functions divided by positive affine functions. Checking the claimed affine upper bound at $x=l,a$ suffices.

## Computation

The [proposal code](condition.py) builds on the [two-face prototype](../research/proposals/split4.py). The shared weak and strong restrictions, all endpoint-weighted position tests and the supporting-plane signs are implemented separately in the [rational checker](verify.py). It subtracts the contraction of each test with a supplied dyadic positive factor times its transpose. After all substitutions, for a residual $B_0+\sum_j c_j m_j$ the certified bound is $B_0-\sum_j|c_j|$.

On Worldstream, enable the environment in the [handoff](../README.md). To repeat a proposal in a fresh directory, run e.g.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
OUT=$(mktemp -d) D=4 BITS=25 bash geometry/run.sh 5997
OUT=$(mktemp -d) D=4 BITS=23 bash geometry/run.sh 10154
```

Each job uses one solver worker. The script compiles the proposal libraries in the given output directory, exports an uncompressed-list witness in an XZ container and checks it. Accepted witnesses can be packed with `JOBS=1 python3 -B third/transport.py SOURCE DEST`. The [numerical logs](logs) provide provenance. Rounding and the trajectory of a new search can change its outcome.

## Improved lower bounds on open families

The degree-six calculations in [floors](floors) use the same local tests and 25 fractional bits. Each lower bound below drops the penalty for at least one insertion and charges all variable residuals without combining stabilizer images. This follows the [earlier floor calculation](../third/low.py). The bounds are below $U$ and leave these families open.

| Row | Certified lower bound, rounded down |
|---:|---:|
| [262](floors/262.qx) | 185.2738926566961751 |
| [264](floors/264.qx) | 185.2646680913616459 |
| [455](floors/455.qx) | 185.2790636578801262 |

For the exact replay and a sample proposal, respectively, use

```bash
python3 -B geometry/verify.py --floor geometry/floors/*.qx
OUT=$(mktemp -d) D=6 FLOOR=1 BITS=25 bash geometry/run.sh 264
```
