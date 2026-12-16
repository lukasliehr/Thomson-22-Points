# The reference completion with at least one inserted edge

Use `python3 -B next/candidate/check.py` from the `Certificates` directory. The exact
checker uses Python 3.10 or later and `gmpy2`. It only reads the factor
files, the [adjacency and group](../../local/graph.json) and the [orbit
cover](../../families/four.json). The number of the first occupied orbit
can be passed on the command line to run just that certificate.

## Verified results

Each strict lower bound exceeds the trial upper bound $185.287536150$.
The table reports the [rational replay](replay.log) rounded down.

| Case | First occupied weak orbit | Degree | Witness bytes | Lower bound |
|---:|:---:|---:|---:|---:|
| 2 | $(1,14)$ | 10 | [1,739,200](case2.xz) | 185.2964017714770072 |
| 3 | $(0,2)$ | 8 | [803,812](case3.xz) | 185.2878042158139328 |
| 4 | $(1,20)$ | 6 | [213,852](case4.xz) | 185.2971940744537429 |

For a shorter archive an [optional angular comparison](optional/README.md)
replaces the degree-ten case-2 certificate by 811,892 bytes, using degree
eight and an additional angle identity. It has a separate replay.

Case 1, the orbit of $(0,5)$, is now proved by a
[degree-twelve witness](../../third/reference/README.md). The new
checker calls this module on the original three cases and passes the
additional file separately to preserve the input to the four-point stage.

## Scope of the calculation

Use the [completion](../../maps/GEOMETRY.md) of the actual contact graph
of a global minimizer. Assume this completion is the reference
triangulation, in the indicated labelling. Call each inserted edge weak.
The four edge orbits, in order, have representatives $(0,5),(1,14),(0,2)$
and $(1,20)$, with sizes $12,12,24,12$. Case $j$ requires a nonempty weak
subset of orbit $j$, allows any weak subset in later orbits, and requires
all earlier orbits strong. The [four-cell cover](../../families/four.py)
uses a marked weakest edge in each orbit. Here even that ordering
restriction within the orbit is unnecessary. The comparison uses the
actual weak designations and the geometric properties of the completion.

## Graph and interval assumptions

Use $a=.475$, $b=.795$, $l=.334978$, $r=.515$, $h=.817$. Strong edges
have products in $[a,b]$ and weak edges in $[l,a]$. There are at most six
weak edges. The contact degree is at least four. A face has at most one
weak side. If one side is weak, both others have products at least $r$.
On each face the Gram matrix $G$ satisfies
$G-h^2\mathbf1\mathbf1^T\succeq0$, and opposite slopes at a weak side
have nonnegative sum. These are consequences of the [contact
bounds](../../structure/README.md) and [geometric completion](../../maps/GEOMETRY.md).
The [Delaunay cut](CUT.md) converts the last property into a quadratic
polynomial inequality.

Let $T$ be the completed mesh. An edge in an orbit that is allowed to
contain weak edges gets lower endpoint $l$, all other edges get $a$.
For a nonedge $ij$ of $T$, the number of common neighbors is zero, one
or two. The upper endpoint is $.115,.435,a$ respectively because the
actual common contacts form a subset. For lower bounds use any $k>0$
common neighbors. If their vector sum is $z$ and the sum of the $2k$
corresponding lower edge endpoints is $d$, then

$$d^2\le((x_i+x_j)\cdot z)^2\le (2+2t_{ij}) k(1+(k-1)b).$$

Use the largest $d$ for each $k$. With exactly one common neighbor of mesh
degree five at least one spoke is strong, so $d$ can also be taken to be
$l+a$. With two common neighbors these are adjacent, as checked on the
graph. The two spokes from each endpoint then lie in a facial triangle.
Their products sum to at least $\min(2a,l+r)=l+r$.
This gives the additional bound $t_{ij}\ge(l+r)^2/(1+b)-1$.

## Orbit averages

The checker verifies the permutations form a group of order 24 preserving
all adjacencies. Take the uniform average over the permutations of an
arbitrary feasible tuple and of its weak designations, permuted together.
The energy is unchanged. The averaged moments for each pair and triple
are identical to those for any of its images under the group, with the
axes permuted accordingly. The coordinates themselves need no symmetry.

Normalize each pair product in its assigned interval to $x\in[-1,1]$.
For each pair representative use the averages of $T_j(x)$ through degree
19, where $T_j$ is the Chebyshev polynomial. For each triple representative
take $x,y,z$ in the order of its three lexicographically sorted pairs.
Use tensor Chebyshev moments through total degree $D$. Pure powers use
the existing pair moments and the constant is one.

For each allowed weak orbit introduce the averages of
$\mathbf1_{\rm weak}T_j(\xi)$ through degree four, with $\xi$ normalized
in $[l,a]$. The zeroth moment $m_e$ is the probability that a particular
edge of that orbit is weak. Thus $|O_j|m_j\ge1$ for the first occupied
orbit, $\sum_e m_e\le6$ over individual edges, and
$\sum_{e\ni i} m_e\le\deg_T(i)-4$. For each face and each possible weak
position add its degree-four tensor moments multiplied by the weak
indicator, sharing the pure moments on the weak side via the affine
change from $\xi$ to $x$. Subtracting these partial moments from the
unconditional face moments gives the moments on all-strong faces, since
at most one side is weak. Each independent variable is an expectation
of a quantity of absolute value at most one.

## Positive forms

In the following tests a moment matrix is the expectation of $w vv^T$
with $w\ge0$, using a vector of tensor Chebyshev polynomials up to the
indicated degree. A state restriction multiplies the weight by its
indicator. The checker uses $T_iT_j=(T_{i+j}+T_{|i-j|})/2$ coordinatewise.

* On each pair use $1\pm x$ and degree nine. On each weak event use
  weight one and degree two in $\xi$, and weights $1\pm\xi$ and degree one.
* On every triple use weight one and degree $D/2$, the six interval
  weights $1\pm x$ etc. and degree $D/2-1$, and the ordinary Gram
  determinant with degree $D/2-2$.
* On every mesh face use the determinant of
  $(G-h^2\mathbf1\mathbf1^T)/(1-h^2)$ and degree $D/2-2$. In each face
  state repeat the determinant test with degree zero, the weight-one
  test with degree two and both endpoint tests on each product with
  degree one. The endpoint weights are four times the distances to the
  correct state endpoints. Those endpoints are $[a,b]$ in the all-strong
  state, $[l,a]$ on the weak edge and $[r,b]$ on each rim side.
* Apply the degree-two inequality in [CUT.md](CUT.md) multiplied by
  the weak indicator and summed over each allowed edge orbit. The checker
  divides by the orbit size. It collects each incident contribution via
  the orbit of the **face**, with its number of distinct images as
  multiplicity. This works even when an orbit occurs twice on a face.

Also use the averaged Legendre matrices $[P_k(t_{ij})]$ for $1\le k\le10$
including their unit diagonals. These are positive semidefinite by the
spherical harmonic addition theorem. At each vertex representative use
the real Gram matrices of the complex numbers
$\zeta_i(j)^k T_p(x_{ij})$, with $\zeta_i(j)$ the tangent projection at
$i$ in an orthonormal frame. Orders run from $0$ to $D/2$ with radial
degrees $0\le p\le D/2-k$. At $k=0$ use just one copy of the constant.
The diagonal angular multiplier is $(1-t_{ij}^2)^k$. At two distinct
endpoints, with $u=t_{ij}, v=t_{iz}, w=t_{jz}$, use
$Q_0=1$, $Q_1=w-uv$ and
$Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}$.
These are real parts of powers of the complex angular inner product.
The average preserves positivity. All these forms are affine in the
specified moments.

## Energy and exact arithmetic

For pair endpoints $L,H$, the potential in its normalized coordinate is
$(2-L-H)^{-1/2}(1-\eta x)^{-1/2}$ with $\eta=(H-L)/(2-L-H)\in(0,1)$.
Truncate the binomial series at degree 99. For $x\ge0$ the tail is
nonnegative, and for $x<0$ the decreasing alternating series has
nonnegative tail after an odd term. The retained sum is positive. Round
the leading factor down at scale $10^{19}$ by integer square root.
Expand each $x^n$ in Chebyshev polynomials by the binomial formula for
$\cos^n\theta$, and replace each $T_j$ above degree 19 by $-1$ since
the coefficients are nonnegative. This gives a rigorous pair minorant.

Sum the minorants with the pair multiplicities. For every tested matrix
$M$ subtract $\langle YY^T,M\rangle$ using the supplied dyadic factor
$Y$, also for scalar tests. The resulting affine polynomial
$B_0+\sum b_j y_j$ in the moment variables is a lower bound for $E$.
The checker computes all coefficients by rational arithmetic and tests
$B_0-\sum|b_j|>185.287536150$. Before this final bound, coefficients of equal mixed moments under the stabilizer of a triple are collected. The factors may be rounded arbitrarily.
The numerical solver is unnecessary for acceptance.
