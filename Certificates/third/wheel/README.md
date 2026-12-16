# Signed angle bounds conditioned on the weak edge

These comparisons apply to individual completed meshes on the
[160-row weak list](../../next/weak.txt). Each witness covers every allowed
nonempty set of inserted diagonals for its mesh. We retain the original
zero-based row numbers of [weak-open.g6](../../families/weak-open.g6).

**Five of the 160 meshes are excluded by this comparison alone.** The
[resulting list](left.txt) has 155 meshes. A useful structural consequence
holds for the part of this list with maximum degree at most six.
At most two vertices have degree four. When two are present, their graph
distance is three in twelve meshes and four in mesh 7148. In particular,
two degree-four vertices have disjoint neighborhoods. [The direct graph
check](shape.py) finds exactly four input rows with maximum degree at
most six and a degree-four pair at a distance other than three. The proofs
below remove 10418, 15576 and 15602 from these four. They also exclude
15639, the only mesh of maximum degree at most six with three degree-four
vertices.

| Original row | Degree-four vertices | Optional forms | Bits | Certified lower bound |
|---:|---:|---|---:|---:|
| [10418](proofs/10418.xz) | 2 | None | 22 | 185.2876902516056503 |
| [14095](proofs/14095.xz) | 1 | None | 22 | 185.2876357728865944 |
| [15576](proofs/15576.xz) | 2 | Lost paths and rims | 20 | 185.2881117722531480 |
| [15602](proofs/15602.xz) | 2 | Lost paths | 22 | 185.2877408926026417 |
| [15639](proofs/15639.xz) | 3 | Lost paths and rims | 31 | 185.2883229954668457 |

All use degree six and the `focus` profile. The empty weak set is covered
too, by subtracting the first scalar multiplier as in
[the preceding comparison](../../next/hybrid/README.md).
The counts here always refer to the 160-row input. Combining with another
comparison requires a union of proved indices to count overlaps once.

## Replay

From the `Certificates` directory, using Python 3.10 or later with gmpy2, NumPy
and python-flint, run

```sh
python3 -B third/wheel/replay.py
```

[Replay](replay.py) checks the source digest, the two 160-row snapshots
and their correspondence, then validates all six angular supports,
all witnesses in [proofs](proofs), and the ordered residuals
[left.txt](left.txt) and [left.g6](left.g6). The [log](replay.log)
reports strict lower bounds after all losses rounded down at scale
$10^{16}$. A single row can be checked separately using

```sh
python3 -B third/wheel/engine/check.py third/wheel/proofs/10418.xz 10418
```

## From a wheel to a signed inequality

Use the [completion lemma](../../maps/GEOMETRY.md) with
$a=.475$, $b=.795$, $l=.334978$, $r=.515$, $h=.817$.
The completed graph $T$ triangulates the sphere and every three-cycle
is facial. The contact graph has minimum degree four. In particular,
a vertex of completed degree four must have all four spokes strong.
Its four triangular sectors may individually have a weak opposite edge.
They have total angle $2\pi$.

For a face $F$ at any vertex $i$, denote the product on the opposite
side by $x$ and those on incident sides by $y,z$. Its angle is

$$
\theta_i(F) = \arccos\frac{x-yz}{\sqrt{(1-y^2)(1-z^2)}}.
$$

Introduce the indicator $I_{F,j}$ of each state of a face. State $j=\varnothing$
means that all three products are in $[a,b]$. Otherwise $j$ specifies the
unique weak edge, whose product is in $[l,a]$ with the other sides in
$[r,b]$. The indicators sum to one. For each sign $s\in\{-1,1\}$ we
certify one polynomial $P_{s,k}$ of total degree four for each of the
following three situations. Its arguments are normalized independently
to $[-1,1]$ in the indicated intervals.

| $k$ | Arguments in order | Box |
|---|---|---|
| 0 | opposite, incident, incident | $[a,b]^3$ |
| 1 | weak opposite, incident, incident | $[l,a]\times[r,b]^2$ |
| 2 | weak incident, opposite, other incident | $[l,a]\times[r,b]^2$ |

Each $P_{s,k}$ lies below $s\theta_i(F)$ on its whole box. Write $P_{s,i,F,j}$
for the corresponding polynomial with the above ordering. At every vertex
add the two nonnegative forms

$$
 2\pi_s - \sum_{F\ni i}\sum_j I_{F,j} P_{s,i,F,j}\ge0,
 \qquad \pi_s\ge s\pi.
$$

The rational constants are $\pi_+=3.141592653589794$ and
$\pi_-=-3.141592653589793$, verified by Arb. For every possible weak
edge $e=AB$ also impose

$$
 -\sum_{F=ABC\supset e} I_{F,e}
  (P_{-,A,F,e}+P_{-,B,F,e}+P_{+,C,F,e})\ge0.
$$

Indeed this left side bounds from above the two-face sum of the signed
angles $\alpha+\beta-\gamma$ multiplied by the weak indicator.
The [Delaunay angle identity](../../next/geometry/README.md)
shows this sum is nonnegative. Explicitly, let $E$ be the area of
$ABC$, $t=A\cdot B$, and $\gamma$ the angle opposite $AB$. The slope
used to choose the diagonal is
$\sqrt{(1-t)/2}\cot(\gamma-E/2)$, where $0<\gamma-E/2<\pi$.
Nonnegative slope sum is equivalent to the two corrected angles
summing to at most $\pi$, giving the stated sign.

## The conditional moments

Use the [labelled moment model](../../next/hybrid/README.md)
and its [full derivation](../../next/candidate/README.md).
The [checker](engine/check.py) averages over a verified group of graph
automorphisms. Simultaneously relabel a fixed tuple and its weak flags,
and take the uniform probability measure over its images. This operation
preserves the energy without imposing symmetry on the coordinates.

Each triple has tensor Chebyshev moments through total degree six on its
unconditional intervals. A face additionally has degree-four moments
weighted by each possible weak indicator. The all-strong moments are
the unconditional moments minus these disjoint contributions. Moments
on a weak edge are linked to that same edge in its two incident faces.
[The angular forms](engine/price.py) use exactly these conditional
moments. Rewriting the polynomial from its state box to the full product
coordinates uses the recurrence $T_{j+1}=2x T_j-T_{j-1}$ with rational
coefficients. The moment bound one applies to the actual variables in
the full coordinates, or in the weak coordinate on a weak edge.

For the inequality at a vertex orbit, use each representative face $F$
and each of its corners in that orbit, weighted by
$|\operatorname{Orb}(F)|/|\operatorname{Orb}(i)|$. For an edge orbit use
the same weighting with the edge in the denominator. This counts all
incidences, including repeated occurrences of one orbit in a face.
The expected true angles are invariant under relabelling. The polynomial
minorant at a representative therefore suffices even if two incident
sides are exchanged by the stabilizer.

All other forms, including the quadratic [slope cut](../../next/hybrid/CUT.md),
the Legendre matrices through degree ten, the rooted Gram matrices, and
the pair and triple moment matrices, retain the previous derivation.
The `focus` profile only removes rows and the matching columns of some
rooted matrices. The checker subtracts the contraction of each positive
form with a dyadic matrix $YY^T$ from the pair-energy minorant.
The remaining expression is $B+\sum c_j m_j$ with $|m_j|\le1$.
Acceptance requires $B-\sum|c_j|>185.287536150$ by exact arithmetic.

## Checking all six supports

The [strong coefficients](engine/supports.json) come from the
[all-contact calculation](../../next/strong/README.md).
The four [weak coefficients](engine/weak.json) were fitted independently
in [weak_table.py](engine/weak_table.py). All six sets are verified from
scratch on a tensor grid of eight equal subintervals per axis. In each
cell interpolate in degree five per axis on six equally spaced nodes.

Here are the error bounds used by [angles.py](engine/angles.py) and
[weak_table.py](engine/weak_table.py). Write
$\Delta=1+2xyz-x^2-y^2-z^2$. A lower bound $\delta>0$ comes from the
corners by separate concavity. Bound the three expressions $|x-yz|$ and
cyclic variants by $M$ at the corners using separate affinity before
taking absolute values. For a strong face we can use the whole box,
and for a weak face we use the individual cell. The derivatives satisfy

$$
 \theta_x=-1/\sqrt\Delta,
 \qquad \theta_y=(z-xy)/((1-y^2)\sqrt\Delta).
$$

Majorize absolute one-variable Taylor coefficients of $1/\sqrt\Delta$
and $1/(1-y^2)$ at any point in the cell by the sequences

$$
 R_0\ge 1/\sqrt\delta,\qquad
 R_j=\frac{(2j-1)M R_{j-1}+(j-1)R_{j-2}}{j\delta},
 \qquad
 S_0=\frac1{1-b^2},\qquad
 S_j=\frac{2b S_{j-1}+S_{j-2}}{1-b^2}.
$$

Terms with negative indices are zero. The first recurrence follows from
$\Delta (1/\sqrt\Delta)'=(x-yz)/\sqrt\Delta$ in the $x$ coordinate
and its permutations. For $V=R*S$ the bound on any pure sixth derivative
divided by $6!$ is $K=\max(R_5,M V_5+bV_4)/6$.
Bernstein subdivision verifies on $[-1,1]$ that the six-node product has
absolute value at most $.07$ and the Lagrange basis has sum of absolute
values at most $L=3.2$. The half-width of each physical cell is at most
$.02$. Successive interpolation in the three coordinates therefore costs
at most $.07(.02)^6 K(1+L+L^2)$.

Arb encloses the nodal angles within $2^{-60}$ of the stored dyadics.
The exact inverse Bernstein evaluation matrix in one coordinate has
row-sum norm whose cube times $2^{26}$ is below $2^{60}$. Accounting
for that error and flooring, add two units of $2^{-26}$ to the
interpolation cost. The strong table pays 338 such units in total.
Each polynomial coefficient has denominator $2^{30}$.
[The tensor conversion](engine/theta_support.py) puts each polynomial
in the same Bernstein basis. Every coefficient must be at most the
signed angle coefficient less its error allowance. Nonnegativity and
partition of unity of the Bernstein basis prove the pointwise claim.
The one-dimensional conversion entries have common denominator 320
and numerators bounded by 640. The checker verifies that $640^3$ times
the sum of absolute polynomial numerators fits signed 64-bit arithmetic.
The right sides fit because the angle and error counts are below
$2^{28}$ and $2^{26}$ and conversion multiplies by $16\cdot320^3$.

## Two optional conditional restrictions

A proof with `gates=1` also uses [gate.py](engine/gate.py). Consider a
nonedge $ij$ with $c=1$ or $c=2$ common mesh neighbors. The path through
$k$ is lost if at least one of $ik,jk$ is weak. Only paths with a
weak-eligible spoke can be lost. Let $L$ be their actual number lost.
For each possible $d$, introduce moments $Y_d(p)$ of the pair coordinate
$T_p(x_{ij})$ times $1_{L=d}$ through degree five. They sum to the
ordinary moments. Bound the mean loss count $\sum dY_d(0)$ from above
by the sum of all eligible spoke probabilities and from below by the
sum using one eligible spoke per vulnerable path, for every such choice.
The upper bound is exact if on each path at most one spoke can be weak,
including paths centered at vertices of completed degree at most five.

When two paths can be lost, $Y_2(0)$ is at most the sum of the eligible
spoke probabilities on either path. Also $Y_0(0)$ is at most the strong
probability on any of the four spokes. If the two common neighbors are
adjacent, $Y_0(0)$ is at least the weak probability of that joining
edge since a weak diagonal forces all four rims strong.

For $u=c-d$ surviving common contacts, the [marked bounds](../../structure/README.md)
give the upper product endpoints $.115,.435,.475$ for $u=0,1,2$.
The sum of the $u$ common contacts has squared norm at most
$u(1+(u-1)b)$ and product at least $2ua$ with $x_i+x_j$ in vector
notation. Thus the product of the pair is at least
$2ua^2/(1+(u-1)b)-1$ for $u>0$, with $-1$ valid at zero.
Intersect these intervals with the ordinary pair interval. Use both
distances to the resulting endpoints as weights of the degree-two
moment matrix on $L=d$. All extra independent variables have absolute
value at most one.

A proof with `rims=1` also uses [rim.py](engine/rim.py). On a strong
edge $e$, let $n$ count the adjacent triangles with a weak other edge.
This equals the number of its two common mesh neighbors lost in the
contact graph. The product $t_e$ is bounded below by $a,r,s=.626$
when $n=0,1,2$ respectively. Hence

$$
 t_e\ge a+(r-a)n,\qquad t_e\ge 2r-s+(s-r)n .
$$

Write $x$ for $t_e$ normalized on $[a,b]$. For each of these two
inequalities multiply the slack by $(1\pm x)(1,x)^T(1,x)$.
Assign half the constant-in-$n$ part to each incident face, and the
coefficient of $n$ once to each adjacent face with a weak other edge.
Use only states with $e$ strong. Summing and taking expectations
preserves positive semidefiniteness.

On a weak $e$ multiply the two-face quadratic [slope inequality](../../next/hybrid/CUT.md)
by $(1,\xi)^T(1,\xi)$ and separately by $1-\xi^2$ for the weak
coordinate $\xi$. Also impose the fourth-degree slope inequality
from that derivation. All these forms have degree at most four, and
all weights are common to the two faces at the edge. Orbit incidence
weights are the same as for the angular Delaunay sum.

## Numerical proposals

The numerical search adapts [next/hybrid](../../next/hybrid/README.md).
Build only the proposal kernels with C++17 and install SciPy in addition
to the replay dependencies. For example,

```sh
cd third/wheel/engine
bash build.sh
bash run.sh 10418 focus 6 trial10418
bash run.sh 14095 focus 6 trial14095
GATES=1 PROJECT=1 RIMS=1 bash run.sh 15576 focus 6 trial15576
GATES=1 PROJECT=1 bash run.sh 15602 focus 6 trial15602
GATES=1 PROJECT=1 RIMS=1 bash run.sh 15639 focus 6 trial15639
python3 -B quantize.py trial15576.xz short15576.xz 15576 20
```

The script uses one BLAS thread, a per-process address-space limit of
2,936,012 KiB and 31-bit fractional dyadic factors. The first two examples
took about five minutes each for the numerical proposal on Worldstream
and peaked around 1.2 GiB. If a candidate is found, the same command
compresses the factors to `TAG.xz` and runs the separate checker.
`GATES=1` and `RIMS=1` select the extra restrictions described above.
`PROJECT=1` applies [local QR compression](engine/reduce.py) during the
search. Only the exact original-coordinate checks certify exclusions.

The [proposal logs](logs) include the initial 31-bit checks.
[Quantization](engine/quantize.py) rounds each factor and checks again.
The displayed lower bounds use the distributed factors. The last row
keeps its initial precision. Reproducing the numerical search is unnecessary
for acceptance.
