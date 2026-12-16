# Oriented local states for the weak-diagonal families

The input labels are zero-based rows of [weak-open.g6](../../families/weak-open.g6). The [first global comparison](../global/) supplies [indices.txt](../global/indices.txt). Each row represents a completed triangulation $T$, and the comparison must cover all admissible **nonempty** subsets of added diagonals in that triangulation.

The test retains the [family comparison](../../families/README.md) with its product intervals and the same degree-seven Legendre matrices. A strong edge now records which neighboring edge is weak on either of its incident faces. An additional constraint couples each weak diagonal to its two incident triangles. This permits testing the choice of diagonal in the [geometric completion](../../maps/GEOMETRY.md) without listing the actual contact graphs.

## Verified reduction

The [integer replay](replay.log) removes 3,013 of 5,726 weak-diagonal families. It leaves [2,713 indices](left.txt). The initial search supplied 2,807 certificates, and a longer search supplied 206 more. The least accepted lower bound is $814903248985897/2^{42}>185.287536150$. Rebuilding the checker and replaying the complete archive on Worldstream took 9.93 seconds with the shared tables already available.

This is an optional prefilter. The separate [chart comparison](../charts/) passed all 3,013 of these cases in the same input stream. A proof that uses the chart comparison on every input can omit this directory. The useful new geometric restrictions are given below.

## Incidences at degree five

The bounds for vertices of degrees six and seven carry over from the completion proof. At a vertex of true degree five, at most **three** incident sectors can be quadrilaterals. Let
$$
 a=.475,\qquad b=.795,\qquad r=.515,\qquad s=.626.
$$
The product of a spoke bordering at least one quadrilateral is at least $r$. For a spoke bordering two it is at least $s$. This follows from the one- and zero-common-contact tests and the fact that contact triangles are facial.

For a sector whose adjacent spokes have products $u,v$, let
$$
 A(t,u,v)=\arccos\frac{t-uv}{\sqrt{(1-u^2)(1-v^2)}}.
$$
The sector angle is at least this quantity when the opposite product is at most $t$. This is the unsigned spherical angle, so a reflex sector is covered as well. If the sector is quadrilateral take $t=a$ because the opposite pair is a noncontact. The cosine derivative in $u$ has the sign of $tu-v$, hence the angle increases on the required spoke rectangle. For a triangle take $t=b$. The maximum cosine occurs at a corner by checking each variable in turn.

Five quadrilateral sectors require at least $5A(a,s,s)>2\pi$. In the case of four, three spokes border two quadrilaterals. The five sectors require at least
$$
 2A(a,r,s)+2A(a,s,s)+\min_{u,v\in\{r,b\}}A(b,u,v)>2\pi .
$$
The least excess in the second test exceeds 0.0005606 radians. The ball-arithmetic checks are in [geometry.py](geometry.py).

## Four inequalities on one quadrilateral

Let $AB$ be the inserted weak diagonal, $C,D$ its opposite corners, $x=A\cdot B$, $y=C\cdot D$, and $R=(A+B)\cdot(C+D)$, the sum of all four rim products. The inputs are $h=.817$, $l=2h^2-1=.334978$, $l\le x\le a$, and each rim product lies in $[r,b]$.

**1. Delaunay inequality.** Put $q=\sqrt{(1+x)/2}$, $m=(A+B)/(2q)$, and use the orthonormal coordinates in the directions $m,A-B$, and the unit normal toward $C$. Write the coordinates of $C,D$ as $(u,p,z)$, $(v,p',-w)$, with $z,w>0$. By the two slopes in the completion proof,
$$
 (q-u)w+(q-v)z\ge0,\qquad
 u+v-2q\le\frac{(u-v)(z-w)}{z+w}.
$$
If the left side is positive, exchange the two corners if needed to arrange $u>v$, so $z>w$ and $v\le q$. We have $h\le q<.86$ and
$$
 |p|,|p'|\le (b-r)/\sqrt{2-2a}<.274,\qquad
 w^2\ge 1-(1+a)/2-.274^2>.43^2.
$$
With $d=u-v$, the right side equals
$$
 \frac{d((p')^2-p^2)-d^2(u+v)}{(z+w)^2}
 \le \frac{.274^4}{4(2h)(2\cdot .43)^2}.
$$
Multiplication by $2q$ bounds the excess by less than $1/256$, proving
$$
 D_{AB}=513/256+2x-R\ge0 .
$$

**2. Opposite diagonal lower bound.** Expanding $\|A+B-C-D\|^2/2$ gives $2+x+y-R\ge0$.

**3. Incident triangle bounds.** The shifted face Gram condition, applied to the sum of the two endpoint columns and the third column, gives
$$
 ((A+B)\cdot C-2h^2)^2\le 2(1-h^2)(x-l).
$$
Use $\sqrt{2(1-h^2)(x-l)}\le4(x-l)+(1-h^2)/8$. Thus
$$
 4x+19/512-(A+B)\cdot C\ge0,
$$
and the same holds for $D$.

**4. Opposite diagonal upper bound.** The point $P=(w C+z D)/(w+z)$ is in the plane spanned by $A,B$. The slope inequality gives $m\cdot P\le q$. Set $j=A\cdot P$, $k=B\cdot P$, so $r\le j,k\le b$, $j+k\le1+x$. Since the midpoint minimizes squared norm on segment $CD$,
$$
 y\le2\|P\|^2-1=\frac{(j+k)^2}{1+x}+\frac{(j-k)^2}{1-x}-1
 \le 9/32+(15/32)x.
$$
For fixed $x$, the middle expression is convex in $(j,k)$. The vertices of the clipped rectangle up to interchange are $(r,r),(r,b),(b,1+x-b)$ since $r+b<1+l$ and $2b>1+a$. On each vertex path it is convex in $x$ by the convexity of a squared affine function divided by a positive affine function. Check the two endpoints. The exact scalar checks for all four inequalities are included in [geometry.py](geometry.py).

## States at vertices and pairs

The [earlier notation](../../families/README.md) includes $W_i$, the set of neighbors joined to $i$ by weak spokes, $r_i=|W_i|$, the original degree $d_i$, and the number $h_{ij}$ of common neighbors of a pair lost in deleting the weak diagonals. The following finite choices are overestimates of the actual possibilities.

* At vertex $i$, choose the weak spokes as before. Also choose a subset $L_i$ of the edges in the link of $i$, restricted to edges with both endpoints outside $W_i$ and of completed degree above four. These are the weak edges opposite $i$ in mesh triangles. Every quadrilateral sector around $i$ contributes exactly one weak spoke or one weak link. Keep only states with $r_i+|L_i|\le 4,3,3,1$ for true degrees $4,5,6,7$ respectively. For any strong spoke $ij$, its two adjacent faces determine $h_{ij}$ exactly in this state. Count the neighbors of $j$ in $W_i$ plus the edges of $L_i$ touching $j$.
* At a strong edge $ij$ take the two common mesh neighbors. For each of these faces independently choose either no weak edge or one of its other two edges as weak. The number of faces declaring such an edge equals $h_{ij}$. At a weak edge no such additional weak neighbor is allowed. All four rim sides are strong.
* At a mesh nonedge $CD$, choose $h_{CD}$ as before. Further choose a matching among the edges joining its common mesh neighbors, using at most $c-h_{CD}$ of these vertices for $c$ common mesh neighbors. These are the weak diagonals opposite $CD$. Each listed diagonal has two surviving common contacts. To see disjointness, suppose two distinct diagonals $AB,AB'$ are both opposite $CD$. Then the link at $A$ contains the cycle $C,B,D,B',C$. This link is itself a simple cycle because all mesh triangles are facial. It has length four and so no spoke at $A$ can be weak. This contradiction proves the matching condition.

The checker confirms that every input mesh has maximum degree eight, at most four common neighbors per pair, two per edge, and sixty edges. Bounds on these quantities in this test apply only to the already enumerated records.

## The lower bound

Let $U=185.287536150$. Use the [stationary estimate](../../spectral/README.md) **before** its spectral step. For each mesh it gives a constant $B$ and polynomials $p_v(t)$ with
$$
 B+\sum_{i<j}p_{v_{ij}}(t_{ij})\le E-U\le0.
$$
The type $v$ uses completed degrees and common-neighbor counts. Take a nonnegative multiplier $\lambda$ on this whole expression and a nonnegative multiplier on each geometric inequality for every weak diagonal. Use separate multipliers for its two incident triangles. For each order $1\le k\le7$, take a positive semidefinite matrix $Z_k$ on the 22 labels. Write $P_k[\Gamma]$ for the matrix of Legendre polynomials of the Gram entries. Form
$$
\begin{aligned}
 &E+\lambda\left(B+\sum_{i<j}p_{v_{ij}}(t_{ij})\right)
 -\sum_k\langle Z_k,P_k[\Gamma]\rangle\\
 &\quad-\sum_{e\text{ weak}}\bigg(\mu_e D_e+\gamma_e(2+x_e+y_e-R_e)\\
 &\quad\qquad+\sum_{z=C,D}\beta_{e,z}(4x_e+19/512-(A+B)\cdot z)\\
 &\quad\qquad+\chi_e(9/32+(15/32)x_e-y_e)\bigg).
\end{aligned}
$$
Here $A,B,C,D$ in the inner sum denote the four corners for that edge. The displayed expression is at most $E$. Each occurrence of $x_e,y_e$ or a rim product is now paid by its corresponding pair. The expanded oriented pair states identify the relevant multipliers.

Prices are arbitrary signed reals. Each occurrence of the following event is charged in one state and credited in another.

| Price offsets, zero-based | Event | Subtract in | Add in |
|---|---|---|---|
| 0–119 | Directed weak spoke | Edge | Endpoint |
| 120–350 | Lost common neighbor | Pair | Center where either spoke was lost |
| 351–590 | Directed strong edge with one or two weak neighboring faces | Edge | Endpoint |
| 591–710 | Weak link opposite a given vertex | Weak edge | Opposite vertex |
| 711–950 | A named weak edge shares a face with a strong edge | Strong edge | Weak edge |
| 951–1010 | Weak diagonal opposite a given nonedge | Weak edge | Nonedge |

Every event cancels in an actual assignment. The next 300 prices are the nonnegative geometry multipliers in the order $\mu,\gamma,\beta,\chi$. The final three prices enforce the global restrictions exactly as in the earlier family comparison, adding a nonpositive linear combination of defect and weak-edge counts.

Minimize the resulting cost independently at every pair and at every vertex. The true assignment is eligible for all those choices at once. Therefore the sum of those minima plus the constant terms is a lower bound for $E$ under the closed assumptions. A strict value above $U$ excludes the mesh's entire weak family.

## Exact verification

[checkt.cpp](checkt.cpp) evaluates all the minima. The coefficients of the univariate Legendre comparison and the extra polynomial use the same [exact Bernstein intervals](../global/exact.py) on 32 chord subintervals. Each geometric expression is affine in the products, so a change of slope is a change in the coefficient of $P_1(t)=t$. Negative coefficients receive an extra unit of rounding allowance in the tabulated term. The scales are

| Quantity | Unit |
|---|---:|
| Legendre factors | $2^{-15}$ |
| Signed prices and global multipliers | $2^{-30}$ |
| Geometry multipliers | $2^{-21}$ |
| Multiplier on the stationary estimate | $2^{-16}$ |
| Polynomial and base table | $2^{-40}$ |
| Legendre ratio table | $2^{-26}$ |
| Accumulator | $2^{-56}$ |
| Final downward-rounded lower bound | $2^{-42}$ |

The geometry scale makes all affine coefficient changes exact in units of $2^{-30}$, including the factor two in the Legendre expansion. The checked coefficient norm including the potential is below $2^{34}$. With absolute table entries at most $2^{28}$ the integer Legendre rows fit signed 64 bits. The extra polynomial uses signed 128-bit multiplication, with coefficient at most $32\cdot2^{16}$ and table entries below $2^{45}$. Prices are checked at magnitude at most 16. A vertex has at most eight spokes and eight links, with at most 28 unordered neighbor pairs. Its price totals in units of $2^{-30}$ fit signed 64 bits. Pair minima outside the signed 64-bit range return failure. Signed 128 bits suffice for the sum over all pairs and vertices and the trace correction.

The discovery code uses smooth numerical optimization, including an independently adjusted weight $\lambda$ for each mesh. The stored certificates contain only integer data for the exact checker. Replaying a proof needs no numerical optimization.

## Replay and file format

From this directory run `bash replay.sh` after the [global table construction](../global/exact.py). The shared files `basis.bin`, `index.bin` and `poly.bin` are read from `../global`. The replay checks the hashes of these tables, the input graph stream and its selected index list. It requires a little-endian system with a C++20 compiler supporting signed 128-bit arithmetic, Python, NumPy and python-flint.

The [compressed archive](proof.xz) consists of fixed-length records in input order. Each record is 6,846 bytes. It starts with an unsigned 16-bit mesh index and an unsigned 32-bit weight on the stationary estimate. Next come 792 signed 16-bit Legendre factor entries, then 1,314 signed 32-bit prices and multipliers in the order above. Each field uses the indicated unit. The [replay](witness.py) verifies the inequality for every record, checks complete consumption, and compares the missing indices byte for byte with [left.txt](left.txt). The compressed records are sufficient even if the optimizer produces different proposals on another platform.

To repeat discovery use the twelve warm-start files `../global/runs/3-partXX.bin` and the exported `../global/poly.json` from the first global calculation. Then run

```sh
bash build.sh --proposal
bash store.sh
bash retry.sh
```

The two searches use 900 and 2,550 L-BFGS iterations respectively, with early exit. Each performs a complete integer check before saving a witness. The first writes `first.xz` and the intermediate list `stored.txt`. The second reads these results, writes `merged.xz` and checks the new list `final-left.txt`. Search results can overlap the exclusions in other passes. To combine several tests on the same initial input, intersect the surviving index sets.

The two [discovery](store.log) [logs](retry.log) preserve the original staging names. The first log's `proof.xz` is the intermediate archive now called `first.xz`. The shipped `proof.xz` and `left.txt` correspond to `merged.xz` and `final-left.txt` in the second log.
