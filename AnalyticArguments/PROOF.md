# The Thomson problem for 22 points

## Result and scope

For $X=(x_0,\ldots,x_{21})$ on the unit sphere in $\mathbb R^3$, put
$$
t_{ij}=x_i\cdot x_j,\qquad
f(t)=(2-2t)^{-1/2},\qquad E(X)=\sum_{i<j} f(t_{ij}).
$$
Collisions have infinite energy. Indices in the proof files start at zero.

**Theorem (computer-assisted).** Subject to the [enumeration and verification assumptions](../Certificates/verification/README.md), the minimum is attained by the following three orbits, with a unique choice of the parameter specified below. All minimizers are congruent under rotations and permutations.

* The six signed coordinate vectors.
* The four vectors $(\pm1,\pm1,\pm1)/\sqrt3$ with positive sign product.
* The twelve signed permutations of $(1,1,s)/\sqrt{2+s^2}$ with negative sign product.

Call the tuple $P(s)$ and let $F(s)=E(P(s))$. Let $s_*$ be the unique root of $F'$ in $[.1996,.1998]$. Then
$$
\begin{aligned}
s_*&=0.199701665176688896565839616761\ldots,\\
E_{22}=F(s_*)&=185.287536149307582043997206980445049436\ldots .
\end{aligned}
$$
The [interval calculation](../Certificates/local/LOCAL.md) checks the two derivative signs enclosing the root and $F''>0$ on the whole indicated interval. It bounds $s_*$ to width $10^{-104}$ and the energy to width $10^{-100}$. All finite decimal cutoffs in the proof are rational.

The proof uses the structural and enumeration results in this project. The last part closes both markings on the remaining graph. A [replay guide](../Certificates/README.md) distinguishes the complete route from the shorter runs that assume earlier reductions.

## 1. Energy of the reference

Write $u=(2+s^2)^{-1/2}$ and $v=1/\sqrt3$. Denote the three orbits by $C,T,S$ in the order listed. Within a row in the table the two lists correspond term by term. They give a short exact formula for $F$, obtained by multiplying $f$ of each product by its multiplicity and summing.

| Pair type | Product values | Multiplicities |
|---|---|---|
| $CC$ | $-1,0$ | $3,12$ |
| $TT$ | $-1/3$ | $6$ |
| $CT$ | $v,-v$ | $12,12$ |
| $CS$ | $u,-u,su,-su$ | $24,24,12,12$ |
| $TS$ | $-(2+s)uv,(2-s)uv,suv$ | $12,12,24$ |
| $SS$, same small coordinate | $(s^2-2)u^2,-s^2u^2$ | $6,12$ |
| $SS$, different small coordinates | $(1+2s)u^2,(1-2s)u^2,-u^2$ | $12,12,24$ |

For instance, on multiplying the signs of two vectors of $S$ componentwise, zero or two signs change. When the small coordinates differ, the three unsigned contributions are $s,s,1$ times $u^2$. The four even sign patterns give the last row. The [spectrum check](../Certificates/finish22/spectrum.py) compares the table with all 231 unordered products at the root. A [second calculation using only integers](../Certificates/verification/reference_interval.py) recovers the orbit multiplicities and repeats the derivative and energy checks by outward rounding.

The orthogonal symmetry group has order 24. The 24 signed permutation matrices with positive product of the three signs preserve $P$. Conversely, in the graph of products above $.475$, the vertices of $S$ have degree five. Those of $C$ and $T$ have degree six, with respectively two and three neighbors of degree six. Thus every symmetry permutes $T$. Since those four points span $\mathbb R^3$, a symmetry is determined by their images.

Put $P=P(s_*)$ and $U=185.28753615$. A minimizer exists by compactness and divergence at collisions. It has $E\le E(P)<U$ and satisfies the unrestricted tangent force equations
$$
\sum_{j\ne i} f'(t_{ij})(x_j-t_{ij}x_i)=0 .
$$
These are necessary conditions on the full product of spheres. No symmetry of a minimizing tuple has been imposed.

## 2. Passing to a finite family

Connect pairs with $t_{ij}\ge a=.475$ by shorter arcs. Write $G$ for this contact graph. The following implications are proved and checked in the linked parts of the project.

1. [Separation, common neighbors and crossings](../Certificates/structure/README.md) give $t_{ij}<b=.795$ and planarity. A nonedge with no common contact has product below $.115$, and one with exactly one has product below $.435$. A contact with at most one common contact has product above $.515$.
2. The [degree and face inequalities](../Certificates/degrees/README.md) and [geometric argument](../Certificates/maps/GEOMETRY.md) give a connected graph with triangular and convex quadrilateral faces and at most six quadrilaterals. The [covering bound](../Certificates/hole/README.md) states that every direction has a particle at product greater than $h=.817$.
3. Keep the triangles. On each quadrilateral use two supporting facets of the hull of its corners, allowing either diagonal in a tie. The [completion proof](../Certificates/maps/GEOMETRY.md) gives a triangulation $T$ in which each face has plane height greater than $h$. In particular every edge has product at least $\ell=2h^2-1=.334978$. If $W=T\setminus G$ is the insertion set, its edges are noncontacts and no triangle contains two insertions. Every three-cycle in $T$ is facial. The triangulation is 4-connected and satisfies the [degree filters](../Certificates/maps/screen.c).

The [enumeration](../Certificates/maps/README.md) uses the bundled plantri 5.8 generator and a final-level degree filter. It retains 62,083,314 unlabelled triangulations. The [stationary spectral inequality](../Certificates/spectral/README.md) and [second comparison](../Certificates/finish/README.md) reduce these first to 114,763 and then 98,282. The latter stream must be considered under two disjoint hypotheses on a realization, $W=\varnothing$ and $W\ne\varnothing$. The same unmarked graph can occur in both.

## 3. Where the candidate enters the proof

The [local comparison](../Certificates/local/LOCAL.md) proves strict minimality modulo congruence for off-diagonal Gram vectors within Euclidean distance $.0749$ of the candidate in the specified labels. This radius uses the smaller of the two local computations. A [degree-ten bound](../Certificates/candidate/README.md) puts every tuple of energy at most $U$ with the candidate contact graph within $.056727$ after relabelling. Such a minimizer is congruent to $P$. The identification of the candidate graph in the census is checked by explicit permutation.

All other zero-insertion cases pass the [all-contact screens](../Certificates/sieve/README.md), [post-census checks](../Certificates/next/strong/README.md) and [last all-contact exclusion](../Certificates/fourth/later/README.md). The insertion cases on the candidate triangulation itself are excluded separately by [four first-occupied orbit tests](../Certificates/third/reference/README.md). A candidate triangulation with a lost contact cannot be identified with the candidate just from its unmarked graph.

## 4. Reduction of the nonempty branch

The working objects in this branch are completed graphs carrying sets of possible insertions. The [family comparison](../Certificates/families/README.md) keeps the common graph while relaxing local choices of the marking. Its prices cancel on every consistent marking. The following are nested counts of **meshes**, with the original weak IDs kept throughout after the 16,060-mesh stage.

| Remaining | Evidence |
|---:|---|
| 20,539, then 16,060 | [First pass](../Certificates/families/weak.log) and [retry](../Certificates/families/retry.log) |
| 5,726, then 361 | [Stationary forms](../Certificates/next/global/README.md) and [oriented faces](../Certificates/next/charts/README.md) |
| 166, then 160 | [Closed-box covers](../Certificates/next/cells/README.md) and [conditional moments](../Certificates/next/hybrid/README.md) |
| 60, then 59 | [Four-label forms](../Certificates/third/FOUR.md), [ledger](../Certificates/third/ledger.tsv) and the reference triangulation |
| 47, then 42, then 36 | [Main supplement](../Certificates/fourth/README.md), [five more](../Certificates/fourth/extra/verified.log) and [six more](../Certificates/fourth/later/verified.log) |
| 9, then 4 | [27 exclusions](../Certificates/finish9/README.md) and [five exclusions](../Certificates/continuation/README.md) |
| 1 | [Four-cell theorem](../Certificates/sparse22/README.md) and [two-cell theorem](../Certificates/sparse22/TWO.md) |

Here is the key last combinatorial reduction. Within row 264 the automorphism interchanges the two columns of
$$
\begin{array}{c|c}
(0,6)&(6,13)\\
(19,21)&(3,9)\\
(3,11)&(11,19)
\end{array}
$$
simultaneously and fixes $(8,15)$. After the named-edge exclusions these are the only eligible positions. The count restrictions allow at most one in each row. Three cross-pair contradictions exclude every selection meeting both columns. Thus the variable positions can all be moved into the left column. With the fixed edge there are just $2^4-1=15$ nonempty subsets to consider. The [translated comparisons](../Certificates/sparse22/cover.tsv) rule out thirteen of these and finish 262 and 12279. A separate [degree-ten inequality](../Certificates/close455/README.md) removes 455. The [actual residual list](../Certificates/sparse22/open.tsv) consists of the following representatives, with $A=(3,11)$ and $B=(8,15)$.

| Mesh | Inserted set | Contact count | Orbit size |
|---|---|---:|---:|
| 264 | $\{B\}$ | 59 | 1 |
| 264 | $\{A,B\}$ | 58 | 2 |

All unspecified mesh edges are now contacts. This is what permits the final comparisons to use one interval per product, one state per face and one measure per four-point patch.

## 5. The ten final comparisons

The [fixed-marking comparison](../Certificates/finish22/README.md) proves each bound below. In brief, take a hypothetical realization and average over only the relabellings preserving its marking and the box of product restrictions. Normalize the products to $[-1,1]$. A polynomial minorant for the Coulomb energy is combined with positive Gram forms on pairs, triples and pairs of incident triangles. Eliminate one four-label moment by the zero Gram determinant. In each remaining free moment coordinate the magnitude is at most one. After the contraction with the stored positive factors, the constant term minus the sum of absolute nonconstant coefficients is a certified lower bound. The estimates below have already paid this sum and are rounded down.

### One insertion

Write $x=t_{3,11}$, $y=t_{11,19}$, $p=t_{0,6}$ and $q=t_{6,13}$. These are contacts. Let $s=.560$. The involution described above sends $(x,y,p,q)$ to $(y,x,q,p)$, exchanging the entries of both pairs **simultaneously**. The following three alternatives are exhaustive.

* If both $x,y\ge s$, use the first comparison.
* If both $x,y\le s$, the involution still acts. Use the three possibilities for $p,q$ at $s$, choosing $p\le s\le q$ for the mixed one.
* Otherwise arrange $x\le s\le y$. We have used the involution, so all four ordered choices of $p$ at $.552$ and $q$ at $.581$ are needed.

| Restrictions on $x,y$ | Further restrictions | Certified energy floor |
|---|---|---:|
| $x,y\ge s$ | none | [185.2876713795809240](../Certificates/finish22/proofs/hi.qx) |
| $x,y\le s$ | $p,q\le s$ | [185.2884588521840542](../Certificates/finish22/proofs/L06.qx) |
| $x,y\le s$ | $p\le s\le q$ | [185.2876450505785061](../Certificates/finish22/proofs/M06.qx) |
| $x,y\le s$ | $p,q\ge s$ | [185.2879603497218297](../Certificates/finish22/proofs/hh8.qx) |
| $x\le s\le y$ | $p\le .552,\ q\le .581$ | [185.2876468678684042](../Certificates/finish22/proofs/mm0.qx) |
| $x\le s\le y$ | $p\le .552,\ q\ge .581$ | [185.2878007779560725](../Certificates/finish22/proofs/mm1.qx) |
| $x\le s\le y$ | $p\ge .552,\ q\le .581$ | [185.2878675219360349](../Certificates/finish22/proofs/mm2.qx) |
| $x\le s\le y$ | $p\ge .552,\ q\ge .581$ | [185.2879082602415660](../Certificates/finish22/proofs/mm3.qx) |

The boxes are closed, so equality at any cut is covered. The [cover checker](../Certificates/finish22/cover.py) additionally verifies the inclusion of each of the 64 closed elementary cells in a translated certified box. The least bound is above $U$.

### Two insertions

Here it suffices to split $p=t_{0,6}$ once. The [projection comparison](../Certificates/double22/README.md) uses two additional positive matrices at each vertex $v$. With $u_i=t_{vi}$ the matrices $(u_i u_j)_{ij}$ and $(t_{ij}-u_i u_j)_{i,j\ne v}$ are the Gram matrices of the components parallel and perpendicular to $x_v$. In the second matrix the notation means that both indices omit $v$. The same mixed product is used in both matrices. No nonidentity relabelling is needed.

| Restrictions | Certified energy floor |
|---|---:|
| $p\le .550$ | [185.2876871715395050](../Certificates/double22/lo8.qx) |
| $p\ge .550$ | [185.2880082220720764](../Certificates/double22/hi8.qx) |

Again the whole contact interval is covered, including the cut point. Both bounds exceed $U$.

## 6. Conclusion

Every minimizer has energy below $U$. A noncongruent one would have to belong to one of the two markings of §4. Both force energy strictly greater than $U$ by §5. Thus every minimizer is congruent to $P$. An odd coordinate transposition preserves $P$ as a set, so orthogonal congruence can always be replaced by a rotation and a permutation.

The smallest margin over $U$ in the ten comparisons is greater than $.00010890$. This is a margin on the final restricted cases. Arbitrarily small perturbations of $P$ can have arbitrarily small positive energy excess. The proof makes no uniform gap claim for all noncongruent configurations.
