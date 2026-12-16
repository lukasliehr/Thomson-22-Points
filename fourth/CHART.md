# A single set of 41 inner products

Let $X=(x_0,\ldots,x_{21})$ be any global minimizer. There is a numbering in which the following proposition holds. We work modulo the full orthogonal group and fix one of the two orientations by reflection if needed. No symmetry of $X$ is assumed.

**Proposition.** The same ordered list $I$ of 41 pair products determines $X$ up to congruence, including all 190 remaining pair products. This gives one real analytic coordinate system on an open set containing all of the labelled possibilities. Write $m(X)$ for this vector of 41 measurements and let $P$ denote the tetrahedral configuration with the corresponding labelling. A noncongruent global minimizer must satisfy
$$
 \|m(X)-m(P)\|_2 > .00122.
$$
There is a stronger ellipsoidal exclusion below. The scale of the 41 measurements is the actual dot product, with each pair used once. Dividing by 41 or by the lengths of any intervals would change the statement.

[Interactive construction](chart.html) · [Relabellings](labels/shared.tsv) · [Graph checker](atlas.py) · [Interval implementation](inverse.py) · [Numerical enclosures](inverse.log)

## 1. Common oriented faces

Apply the [completion](../maps/GEOMETRY.md) and [exclusion list](README.md). For each possible completion the table provides a permutation from these common labels to the original graph6 labels. The verifier checks the permutations on the original records. It recovers the orientation on all 40 faces by starting with $(0,4,5)$ and crossing each edge with the reversed orientation. Every 3-cycle is facial and every edge is in exactly two faces. This propagation therefore checks the orientation on the actual embedded mesh, up to simultaneous reversal. The completion consists of nondegenerate short spherical triangles with disjoint interiors. Hence the determinants of their oriented triples have one sign. Reflect so that it is positive.

Fix labels 4 and 5 first. In each triple $(v,a,b)$ in the following table, $a$ and $b$ have already been placed. The determinant $\det(x_v,x_a,x_b)$ is positive. Use the table in order from left to right, then top to bottom.

| Steps | First | Second | Third | Fourth |
|---|---|---|---|---|
| 1–4 | $(0,4,5)$ | $(12,5,4)$ | $(3,4,0)$ | $(2,3,0)$ |
| 5–8 | $(1,2,0)$ | $(8,2,1)$ | $(7,8,1)$ | $(9,3,2)$ |
| 9–12 | $(10,3,9)$ | $(11,12,4)$ | $(13,5,12)$ | $(6,5,13)$ |
| 13–16 | $(14,6,13)$ | $(15,7,14)$ | $(19,12,11)$ | $(20,14,13)$ |
| 17–20 | $(21,20,19)$ | $(18,21,19)$ | $(17,21,18)$ | $(16,17,9)$ |

The list $I$ starts with $(4,5)$ and appends $(v,a),(v,b)$ at each step. Three parent pairs $(7,14),(19,20),(9,17)$ are not in the list. Their products are computed directly from the previously reconstructed positions.

## 2. Analytic inverse

Set $x_4=(1,0,0)$ and $x_5=(w,\sqrt{1-w^2},0)$ for $w=t_{45}$. At a step let $t=x_a\cdot x_b$, $u=t_{va}$ and $z=t_{vb}$. Write
$$
 d=1-t^2,\qquad \Delta=d-u^2-z^2+2tuz.
$$
The unique unit vector with the prescribed projections and positive determinant is
$$
 x_v=\frac{(u-tz)x_a+(z-tu)x_b+\sqrt\Delta\,(x_a\times x_b)}{d}.
$$
Indeed, the first two terms solve the two linear projection equations. The remaining squared length in the perpendicular direction is $\Delta/d$. This proves uniqueness by induction. Since $|t|\le .795$, every denominator exceeds $.3679$. For a face the three products lie in $[.475,.795]^3$ or, up to permutation, $[.334978,.475]\times[.515,.795]^2$. Separate concavity in each argument places the minimum of $\Delta$ at a corner. The [exact check](atlas.log) gives
$$
 \Delta\ge1474021263/31250000000 > .047.
$$

These estimates justify selecting the positive square roots at every minimizer. The open domain of the reconstruction requires the strict positivity of the successive denominators and radicands. The box $[.334978,.795]^{41}$ alone is an overestimate of that domain. The [Arb test](inverse.log) reconstructs all 231 products of the candidate to absolute error below $10^{-75}$. The proof of the inverse for arbitrary configurations is the induction above.

For fixed parents the derivative sending a tangent vector at $x_v$ to its two projections onto $x_a,x_b$ has absolute determinant $|x_v\cdot (x_a\times x_b)|=\sqrt\Delta$ in an orthonormal tangent basis. The derivative in placement order is block triangular. The first coordinate is $t_{45}$ itself. All remaining diagonal blocks are invertible. This explains why the map uses the full dimension $2\cdot22-3=41$ with no continuous rotation parameters or local sign choices. The possible contact designations are still constrained by the geometry. A minimum is stationary for the ordinary energy in this open chart even if a product happens to equal a contact threshold.

## 3. A quantified neighborhood of the candidate

Take $P$ in the common labels and orientation. For displacements $h=(h_i)\in\mathbb R^{66}$ define a square linear operator $J$ with three groups of rows
$$
 (p_i\cdot h_j+p_j\cdot h_i)_{ij\in I},\qquad
 (p_i\cdot h_i)_{i=0}^{21},\qquad \sum_i p_i\times h_i .
$$
The last three rows fix rotations locally. For $B=J^{-1}$ the [interval check](inverse.py) proves $17^2 I_{66}-B^TB\succ0$ by symmetric elimination using enclosures of the candidate parameter. In particular $\|B\|_2<17$. Define $\iota y=(y,0_{22},0_3)$.

Let $y=m(X)-m(P)$ and suppose $\|B\iota y\|_2\le .02078$. Introduce
$$
 Q(h)=\left((h_i\cdot h_j)_{ij\in I},\ (\|h_i\|^2/2)_i,\ 0_3\right).
$$
Then $\|Q(h)\|_2\le\|h\|^2/\sqrt2$ by summing the products $\|h_i\|^2\|h_j\|^2$ over all unordered pairs and adding the diagonal terms. On the closed ball $\|h\|\le r=.0415$ the map
$$
 h\longmapsto B\iota y-BQ(h)
$$
takes values in the same ball, since $.02078+17r^2/\sqrt2<r$. It therefore has a fixed point by Brouwer's theorem. Alternatively the Lipschitz bound is $17\sqrt2 r<1$ by polarization of $Q$. At this fixed point $P+h$ is a unit tuple with the prescribed measurements, exactly, and with zero value of the rotation rows.

The candidate determinants in the table exceed $.3$, as checked by intervals. On replacing the three unit vectors successively their determinant changes by at most $3r$. Hence $P+h$ is in the same orientation as $X$ throughout the reconstruction. It follows that $X$ is congruent to $P+h$. Every pair product changes by at most $\sqrt2 r$, by replacing the two unit vectors one at a time. The [candidate edge and nonedge bounds](../local/LOCAL.md) give
$$
 .57735-\sqrt2r>.475,\qquad .29443+\sqrt2 r<.475.
$$
Thus the actual contact graph must be the candidate graph. The [whole-graph proof](../candidate/README.md) and [local theorem](../local/LOCAL.md) imply congruence to $P$.

Consequently any other minimizer in the common chart must have
$$
  \|B\iota y\|_2>.02078,\qquad \|y\|_2>.00122,
$$
where the second estimate uses $17(.00122)<.02078$. The first inequality gives a quadratic exclusion in the 41 measured products. Its matrix uses the candidate, so a rational implementation should enclose its entries and charge the coefficient errors. The simpler Euclidean exclusion already has a rational threshold.

## 4. What remains

The inverse and the separation bound give one continuous problem in a fixed orientation. An interval search would still need control of interval growth, especially along long chains of reconstructed vectors. The useful constraints at a subdivision node include the 49 common edge bounds, 160 common nonedge bounds, the omitted faces and the stationarity equations. The new chart does not justify an extrapolation from the time of a single interval test to the full proof.
