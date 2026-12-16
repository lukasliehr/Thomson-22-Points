# A proof route for the 22-point Thomson problem

> Historical checkpoint. The [handoff](../README.md) summarizes the complete route and the final exclusions.

**Historical plan.** The current status and exact reduction are in [the coordinate reduction](../fourth/README.md).

**First census and original proposal.** See [the follow-up computation](../next/RESULT.md) for the later reductions to 160 meshes.

**Status.** The calculations establish a local theorem, a complete conditional proof on the candidate contact graph, and a global reduction to explicit finite lists. They do not prove global minimality. The [ledger](../README.md) gives the measured residuals and links to the files. Every pair and every Gram distance in this document counts unordered off-diagonal entries once.

## What to keep from the earlier proofs

Use the nonformal computer-assisted arguments at the [three pinned revisions](../../AnalyticArguments/SOURCES.md). Three related choices matter more than the search code.

| Size | Contact threshold | Product cap | What reduced the search | Remaining issue near the answer |
|---|---:|---:|---|---|
| [15](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/PROOF.md) | .20 | .701 | Represent crossing four-cliques by marked quadrilaterals, constrain the links, and extend planar disks. The cover has 250,732 graph keys. | Seven special graphs. The candidate graph has 12 automorphisms but only six actual symmetries. Two candidate tree types used 6,945,117 leaves in total. |
| [16](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/PROOF.md) | .30 | .717 | A four-marked inequality excludes crossings. Euler, link and count restrictions allow at most one pentagon. Of 68,205 complete keys, 53,790 survive the count tests. | The candidate graph again has twice the true group order. An outer cover and one inner penalty replace an exhaustive high-precision search. |
| [18](../refs/T18/AnalyticArguments/PROOF.md) | .37 | .744 | Two-anchor and incidence inequalities leave at most five quadrilaterals. Reverse deletion and reusable pair statistics leave 2,612,771 records. Rank three alone removes 2,476,135. | The graph and actual group both have order 16. One penalized inequality covers the candidate and 14 deletions. |
| 22 | .475 | .795 | Retain a constrained completion and price the possible weak edges. An empty-cap bound certifies a Gram restriction on each face. | The graph and actual group both have order 24. A single whole-graph comparison closes the candidate **when its edges are all contacts**. Inserted diagonals require separate treatment. |

The N15 leaf counts come from [the final inventory](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/TOP.md). These counts should not be used to predict timings solely from the number of vertices.

1. **Quantify only over global minimizers.** Put $f(t)=(2-2t)^{-1/2}$ and assign infinite energy to collisions. Compactness gives a minimizer. An explicit trial gives $U$, and every minimizer satisfies $E\le U$ and
$$
 G_i=\sum_{j\ne i} f'(t_{ij})(x_j-t_{ij}x_i)=0.
$$
One may add any scalar product of these equations with configuration-dependent vectors. For instance the opening forces at two marked points recover useful separation after a plain two-point lower bound has ceased to be sharp. A successful strict bound on this stationary set suffices even if nonstationary tuples with the same graph have lower energy than that bound.

2. **Use symmetry only in the right place.** Positive Legendre kernels, root-wise tangent harmonics, and their diagonal and cross terms give polynomial comparisons with arbitrary label classes. Begin with few classes to prove universal facts. Use more information only after it becomes necessary. Permuting a competitor preserves energy. The image must be checked in the new domain, and equalities between competitor products are never inferred from the symmetry of the nominal solution.

3. **Separate global exclusion from local rigidity.** Precision of a stationary trial, its Hessian or its observed frequency cannot certify the global step. Conversely, an exact lower bound on $E-c\|g-\tau\|^2$ within a broad labelled box only needs to force entry to a certified basin. This is the reason to spend effort on a strong local theorem and large invariant boxes before starting a deep subdivision.

## A sufficient theorem for 22

Let $P$ be the [one-parameter tetrahedral tuple](../local/LOCAL.md), let $G$ denote the actual contacts at $.475$, and let $T$ denote a completed map. For **any** global minimizer the following chain applies.

* [Separation and common neighbors](../structure/README.md) and [Euler and degree estimates](../degrees/README.md) give the planar contact restrictions. The graph is connected, has 54 to 60 edges, has only triangles and quadrilaterals, and has degrees 4 to 7. At most five vertices have degree four or seven together. For 59 or 60 edges the limit is four. The two thresholds $.470$ and $.475$ are both proved planar. Keeping their roles separate gives tighter domains on the all-contact graphs.
* [The auxiliary pole](../hole/README.md) proves covering cosine greater than $.817$. [The completion lemma](../maps/GEOMETRY.md) uses it to construct a 4-connected triangulation $T$ with at most six inserted diagonals. Every edge satisfies $t\ge.334978$. Every triangular Gram matrix satisfies $G_F-.817^2\mathbf1\mathbf1^T\succeq0$. The proof uses a local Delaunay choice. It never assumes the contact drawing is a subgraph of the convex hull.
* [Graph coverage](../maps/README.md), the [first rank-three bound](../spectral/README.md) and the [second comparison](../finish/README.md) either give $E>U$ or leave a labelled copy of $T$ in the second residual stream. All choices of contact deletions producing that completion are covered.
* If $T=G$, route a copy of the exact candidate graph directly into [the penalized inequality](../candidate/README.md). Its distance to the normalized integer table is below $.056726666$. The table differs from $P$ by less than $10^{-100}$ per product, so [the compact local comparison](../local/LOCAL.md) applies. It gives $E\ge E(P)$, strictly unless the configuration is congruent to $P$. The opposite inequality holds at a global minimizer. Every other complete graph is screened by [the labelled trees](../sieve/README.md) and [the alternate-graph comparison](../endgame/README.md).
* If $T\ne G$, retain $T$ and use the [family inequality](../families/README.md). This branch explicitly includes $T$ isomorphic to the reference. The price terms restore discrete consistency between edge status, common-neighbor counts and the possible stars without first enumerating contact subgraphs.

Thus it suffices to prove a strict bound above $U$ on the stationary cases in both remaining lists. Alternatively one may identify any subcell with a previously certified case by explicit simultaneous permutation, or put it within the Gram radius $.365$ about $P$. No lower bound needs to be sharp to 100 decimals in this last global stage. The decimal precision in the local theorem is already available.

## The next elimination I would implement

The outstanding risk is the size of the *last* labelled comparisons. I would spend the next substantial computation on the following steps in order. The results above are already checked. The extensions below are mathematical reductions or proposed searches, and have not closed the remaining lists.

The [residual profile](../finish/final-profile.log) gives a useful new reduction for free. Every mesh left in the weak list has maximum degree at most eight, and every mesh left in the all-contact list has maximum degree at most seven. These are consequences of this computation, not assumptions on the initial generation. Of the 16,060 weak families, 15,247 have maximum degree seven and only 38 have exclusively degrees five and six. This explains why a proof restricted at the outset to the 40 fullerene duals would leave the main difficulty untouched.

### 1. Keep only the weak edges that actually need a decision

Unfolding the weak choices at the outset would give up to $\sum_{k=1}^6\binom{60}k=56{,}049{,}057$ subsets **per** triangulation before restrictions. Instead start from the prices in [the family test](../families/README.md). Two refinements give finite, verifiable branches.

* Attach the same price to a pair state and its opposite sign to the corresponding star state. Compare the cheapest pair and endpoint choices, and split a weak flag where these choices conflict most. In both children recompute forced stars and common-count ranges before the optimizer runs. If a pair cannot be weak in any remaining endpoint state, make it strong. Enforce that a weak edge rules out its four rim edges as weak. Keep only stars for which the sum of lost common neighbors is possible. Use the actual number of faces incident at a vertex. In particular a degree-seven vertex with one incident weak spoke cannot also be opposite a weak diagonal in a different quadrilateral.
* A price vector need not change to close a child. For a fixed witness let the pair and star minima be $m_j$. If the sum after trace and global corrections is $B$, a forced state raising one minimum by more than $U-B$ is impossible. This is just subtraction in the verified inequality. Apply it to whole orbits only under permutations preserving the current restrictions. After each successful removal, recompute the minima. The resulting propagation is valid for exact lower bounds on state costs, regardless of which states minimize those lower bounds.

A cheap way to strengthen the same calculation is to enforce the star totals *exactly*. For each vertex keep the minimum shifted cost at each $(r_i,v_i)$ in [the family formula](../families/README.md). Convolve these two-dimensional tables by min-plus addition as in [star.cpp](../finish/star.cpp). Retain only even $\sum r_i\in\{2,4,\ldots,12\}$ and $\sum v_i\le V_{\max}(60-\sum r_i/2)$. Replace the three global price terms by this constrained minimum of the unpenalized star costs. Equivalently, keep all three original multipliers but **remove** the known nonpositive slack on each totals class. This cannot weaken the bound. There are just 6 possible totals and 6 possible defect counts. Further keep the number of degree-seven vertices if useful.

### 2. Handle the candidate's missing contacts separately

The reference has four edge orbits, with products about $.5773503$, $.6860221$, $.7001605$, $.7277487$ and sizes $12,12,24,12$. Use the actual edge orbits of [graph.json](../local/graph.json). For a nonempty weak set, choose its first occupied orbit in that order. Relabel a weakest member of the orbit to its representative, and mark all earlier orbits strong. This gives **four covering problems** regardless of how many further edges were inserted. [four.py](../families/four.py) verifies the group and cover and supplies [four initial domains](../families/four.json) in reference labelling. The field `minimal_in` imposes that the representative product is at most every product in that orbit. The intervals enclose the cells and still require an energy comparison. Keep the representative minimal within that orbit. The identical argument gives one covering problem per edge orbit on any other mesh. This use of symmetry imposes no symmetry on the coordinates.

Each chosen weak representative $AB$ forces both other sides of each adjacent triangle above $.515$, and its opposite nonedge $CD$ is the other diagonal of that quadrilateral. Its product is below $.475$. If an extra cut is needed, put $t=A\cdot B$, $u=A\cdot C$, $v=B\cdot C$, $u'=A\cdot D$, $v'=B\cdot D$. The two triangles are on opposite sides, so
$$
 C\cdot D=
 \frac{uu'+vv'-t(uv'+u'v)-\sqrt{\Delta(t,u,v)\Delta(t,u',v')}}{1-t^2},
 \quad \Delta(t,u,v)=1+2tuv-t^2-u^2-v^2.
$$
This follows by resolving components in $\operatorname{span}(A,B)$ and its signed unit normal. It holds for every pair of adjacent mesh faces. The sign matters. The positive branch is impossible here. For a weak edge additionally impose the two-slope inequality $w_C+w_D\ge0$ of the completion proof. These constraints can be applied by interval arithmetic on five products without introducing coordinates for the other 18 points.

There is a useful exact separation from the optimum in this branch. Any relabelled reference Gram vector differs in at least one of its 60 contact entries from a weak-branch tuple by more than $.57735-.475=.10235$, since that tuple has at most 59 contacts. Thus a uniform penalized comparison with $B>U-c(.10235-10^{-9})^2$ would already contradict the weak case. The saved whole-graph certificate does **not** extend automatically to these larger edge intervals. Its current interval hypotheses must be respected.

### 3. Use a spectral miss as a rigorous localization bound

A useful refinement when the rank screen nearly succeeds follows from its proof. For $M=X+sI$ let $H$ be the sum of its top three positive eigencomponents, supposing $\lambda_3>\max(0,\lambda_4)$. Put $\kappa=1-\max(0,\lambda_4)/\lambda_3$. For every positive semidefinite $G$ of rank at most three,
$$
 \tfrac12\|G\|_F^2-\langle M,G\rangle+\tfrac12\|H\|_F^2
 \ge \tfrac\kappa2\|G-H\|_F^2 .
$$
For $\kappa<1$ apply the original rank bound to $(M-\kappa H)/(1-\kappa)$. Its three leading positive eigencomponents may still be taken to be $H$. For $\kappa=1$ the result follows from $M-H\preceq0$. If the original final scalar lower bound on $(E-U)/\eta$ is $-d$, then $\|G-H\|_F^2\le2d/\kappa$. For use in a proof, enclose the eigenspaces and eigenvalues or use the following fully rational version.

Take **any rational symmetric center** $H_0$ and rational $0<k<1$. One has the identity
$$
 \tfrac12\|G\|^2-\langle M,G\rangle=
 \tfrac k2\|G-H_0\|^2-\tfrac k2\|H_0\|^2+
 (1-k)\left(\tfrac12\|G\|^2-
 \left\langle\frac{M-kH_0}{1-k},G\right\rangle\right).
$$
Use the existing integer eigenvalue verifier on the last matrix with rational scaling and an outward charge for any approximation. If $H_0$ is near a permutation of the candidate, compare the resulting radius with $.365$ in the unordered Gram norm, or translate to per-pair intervals. Otherwise any proposed branch whose squared distances from $H_0$ already exceed the bound is empty. The diagonal terms are known and the full Frobenius sum counts both copies of every off-diagonal entry. This cut uses the positive remainder discarded in an ordinary spectral exclusion. It works for any proposed center.

### 4. Reserve full labelled triples for the hard cells

For the all-contact list, solve directly at degree eight on graphs with large automorphism groups. This has already worked on the other numerical minimum. For the asymmetric graphs start with the degree-seven box tree, keeping both children. Add the previous face constraint $G_F-h^2\mathbf1\mathbf1^T\succeq0$ to the triple tests. This is legitimate on mesh triangles only. On any state box the new multiplier can be a nonnegative sum of squares times the shifted determinant, or a positive matrix paired with that three-by-three matrix. Use the shifted determinant together with the existing ordinary Gram constraint. A single flag should be fixed only if the resulting gain exceeds the cost of branching.

Once an entire weak pattern is fixed, the **actual** contact graph alone can be cheaper than the mesh. Reconstruct the binary graph, use the common-neighbor intervals with that graph, merge exact isomorphic copies, and discard the choice of diagonal for the ordinary energy proof if it is no longer needed. Record a bijection on every pair. A witness relying on a particular diagonal or shifted face determinant can only be transferred to cells preserving those hypotheses.

The strongest evidence for this route is the whole candidate comparison and the independent exclusion of the second structure. The main uncertainty is whether a small number of comparable inequalities will handle the distorted asymmetric patterns. In particular the ratio excluded in an early pass does not justify extrapolation of tree sizes. I would benchmark the next split on all four candidate representatives and on the smallest remaining automorphism groups before committing to a large archive.

### 5. A finite fallback and a stopping criterion

If a small number of cells resist the inequalities, use directed interval tests in a fixed frame. Take a strong base edge, fix its first point at the north pole and its second in the positive $xz$ half-plane. Choose one side of the base face by reflection. Edge coordinates range over compact intervals. In a spanning tree of the dual faces, introduce each new vertex by its products with the two known endpoints. The formula above determines the signed normal component. A child across an edge must be on the opposite side to its parent. There are $1+2(22-2)=41$ scalar coordinates when only first appearances are counted. The other 19 mesh products are checked as constraints. Known mesh triangles are nondegenerate. A limiting collinear triple of distinct unit points on a great circle has singular Gram matrix with a null vector whose coefficients have nonzero sum, since three distinct points on a circle are affinely independent. This contradicts the shifted positive-semidefinite face constraint. Compactness and the pair cap therefore keep the square roots away from degeneracy on the feasible set.

For a **guaranteed strict gap** use the exact stationary equations, the sublevel test with the certified value $E(P)$ refined as necessary, and the closed complement of a small neighborhood of every permuted reference. The latter is necessary if closed cell boundaries allow a copy of the answer. Here each complete nonreference graph and every genuine weak case already misses a reference contact, giving the explicit $.10235$ separation. On any compact closed outer cell with no competing minimizer, interval extensions that converge under subdivision will eventually prove infeasibility or higher energy. Do not rely on a strict gap above the slightly looser rational $U$ if a terminal cell comes within its rounding allowance. A stationary point that actually beats the incumbent would instead change the mathematical problem. This fallback proves termination conditional on the expected strict optimum. It does not predict a small computation.

The stopping rule is exact. Every generated mesh must have a checked outcome for both possible branches, and every split in the residual proof must cover its entire parent. A terminal cell must be excluded, mapped into an already certified cell with all assumptions checked, or proved congruent to the stationary candidate by local growth. An empty residual stream in both branches, with the generation proof and label transfers checked, would prove global uniqueness up to orthogonal maps and relabelling.
