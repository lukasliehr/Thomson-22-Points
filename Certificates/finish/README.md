# Second rank comparison and partition

Input is [the first residual stream](../maps/residual.g6). The baseline is the [first proof](../spectral/README.md) with $1/\eta=292$ instead of 250. [tables.py](tables.py) repeats the exact verification of the same three-point witness. Here a nonedge with one common mesh neighbor has upper bound $.435$ since its number of common contacts is zero or one. Compute three lower supports for each edge whenever applicable. The joint interval is as in the first proof. The strong and weak versions restrict to $[.475,.795]$ and $[.334978,.475]$ respectively. Both supports independently allow endpoints. A mesh vertex of degree four has no weak edge.

## Local choices and their total counts

Fix one integer proposal $X$. Call the three lower minima for an edge $j$ at $X_j$ respectively $m_j,s_j,w_j$. Replace the sum of the joint minima by the larger of that sum and
$$
 \sum_j s_j+\frac12\min\sum_i\sum_{j\in W_i}(w_j-s_j).
$$
Here $W_i$ is a set of weak edges at vertex $i$. Use the [star restrictions](../families/README.md) and allow opposite endpoints to disagree. Every true assignment remains available and counts every weak edge twice. For each vertex and local count $r_i$ keep the least cost, then convolve these tables over the vertices, tracking $\sum r_i\le12$ and $\sum v_i\le5$. Require even $\sum r_i$ and, for $\sum r_i\le2$, use $\sum v_i\le4$. Zero insertions are included here.

In [star.cpp](star.cpp), the integer increment is applied to the base of the exact spectral check for the same rounded $X$. A dyadic half is rounded down. The extra minima must be below $2^{48}$ in absolute value. Differences are below $2^{49}$, and the sums over at most 22 stars of size five are below $2^{56}$, so the sentinel $2^{59}$ is separate. The original signed 128-bit accumulation has ample room for the increment. Code 1 denotes infeasibility of the relaxed count problem. Higher codes are the numerical iteration plus two.

The [replay](pass2.log) excludes 16,481 of 114,763 triangulations. The remaining 98,282 are in [remaining.g6](remaining.g6). [profile.py](profile.py) checks their edge counts, link counts and degree profiles. A face image propagates to all faces by taking the second common neighbor across each edge. Every isomorphism found is checked as an explicit bijection. The unique mesh isomorphic to the reference has zero-based index 63,626. Its full-contact subcase is settled by [the candidate comparison](../candidate/README.md). It still needs its possible weak-edge cases tested.

## Two separate cases per remaining record

For at least one insertion retain the entire list as input to [the family test](../families/README.md). For zero insertions use $D_i=d_i\le7$ and $n_4+n_7\le4$. Removing the reference leaves 22,473 records. For these the stronger pair lower bound uses $.475$ in place of $.334978$. Nonedges have upper bound $.47$ since the drawing at $.47$ is planar and a triangulation at $.475$ is maximal. The zero- and one-common-neighbor restrictions still apply. The last table in [tables.py](tables.py) makes these changes. A [further rank check](full.log) with that table leaves 21,575 records for the [labelled sieve](../sieve/README.md).

Run `bash replay.sh` and `bash full.sh` in this directory after building the preceding stages. Neither failed numerical searches nor the failure to match a known graph is used to exclude a case.
