# Conditional checks on the residual weak families

The [face comparison](../charts/README.md) remains valid after restricting every minimum to a closed subset containing the specialization of the unknown configuration. This gives a finite covering test with the same integer arithmetic. The two forests use the same [reader](direct.py) and [checker](smartcheck.cpp).

| Input | Excluded | Left | Energy leaves | Weak-edge cuts | Pair cuts |
|---:|---:|---:|---:|---:|---:|
| 361 | 156 | 205 | 1,085 | 927 | 2 |
| 205 | 27 | 178 | 1,535 | 1,508 | 0 |

## Propagation

At any node two disjoint masks require certain mesh edges to be weak or strong. An edge meeting a degree-four vertex and every other side on a face with a required weak edge are strong. At six required weak edges, all others are strong. At a vertex of mesh degree $D$, enumerate all subsets of still eligible weak spokes containing the required ones. A subset of size $r$ must be independent in the link. Put $d=D-r$ and let $o$ be the number of already required weak edges opposite the vertex on incident triangles. There are at least $r+o$ incident quadrilateral sectors in the original graph. Thus $4\le d\le7$, $r+o\le d$, and the sector bounds are 1 for $d=7$ and 3 for $d=6$. The [completion proof](../../maps/GEOMETRY.md) gives these restrictions.

Every actual marking surviving the masks contributes one surviving subset at every vertex. Force a spoke when it occurs in all surviving subsets and forbid one occurring in none. Update both endpoints and repeat until stable. Recounting $o$ after propagation could strengthen this test. Retaining its initial lower bound is safe. Empty lists are impossible. The sums of the separate minima and maxima of $r$ must straddle some even number in $[2,12]$. The sum of the minima of $\mathbf1_{d\in\{4,7\}}$ is at most five, or four when at most one weak edge is possible. [state.h](state.h) uses these necessary tests, sometimes in weaker form.

A common neighbor is lost if at least one of its two spokes is weak. The union of the two forced sets, intersected with the common neighbors, is a lower bound on losses. Using the two possible sets gives an upper bound. These restrict the nonedge minima. A face state must also agree with the masks. The same incidence prices still cancel.

## Coverage and replay

A cut on edge number $e$ visits both the weak and strong choices. A cut on a nonedge divides its product interval at $k/64-1$, with the cut point in both children. For each of the 32 chord subintervals the reader precomputes the floor and ceiling of the extreme values of $64(1+t)$. The integer checker discards a whole subinterval only if these outward bounds miss the prescribed interval. This deliberately retains boundary overlaps.

Trees are written in preorder. Leaves have tag 255 for 32-bit prices or 252 for 64-bit prices, then a zero weight byte, 792 dyadic factors and 1,096 dyadic prices. The verifier checks the same coefficient bounds in either representation. Tag 254 requests a fresh proof of combinatorial impossibility. Tag 253 is followed by a pair index and a cut index. Values 0 through 59 designate the unordered mesh edges in lexicographic order. The reader traverses both children, restores the parent intervals and verifies the equality between the number of leaves and one plus the number of binary splits. It checks every input and output row against the original weak list.

After the two prior passes, run `bash next/cells/replay.sh`. The [first log](direct.log) and [second log](deep.log) give the digests. The surviving original indices are in [weak.txt](weak.txt).

## Product cuts on mesh edges

The [third forest](slices.log) excludes twelve more meshes from the 178-record input. It has 654 product cuts and 666 energy leaves. The [output](after.g6) consists of 166 residual weak families. This forest uses the same reader with the `--slices` switch. Tag 253 can now also refer to a mesh edge. On such an edge cut $k$, $2\le k\le7$, denotes the product $.475+.04k$. Endpoints 0 and 128 mean unrestricted on that side. The two closed children cover the parent. A positive left cut forces a strong edge, so on this branch the forbidden mask includes that edge.

On a strong coordinate the cut is exactly a table boundary. On a rim axis the same boundary has index $12(k-1)/7$ in the twelve-cell grid, since the rim interval starts at $.515$ and has width $.28$. Round that index down at a lower endpoint and up at an upper endpoint, retaining whole cells. A weak axis is unrestricted unless the positive left cut already rules it out. The checker uses the original tensor-index offsets throughout. Estimated variances from the numerical optimizer suggest where to cut. They are never used as geometric bounds.

## Optional transport encoding

The compact archive stores the forests jointly in `small.xz`.
[packbits.py](packbits.py) separates tree tags from fixed-size leaf data.
It differences consecutive signed integer coefficient vectors modulo
$2^{32}$, zigzag-encodes the differences and sorts the bytes by position
before compression. Restoration reverses the transformation and checks
the three digests in the recorded logs. The reconstructed witnesses
still have to pass the same integer proof. The direct archive supplies
the original streams.
